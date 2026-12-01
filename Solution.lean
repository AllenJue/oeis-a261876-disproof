module

public import Mathlib

@[expose] public section

namespace OeisA261876

def triples : Finset (ℕ × ℕ × ℕ) :=
  {(1, 8, 20), (3, 5, 15), (6, 14, 4), (7, 29, 5), (18, 38, 18), (39, 81, 51), (42, 98, 14)}

private def qrMasks : List (ℕ × ℕ) :=
  [(64, 144680414395695635),
   (63, 288872697407275667),
   (25, 19483219),
   (11, 571),
   (13, 5659),
   (17, 107287),
   (19, 199411),
   (23, 340831),
   (29, 332473075),
   (31, 303908791),
   (37, 96068509339),
   (41, 1870503675703),
   (43, 3678700564051),
   (47, 4626135339999),
   (53, 5310023542746835),
   (59, 156326468341437115),
   (61, 1662926210933060155),
   (67, 61808106872519771731),
   (71, 20052041432995567487),
   (73, 9059857384996697084767),
   (79, 89932533647391829339959)]

private def masksValid : Bool :=
  qrMasks.all fun p =>
    0 < p.1 && (List.range p.1).all fun u => (p.2 / 2 ^ (u * u % p.1)) % 2 == 1

private def ok3 (x y z : ℕ) : Bool :=
  let k := x * y * (18 * (x * x) + 38 * (y * y) + 18 * (z * z))
  qrMasks.any fun p => (p.2 / 2 ^ (k % p.1)) % 2 == 0

private def okSub (f : ℕ → ℕ → ℕ → Bool) (a b c : ℕ) : Bool :=
  f a b c && f a c b && f b a c && f b c a && f c a b && f c b a

private def ok4 (f : ℕ → ℕ → ℕ → Bool) (a b c d : ℕ) : Bool :=
  okSub f a b c && okSub f a b d && okSub f a c d && okSub f b c d

private def isqrtStep (b n r : ℕ) : ℕ :=
  if (r + b) * (r + b) ≤ n then r + b else r

private def isqrt1023 (n : ℕ) : ℕ :=
  isqrtStep 1 n <| isqrtStep 2 n <| isqrtStep 4 n <| isqrtStep 8 n <|
    isqrtStep 16 n <| isqrtStep 32 n <| isqrtStep 64 n <| isqrtStep 128 n <|
      isqrtStep 256 n <| isqrtStep 512 n 0

private def checkB_odd (d c r2 b : ℕ) : Bool :=
  let r3 := r2 - b * b
  r3 % 8 != 1 || r3 % 3 == 2 || (r3 % 5 == 2 || r3 % 5 == 3) ||
    (r3 % 7 == 3 || r3 % 7 == 5 || r3 % 7 == 6) ||
      let a := isqrt1023 r3
      a * a != r3 || ok4 ok3 a b c d

private def checkB_any (d c r2 b : ℕ) : Bool :=
  b % 4 == 0 ||
    let r3 := r2 - b * b
    (r3 % 8 != 1 && r3 % 8 != 4) || r3 % 3 == 2 || (r3 % 5 == 2 || r3 % 5 == 3) ||
      (r3 % 7 == 3 || r3 % 7 == 5 || r3 % 7 == 6) ||
        let a := isqrt1023 r3
        a * a != r3 || ok4 ok3 a b c d

private def loopB_odd (d c r2 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, b => checkB_odd d c r2 b && loopB_odd d c r2 k (b + 2)

private def loopB_any (d c r2 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, b => checkB_any d c r2 b && loopB_any d c r2 k (b + 1)

private def checkC_evenD (d r1 c : ℕ) : Bool :=
  let r2 := r1 - c * c
  (r2 % 9 == 3 || r2 % 9 == 6) || (r2 % 7 == 0 && r2 % 49 != 0) ||
  (r2 % 11 == 0 && r2 % 121 != 0) || (r2 % 19 == 0 && r2 % 361 != 0) ||
    let bLo := isqrt1023 (r2 / 2)
    let bHi := min c (isqrt1023 r2)
    let bStart := if bLo % 2 == 0 then bLo + 1 else bLo
    let bCnt := if bStart ≤ bHi then (bHi - bStart) / 2 + 1 else 0
    loopB_odd d c r2 bCnt bStart

private def checkC_oddD (d r1 c : ℕ) : Bool :=
  c % 4 == 0 ||
    let r2 := r1 - c * c
    (r2 % 9 == 3 || r2 % 9 == 6) || (r2 % 7 == 0 && r2 % 49 != 0) ||
    (r2 % 11 == 0 && r2 % 121 != 0) || (r2 % 19 == 0 && r2 % 361 != 0) ||
      let bLo := isqrt1023 (r2 / 2)
      let bHi := min c (isqrt1023 r2)
      if c % 2 == 0 then
        let bStart := if bLo % 2 == 0 then bLo + 1 else bLo
        let bCnt := if bStart ≤ bHi then (bHi - bStart) / 2 + 1 else 0
        loopB_odd d c r2 bCnt bStart
      else
        loopB_any d c r2 (bHi + 1 - bLo) bLo

private def loopC_evenD (d r1 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, c => checkC_evenD d r1 c && loopC_evenD d r1 k (c + 2)

private def loopC_oddD (d r1 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, c => checkC_oddD d r1 c && loopC_oddD d r1 k (c + 1)

private def checkD (d : ℕ) : Bool :=
  d % 4 == 0 ||
    let r1 := 822335 - d * d
    let cLo := isqrt1023 (r1 / 3)
    let cHi := min d (isqrt1023 r1)
    if d % 2 == 0 then
      let cStart := if cLo % 2 == 0 then cLo + 1 else cLo
      let cCnt := if cStart ≤ cHi then (cHi - cStart) / 2 + 1 else 0
      loopC_evenD d r1 cCnt cStart
    else
      loopC_oddD d r1 (cHi + 1 - cLo) cLo

private def loopD : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => checkD d && loopD k (d + 1)

private lemma masksValid_eq_true : masksValid = true := by decide +kernel

private lemma loopD_true {k lo : ℕ} (h : loopD k lo = true) :
    ∀ x, lo ≤ x → x < lo + k → checkD x = true := by
  induction k generalizing lo with
  | zero => intro x hx1 hx2; omega
  | succ k ih =>
    intro x hx1 hx2
    simp only [loopD, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hx1 with rfl | hlt
    · exact h.1
    · exact ih h.2 x (by omega) (by omega)

private lemma loopC_oddD_true {d r1 k lo : ℕ} (h : loopC_oddD d r1 k lo = true) :
    ∀ x, lo ≤ x → x < lo + k → checkC_oddD d r1 x = true := by
  induction k generalizing lo with
  | zero => intro x hx1 hx2; omega
  | succ k ih =>
    intro x hx1 hx2
    simp only [loopC_oddD, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hx1 with rfl | hlt
    · exact h.1
    · exact ih h.2 x (by omega) (by omega)

private lemma loopC_evenD_true {d r1 k lo : ℕ} (h : loopC_evenD d r1 k lo = true) :
    ∀ x, lo ≤ x → x < lo + 2 * k → x % 2 = lo % 2 → checkC_evenD d r1 x = true := by
  induction k generalizing lo with
  | zero => intro x hx1 hx2 _; omega
  | succ k ih =>
    intro x hx1 hx2 hpar
    simp only [loopC_evenD, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hx1 with rfl | hlt
    · exact h.1
    · have hge2 : lo + 2 ≤ x := by omega
      exact ih h.2 x hge2 (by omega) (by omega)

private lemma loopB_any_true {d c r2 k lo : ℕ} (h : loopB_any d c r2 k lo = true) :
    ∀ x, lo ≤ x → x < lo + k → checkB_any d c r2 x = true := by
  induction k generalizing lo with
  | zero => intro x hx1 hx2; omega
  | succ k ih =>
    intro x hx1 hx2
    simp only [loopB_any, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hx1 with rfl | hlt
    · exact h.1
    · exact ih h.2 x (by omega) (by omega)

private lemma loopB_odd_true {d c r2 k lo : ℕ} (h : loopB_odd d c r2 k lo = true) :
    ∀ x, lo ≤ x → x < lo + 2 * k → x % 2 = lo % 2 → checkB_odd d c r2 x = true := by
  induction k generalizing lo with
  | zero => intro x hx1 hx2 _; omega
  | succ k ih =>
    intro x hx1 hx2 hpar
    simp only [loopB_odd, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hx1 with rfl | hlt
    · exact h.1
    · have hge2 : lo + 2 ≤ x := by omega
      exact ih h.2 x hge2 (by omega) (by omega)

private lemma sum2sq_mod9 (a b : ℕ) : (a * a + b * b) % 9 ≠ 3 ∧ (a * a + b * b) % 9 ≠ 6 := by
  have h : ∀ u ∈ List.range 9, ∀ v ∈ List.range 9,
      (u * u + v * v) % 9 ≠ 3 ∧ (u * u + v * v) % 9 ≠ 6 := by decide
  have hu := h (a % 9) (List.mem_range.mpr (Nat.mod_lt a (by decide)))
    (b % 9) (List.mem_range.mpr (Nat.mod_lt b (by decide)))
  simpa [Nat.add_mod, Nat.mul_mod] using hu

private lemma sum2sq_modp (p : ℕ) (hp : ∀ u ∈ List.range p, ∀ v ∈ List.range p,
    (u * u + v * v) % p = 0 → u = 0 ∧ v = 0) (hp0 : 0 < p) (a b : ℕ) :
    (a * a + b * b) % p = 0 → (a * a + b * b) % (p * p) = 0 := by
  intro hmod
  have hu := hp (a % p) (List.mem_range.mpr (Nat.mod_lt a hp0))
    (b % p) (List.mem_range.mpr (Nat.mod_lt b hp0))
    (by simpa [Nat.add_mod, Nat.mul_mod] using hmod)
  rcases Nat.dvd_of_mod_eq_zero hu.1 with ⟨a', rfl⟩
  rcases Nat.dvd_of_mod_eq_zero hu.2 with ⟨b', rfl⟩
  have heq : p * a' * (p * a') + p * b' * (p * b') = p * p * (a' * a' + b' * b') := by ring
  rw [heq]; simp

private lemma sq_mod_filters (a : ℕ) :
    ((a * a) % 8 = 1 ∨ (a * a) % 8 = 4 ∨ a % 4 = 0) ∧
    (a * a) % 3 ≠ 2 ∧
    ((a * a) % 5 ≠ 2 ∧ (a * a) % 5 ≠ 3) ∧
    ((a * a) % 7 ≠ 3 ∧ (a * a) % 7 ≠ 5 ∧ (a * a) % 7 ≠ 6) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : ∀ u ∈ List.range 8, (u * u) % 8 = 1 ∨ (u * u) % 8 = 4 ∨ u % 4 = 0 := by decide
    have hu := h (a % 8) (List.mem_range.mpr (Nat.mod_lt a (by decide)))
    simpa [Nat.mul_mod, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)] using hu
  · have h : ∀ u ∈ List.range 3, (u * u) % 3 ≠ 2 := by decide
    simpa [Nat.mul_mod] using h (a % 3) (List.mem_range.mpr (Nat.mod_lt a (by decide)))
  · have h : ∀ u ∈ List.range 5, (u * u) % 5 ≠ 2 ∧ (u * u) % 5 ≠ 3 := by decide
    simpa [Nat.mul_mod] using h (a % 5) (List.mem_range.mpr (Nat.mod_lt a (by decide)))
  · have h : ∀ u ∈ List.range 7, (u * u) % 7 ≠ 3 ∧ (u * u) % 7 ≠ 5 ∧ (u * u) % 7 ≠ 6 := by decide
    simpa [Nat.mul_mod] using h (a % 7) (List.mem_range.mpr (Nat.mod_lt a (by decide)))

theorem reduction_822335_valid (hloop : loopD 454 453 = true) :
    ¬ (∀ t ∈ triples, t ≠ (42, 98, 14) → ∀ n : ℕ,
      ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        IsSquare (x * y * (t.1 * x ^ 2 + t.2.1 * y ^ 2 + t.2.2 * z ^ 2))) := by
  intro h
  obtain ⟨a, b, c, d, hs, r, hr⟩ := h (18, 38, 18) (by decide) (by decide) 822335
  have hvalid := masksValid_eq_true
  simp only [masksValid, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hvalid
  have hok3 : ok3 a b c = false := by
    simp only [ok3, List.any_eq_false]
    intro p hp
    obtain ⟨hm, hmask⟩ := hvalid p hp
    have hr' : a * b * (18 * (a * a) + 38 * (b * b) + 18 * (c * c)) = r * r := by
      simpa [sq] using hr
    rw [hr']
    have hu := hmask (r % p.1) (Nat.mod_lt r hm)
    rw [← Nat.mul_mod] at hu
    rw [hu]
    decide
  have hok : ok4 ok3 a b c d = false := by simp [ok4, okSub, hok3]
  clear hok3 hr r h hvalid
  have sSub12 : ∀ (f : ℕ → ℕ → ℕ → Bool) u v w, okSub f v u w = okSub f u v w := by
    intro f u v w; simp only [okSub, Bool.and_comm, Bool.and_left_comm]
  have sSub23 : ∀ (f : ℕ → ℕ → ℕ → Bool) u v w, okSub f u w v = okSub f u v w := by
    intro f u v w; simp only [okSub, Bool.and_comm, Bool.and_left_comm]
  have s12 : ∀ (f : ℕ → ℕ → ℕ → Bool) u v w t, ok4 f v u w t = ok4 f u v w t := by
    intro f u v w t; simp only [ok4, sSub12 f v u, Bool.and_assoc, Bool.and_comm]
  have s34 : ∀ (f : ℕ → ℕ → ℕ → Bool) u v w t, ok4 f u v t w = ok4 f u v w t := by
    intro f u v w t; simp only [ok4, sSub23 f _ t w, Bool.and_assoc, Bool.and_comm]
  have s23 : ∀ (f : ℕ → ℕ → ℕ → Bool) u v w t, ok4 f u w v t = ok4 f u v w t := by
    intro f u v w t; simp only [ok4, sSub23 f u w v, sSub12 f w v t, Bool.and_assoc, Bool.and_comm]
  wlog hab : a ≤ b generalizing a b
  · exact this b a (by linarith) (by rwa [s12]) (by omega)
  wlog hcd : c ≤ d generalizing c d
  · exact this d c (by linarith) (by rwa [s34]) (by omega)
  wlog hac : a ≤ c generalizing a b c d
  · refine this c d hcd a b (by linarith) ?_ hab (by omega)
    rw [s23, s12, s34, s23]; exact hok
  wlog hbd : b ≤ d generalizing b d
  · refine this d (by omega) b (by linarith) ?_ (by omega) (by omega)
    rw [s23, s34, s23]; exact hok
  wlog hbc : b ≤ c generalizing b c
  · exact this b hab c (by omega) (by linarith) (by rwa [s23]) hbd hcd (by omega)
  have sq8 : ∀ k : ℕ, (k ^ 2 % 8 = 0 ∧ k % 4 = 0) ∨ (k ^ 2 % 8 = 4 ∧ k % 4 = 2) ∨
      (k ^ 2 % 8 = 1 ∧ k % 2 = 1) := by
    intro k
    have hk : ∀ u ∈ List.range 8, (u ^ 2 % 8 = 0 ∧ u % 4 = 0) ∨
        (u ^ 2 % 8 = 4 ∧ u % 4 = 2) ∨ (u ^ 2 % 8 = 1 ∧ u % 2 = 1) := by decide
    simpa [Nat.pow_mod, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8),
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)] using hk (k % 8) (List.mem_range.mpr (by omega))
  have ha8 := sq8 a; have hb8 := sq8 b; have hc8 := sq8 c; have hd8 := sq8 d
  have hmod : d % 4 ≠ 0 ∧ c % 4 ≠ 0 ∧ b % 4 ≠ 0 ∧ a % 4 ≠ 0 ∧ ¬ (d % 2 = 0 ∧ c % 2 = 0) ∧
      ¬ ((d % 2 = 0 ∨ c % 2 = 0) ∧ b % 2 = 0) ∧
      ¬ ((d % 2 = 0 ∨ c % 2 = 0 ∨ b % 2 = 0) ∧ a % 2 = 0) := by omega
  clear ha8 hb8 hc8 hd8 sq8 sSub12 sSub23 s12 s34 s23
  have hs' : a * a + b * b + c * c + d * d = 822335 := by linarith [sq a, sq b, sq c, sq d]
  have hab2 : a * a ≤ b * b := Nat.mul_le_mul hab hab
  have hac2 : a * a ≤ c * c := Nat.mul_le_mul hac hac
  have hbc2 : b * b ≤ c * c := Nat.mul_le_mul hbc hbc
  have hcd2 : c * c ≤ d * d := Nat.mul_le_mul hcd hcd
  have mono_sq : ∀ x y : ℕ, x * x ≤ y * y → x ≤ y := fun x y hxy => by nlinarith only [hxy]
  have lt_sq : ∀ x y : ℕ, x * x < y * y → x < y := fun x y hxy => by nlinarith only [hxy]
  have hstep : ∀ s n u, u * u ≤ n ∧ n < (u + 2 * s) * (u + 2 * s) →
      isqrtStep s n u * isqrtStep s n u ≤ n ∧
        n < (isqrtStep s n u + s) * (isqrtStep s n u + s) := by
    intro s n u ⟨h1, h2⟩; dsimp [isqrtStep]; split_ifs with h3
    · exact ⟨h3, by simpa [Nat.add_assoc, Nat.two_mul] using h2⟩
    · exact ⟨h1, by nlinarith only [h2, h3]⟩
  have hisqrt : ∀ n < 1048576,
      isqrt1023 n * isqrt1023 n ≤ n ∧ n < (isqrt1023 n + 1) * (isqrt1023 n + 1) := by
    intro n hn
    exact hstep 1 n _ <| hstep 2 n _ <| hstep 4 n _ <| hstep 8 n _ <|
      hstep 16 n _ <| hstep 32 n _ <| hstep 64 n _ <| hstep 128 n _ <|
        hstep 256 n _ <| hstep 512 n 0 ⟨by omega, hn⟩
  have hc1 : isqrt1023 ((822335 - d * d) / 3) ≤ c :=
    mono_sq _ _ (le_trans (hisqrt ((822335 - d * d) / 3) (by omega)).1 (by omega))
  have hc2 : c ≤ min d (isqrt1023 (822335 - d * d)) := by
    have : c < isqrt1023 (822335 - d * d) + 1 :=
      lt_sq _ _ (lt_of_le_of_lt (by omega) (hisqrt (822335 - d * d) (by omega)).2)
    omega
  have hb1 : isqrt1023 ((822335 - d * d - c * c) / 2) ≤ b :=
    mono_sq _ _ (le_trans (hisqrt ((822335 - d * d - c * c) / 2) (by omega)).1 (by omega))
  have hb2 : b ≤ min c (isqrt1023 (822335 - d * d - c * c)) := by
    have : b < isqrt1023 (822335 - d * d - c * c) + 1 :=
      lt_sq _ _ (lt_of_le_of_lt (by omega) (hisqrt (822335 - d * d - c * c) (by omega)).2)
    omega
  have ha : isqrt1023 (822335 - d * d - c * c - b * b) = a := by
    obtain ⟨h1, h2⟩ := hisqrt (822335 - d * d - c * c - b * b) (by omega)
    have hle : isqrt1023 (822335 - d * d - c * c - b * b) ≤ a := mono_sq _ _ (by omega)
    have hlt : a < isqrt1023 (822335 - d * d - c * c - b * b) + 1 := lt_sq _ _ (by omega)
    omega
  have hd_lo : 453 ≤ d := lt_sq 452 d (by omega)
  have hd_hi : d < 907 := lt_sq d 907 (by omega)
  have hd_ok := loopD_true hloop d hd_lo hd_hi
  unfold checkD at hd_ok
  rw [Bool.or_eq_true, beq_iff_eq] at hd_ok
  rcases hd_ok with hd4 | hd_ok
  · exact hmod.1 hd4
  have hr2_eq : 822335 - d * d - c * c = a * a + b * b := by omega
  have hm9 := sum2sq_mod9 a b
  have hm7 := sum2sq_modp 7 (by decide) (by decide) a b
  have hm11 := sum2sq_modp 11 (by decide) (by decide) a b
  have hm19 := sum2sq_modp 19 (by decide) (by decide) a b
  have hfa := sq_mod_filters a
  have hr3_eq : 822335 - d * d - c * c - b * b = a * a := by omega
  have handle_b_odd : ∀ hbo : checkB_odd d c (822335 - d * d - c * c) b = true,
      (d % 2 = 0 ∨ c % 2 = 0) → False := by
    intro hbo hdc_even
    have ha_odd : a % 2 = 1 := by
      by_contra hae
      have : a % 2 = 0 := by omega
      exact hmod.2.2.2.2.2.2 ⟨Or.imp_right Or.inl hdc_even, this⟩
    have ha8' : (a * a) % 8 = 1 := by
      have : (a * a) % 8 = 1 ∨ (a * a) % 8 = 4 ∨ a % 4 = 0 := hfa.1
      rcases this with h1 | h4 | h0
      · exact h1
      · have hsq4 : ∀ u ∈ List.range 8, (u * u) % 8 = 4 → u % 2 = 0 := by decide
        have := hsq4 (a % 8) (List.mem_range.mpr (by omega)) (by simpa [Nat.mul_mod] using h4)
        omega
      · omega
    unfold checkB_odd at hbo
    have ha' : isqrt1023 (a * a) = a := by rw [← hr3_eq]; exact ha
    simp only [hr3_eq, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, or_assoc] at hbo
    rcases hbo with h8 | h3 | h5a | h5b | h7a | h7b | h7c | hne | htrue
    · exact h8 ha8'
    · exact hfa.2.1 h3
    · exact hfa.2.2.1.1 h5a
    · exact hfa.2.2.1.2 h5b
    · exact hfa.2.2.2.1 h7a
    · exact hfa.2.2.2.2.1 h7b
    · exact hfa.2.2.2.2.2 h7c
    · exact hne (by rw [ha'])
    · rw [ha', hok] at htrue; exact Bool.false_ne_true htrue
  by_cases hd2 : d % 2 = 0
  · simp only [hd2, beq_self_eq_true, ↓reduceIte] at hd_ok
    have hc_odd : c % 2 = 1 := by
      by_contra hce
      exact hmod.2.2.2.2.1 ⟨hd2, by omega⟩
    have hb_odd : b % 2 = 1 := by
      by_contra hbe
      exact hmod.2.2.2.2.2.1 ⟨Or.inl hd2, by omega⟩
    set cLo := isqrt1023 ((822335 - d * d) / 3)
    set cHi := min d (isqrt1023 (822335 - d * d))
    set cStart := if cLo % 2 == 0 then cLo + 1 else cLo
    set cCnt := if cStart ≤ cHi then (cHi - cStart) / 2 + 1 else 0
    have hcStart_odd : cStart % 2 = 1 := by dsimp [cStart]; split_ifs with h <;> simp only [beq_iff_eq] at * <;> omega
    have hcStart_le : cStart ≤ c := by dsimp [cStart]; split_ifs with h <;> simp only [beq_iff_eq] at * <;> omega
    have hc_lt : c < cStart + 2 * cCnt := by dsimp [cCnt]; split_ifs with h <;> omega
    have hc_ok := loopC_evenD_true hd_ok c hcStart_le hc_lt (by omega)
    unfold checkC_evenD at hc_ok
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, or_assoc] at hc_ok
    rcases hc_ok with h9a | h9b | ⟨h7a, h7b⟩ | ⟨h11a, h11b⟩ | ⟨h19a, h19b⟩ | hb_loop
    · rw [hr2_eq] at h9a; exact hm9.1 h9a
    · rw [hr2_eq] at h9b; exact hm9.2 h9b
    · rw [hr2_eq] at h7a h7b; exact h7b (hm7 h7a)
    · rw [hr2_eq] at h11a h11b; exact h11b (hm11 h11a)
    · rw [hr2_eq] at h19a h19b; exact h19b (hm19 h19a)
    · set bLo := isqrt1023 ((822335 - d * d - c * c) / 2)
      set bHi := min c (isqrt1023 (822335 - d * d - c * c))
      set bStart := if bLo % 2 = 0 then bLo + 1 else bLo
      set bCnt := if bStart ≤ bHi then (bHi - bStart) / 2 + 1 else 0
      have hbStart_odd : bStart % 2 = 1 := by dsimp [bStart]; split_ifs with h <;> omega
      have hbStart_le : bStart ≤ b := by dsimp [bStart]; split_ifs with h <;> omega
      have hb_lt : b < bStart + 2 * bCnt := by dsimp [bCnt]; split_ifs with h <;> omega
      have hbo := loopB_odd_true hb_loop b hbStart_le hb_lt (by omega)
      exact handle_b_odd hbo (Or.inl hd2)
  · have hd2b : (d % 2 == 0) = false := beq_false_of_ne hd2
    simp only [hd2b, Bool.false_eq_true, ↓reduceIte] at hd_ok
    have hc_ok := loopC_oddD_true hd_ok c hc1 (by omega)
    unfold checkC_oddD at hc_ok
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, or_assoc] at hc_ok
    rcases hc_ok with hc4 | h9a | h9b | ⟨h7a, h7b⟩ | ⟨h11a, h11b⟩ | ⟨h19a, h19b⟩ | hb_loop
    · exact hmod.2.1 hc4
    · rw [hr2_eq] at h9a; exact hm9.1 h9a
    · rw [hr2_eq] at h9b; exact hm9.2 h9b
    · rw [hr2_eq] at h7a h7b; exact h7b (hm7 h7a)
    · rw [hr2_eq] at h11a h11b; exact h11b (hm11 h11a)
    · rw [hr2_eq] at h19a h19b; exact h19b (hm19 h19a)
    · by_cases hc2 : c % 2 = 0
      · rw [if_pos hc2] at hb_loop
        have hb_odd : b % 2 = 1 := by
          by_contra hbe
          exact hmod.2.2.2.2.2.1 ⟨Or.inr hc2, by omega⟩
        set bLo := isqrt1023 ((822335 - d * d - c * c) / 2)
        set bHi := min c (isqrt1023 (822335 - d * d - c * c))
        set bStart := if bLo % 2 = 0 then bLo + 1 else bLo
        set bCnt := if bStart ≤ bHi then (bHi - bStart) / 2 + 1 else 0
        have hbStart_odd : bStart % 2 = 1 := by dsimp [bStart]; split_ifs with h <;> omega
        have hbStart_le : bStart ≤ b := by dsimp [bStart]; split_ifs with h <;> omega
        have hb_lt : b < bStart + 2 * bCnt := by dsimp [bCnt]; split_ifs with h <;> omega
        have hbo := loopB_odd_true hb_loop b hbStart_le hb_lt (by omega)
        exact handle_b_odd hbo (Or.inr hc2)
      · rw [if_neg hc2] at hb_loop
        have hba := loopB_any_true hb_loop b hb1 (by omega)
        unfold checkB_any at hba
        have ha' : isqrt1023 (a * a) = a := by rw [← hr3_eq]; exact ha
        simp only [hr3_eq, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, or_assoc] at hba
        rcases hba with hb4 | ⟨h8a, h8b⟩ | h3 | h5a | h5b | h7a | h7b | h7c | hne | htrue
        · exact hmod.2.2.1 hb4
        · rcases hfa.1 with h1 | h4 | h0
          · exact h8a h1
          · exact h8b h4
          · exact hmod.2.2.2.1 h0
        · exact hfa.2.1 h3
        · exact hfa.2.2.1.1 h5a
        · exact hfa.2.2.1.2 h5b
        · exact hfa.2.2.2.1 h7a
        · exact hfa.2.2.2.2.1 h7b
        · exact hfa.2.2.2.2.2 h7c
        · exact hne (by rw [ha'])
        · rw [ha', hok] at htrue; exact Bool.false_ne_true htrue

theorem reduction_822335_main_valid (hloop : loopD 454 453 = true) :
    ¬ (∀ t ∈ triples, ∀ n : ℕ,
      ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        IsSquare (x * y * (t.1 * x ^ 2 + t.2.1 * y ^ 2 + t.2.2 * z ^ 2))) :=
  fun h => reduction_822335_valid hloop (fun t ht _ => h t ht)

theorem conjecture_3_variants_remaining_triples_disproof :
    ¬ (∀ t ∈ triples, t ≠ (42, 98, 14) → ∀ n : ℕ,
      ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        IsSquare (x * y * (t.1 * x ^ 2 + t.2.1 * y ^ 2 + t.2.2 * z ^ 2))) :=
  reduction_822335_valid (by decide +kernel)

theorem conjecture_3_disproof :
    ¬ (∀ t ∈ triples, ∀ n : ℕ,
      ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        IsSquare (x * y * (t.1 * x ^ 2 + t.2.1 * y ^ 2 + t.2.2 * z ^ 2))) :=
  fun h => conjecture_3_variants_remaining_triples_disproof (fun t ht _ => h t ht)


theorem conjecture_3 :
    ¬ ∀ t ∈ triples, ∀ n : ℕ,
      ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        IsSquare (x * y * (t.1 * x ^ 2 + t.2.1 * y ^ 2 + t.2.2 * z ^ 2)) :=
  conjecture_3_disproof

end OeisA261876
