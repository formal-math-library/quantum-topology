/-
The bracket of all lattice vectors from the bracket of few basic pairs.
-/
import Canon.Lemmas.EllipticHall.EmptyTriangle
import Canon.Lemmas.EllipticHall.QuantumTorus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# The bracket of all pairs from basic pairs

Let `w : ℤ² → A` be a family in an algebra and call `[w x, w y] = (s^D - s^(-D)) w (x + y)`,
`D = det x y`, the bracket of the pair.  An interior lattice point of the triangle `0, x, x + y`
reduces the bracket to smaller determinants by the Jacobi identity.  An empty triangle with `y` of
length `|D| ≥ 3` splits as `y = (-x) + (x + y)`, and the two triangles that remain have interior
points.  So the bracket follows for all pairs from commutation on lines, the pairs of primitive
vectors whose sum has length `|D|`, and the pairs of determinant `2` with `x` primitive and `y` of
length `2`.

## Main results

* `EllipticHall.satisfiesBracket_of_bases`: the bracket of all pairs.
-/

noncomputable section

namespace EllipticHall

variable {R : Type*} [CommRing R]

/-- The difference of the exponent zero. -/
theorem qDiff_zero (s : Rˣ) : qDiff s 0 = 0 := by simp [qDiff]

/-- No difference of a non-zero exponent vanishes when `s` has infinite order. -/
theorem qDiff_ne_zero (s : Rˣ) (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Rˣ) ≠ 1) {n : ℤ} (hn : n ≠ 0) :
    qDiff s n ≠ 0 := fun h => hs (n + n) (by omega) (by
  have h' : (s ^ n : Rˣ) = s ^ (-n) := Units.ext (sub_eq_zero.1 h)
  rw [zpow_add]; nth_rewrite 2 [h']; rw [← zpow_add, add_neg_cancel, zpow_zero])

/-- The determinant is additive in the first vector. -/
theorem det_add_left (a b y : ℤ × ℤ) : det (a + b) y = det a y + det b y := by
  simp [det]; ring

/-- The determinant is additive in the second vector. -/
theorem det_add_right (a b y : ℤ × ℤ) : det a (b + y) = det a b + det a y := by
  simp [det]; ring

/-- The determinant is homogeneous in the first vector. -/
theorem det_smul_left (c : ℤ) (a b : ℤ × ℤ) : det (c • a) b = c * det a b := by
  simp [det]; ring

/-- The determinant is homogeneous in the second vector. -/
theorem det_smul_right (c : ℤ) (a b : ℤ × ℤ) : det a (c • b) = c * det a b := by
  simp [det]; ring

/-- A column of a matrix of determinant `±1` is primitive. -/
theorem deg_eq_one_of_det {a b : ℤ × ℤ} (h : det a b = 1 ∨ det a b = -1) : deg a = 1 := by
  have h1 : (deg a : ℤ) ∣ det a b :=
    dvd_sub ((Int.gcd_dvd_left _ _).mul_right _) ((Int.gcd_dvd_right _ _).mul_right _)
  apply Nat.dvd_one.1
  apply Int.natCast_dvd_natCast.1
  rcases h with h | h <;> rw [h] at h1 <;> simpa using h1

/-- The primitive part is primitive. -/
theorem deg_primitivePart {x : ℤ × ℤ} (hx : x ≠ 0) : deg (primitivePart x) = 1 := by
  have h := congrArg deg (deg_zsmul_primitivePart x)
  rw [deg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, Int.gcd_mul_left,
    Int.natAbs_natCast] at h
  exact Nat.eq_of_mul_eq_mul_left (deg_pos hx) (h.trans (mul_one _).symm)

/-- A primitive vector has every determinant with some vector. -/
theorem exists_det_eq {x : ℤ × ℤ} (hx : deg x = 1) (c : ℤ) : ∃ u, det x u = c := by
  refine ⟨(-c * Int.gcdB x.1 x.2, c * Int.gcdA x.1 x.2), ?_⟩
  have h := Int.gcd_eq_gcd_ab x.1 x.2
  rw [show Int.gcd x.1 x.2 = 1 from hx] at h
  simp only [det]
  push_cast at h
  linear_combination -c * h

/-- An empty triangle without primitive `x` or `y` doubles a triangle of determinant `±1`. -/
theorem eq_two_of_emptyTriangle {p q : ℤ × ℤ} {d g : ℕ} (hd : 2 ≤ d) (hg : 2 ≤ g)
    (hp : deg p = 1) (h : IsEmptyTriangle ((d : ℤ) • p) ((g : ℤ) • q)) :
    d = 2 ∧ g = 2 ∧ (det p q = 1 ∨ det p q = -1) := by
  obtain ⟨hD, hE⟩ := h
  rw [det_smul_left, det_smul_right] at hD hE
  have hk : det p q ≠ 0 := fun hk => hD (by simp [hk])
  have hk2 : 0 < det p q * det p q := mul_self_pos.2 hk
  have hdg : (((d : ℤ) - 1) * g) ≤ d := by
    by_contra hlt
    push Not at hlt
    have e1 : det (((d : ℤ) - 1) • p + q) ((d : ℤ) • p + (g : ℤ) • q) =
        (((d : ℤ) - 1) * g - d) * det p q := by simp [det]; ring
    have e2 : det ((d : ℤ) • p) (((d : ℤ) - 1) • p + q) = d * det p q := by simp [det]; ring
    refine hE (((d : ℤ) - 1) • p + q) ⟨?_, ?_, ?_⟩ <;> simp only [e1, e2]
    · nlinarith [mul_pos (mul_pos (sub_pos.2 hlt) hk2) (show (0 : ℤ) < d * g by positivity)]
    · rw [show (d : ℤ) * det p q * ((d : ℤ) * ((g : ℤ) * det p q)) =
        (d * d * g : ℤ) * (det p q * det p q) by ring]
      positivity
    · nlinarith [mul_pos hk2 (show (0 : ℤ) < d * g * g by positivity)]
  obtain rfl : d = 2 := by
    have : (d : ℤ) ≤ 2 := by nlinarith
    omega
  obtain rfl : g = 2 := by
    push_cast at hdg
    omega
  refine ⟨rfl, rfl, ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨σ, hσ, hK⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ 2 ≤ σ * det p q := by
    rcases le_total 0 (det p q) with h' | h'
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  obtain ⟨u, hu⟩ := exists_det_eq hp σ
  generalize hKd : σ * det p q = L at hK
  have hkL : det p q = σ * L := by rcases hσ with rfl | rfl <;> omega
  have r0 := Int.emod_nonneg (σ * det u q) (show L ≠ 0 by omega)
  have r1 := Int.emod_lt_of_pos (σ * det u q) (show 0 < L by omega)
  have hmod := Int.emod_add_mul_ediv (σ * det u q) L
  generalize hz : u + (1 - σ * det u q / L) • p = z
  have e1 : det z (((2 : ℕ) : ℤ) • p + ((2 : ℕ) : ℤ) • q) = 2 * σ * (σ * det u q % L + L - 1) := by
    subst hz
    simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      at *
    rcases hσ with rfl | rfl <;> push_cast
    · linear_combination -2 * hu + 2 * (1 - 1 * (u.1 * q.2 - u.2 * q.1) / L) * hkL - 2 * hmod
    · linear_combination -2 * hu + 2 * (1 - -1 * (u.1 * q.2 - u.2 * q.1) / L) * hkL + 2 * hmod
  have e2 : det (((2 : ℕ) : ℤ) • p) z = 2 * σ := by
    subst hz
    simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
    push_cast
    linear_combination 2 * hu
  refine hE z ⟨?_, ?_, ?_⟩ <;> simp only [e1, e2, hkL] <;>
    rcases hσ with rfl | rfl <;> push_cast <;> nlinarith

variable {A : Type*} [Ring A] [Algebra R A]

/-- The family `w` has the bracket `[w x, w y] = (s^D - s^(-D)) w (x + y)` at the pair `x, y`,
with `D = det x y`. -/
def SatisfiesBracket (s : Rˣ) (w : ℤ × ℤ → A) (x y : ℤ × ℤ) : Prop :=
  w x * w y - w y * w x = qDiff s (det x y) • w (x + y)

variable {s : Rˣ} {w : ℤ × ℤ → A}

/-- The bracket is antisymmetric. -/
theorem SatisfiesBracket.symm {x y : ℤ × ℤ} (h : SatisfiesBracket s w x y) :
    SatisfiesBracket s w y x := by
  have hd : det y x = -det x y := by simp [det]; ring
  unfold SatisfiesBracket at *
  rw [hd, qDiff_neg, add_comm y x, neg_smul, ← h, neg_sub]

/-- The product rule of the differences `s^n - s^(-n)` behind the Jacobi identity. -/
theorem qDiff_jacobi (s : Rˣ) (a b c : ℤ) :
    qDiff s b * qDiff s (a + c) - qDiff s c * qDiff s (b - a) = qDiff s a * qDiff s (b + c) := by
  simp only [qDiff, sub_eq_add_neg b a, neg_add, neg_neg, zpow_add, Units.val_mul]
  ring

/-- By the Jacobi identity the bracket passes to a sum of two vectors. -/
theorem satisfiesBracket_of_split {a b y : ℤ × ℤ} (hab : IsUnit (qDiff s (det a b)))
    (h1 : SatisfiesBracket s w a b) (h2 : SatisfiesBracket s w b y)
    (h3 : SatisfiesBracket s w a y) (h4 : SatisfiesBracket s w a (b + y))
    (h5 : SatisfiesBracket s w b (a + y)) :
    SatisfiesBracket s w (a + b) y := by
  unfold SatisfiesBracket at *
  refine hab.smul_left_cancel.1 ?_
  rw [smul_sub, ← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm, ← h1]
  rw [show (w a * w b - w b * w a) * w y - w y * (w a * w b - w b * w a) =
    (w a * (w b * w y - w y * w b) - (w b * w y - w y * w b) * w a) -
      (w b * (w a * w y - w y * w a) - (w a * w y - w y * w a) * w b) by noncomm_ring,
    h2, h3, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, ← smul_sub, ← smul_sub, h4, h5, smul_smul, smul_smul, smul_smul,
    ← add_assoc, ← add_assoc, add_comm b a, ← sub_smul]
  congr 1
  have e1 : det a (b + y) = det a b + det a y := det_add_right a b y
  have e2 : det b (a + y) = det b y - det a b := by simp [det]; ring
  have e3 : det (a + b) y = det a y + det b y := by simp [det]; ring
  rw [e1, e2, e3, add_comm (det a y) (det b y)]
  linear_combination qDiff_jacobi s (det a b) (det b y) (det a y)

variable (hs : ∀ n : ℤ, n ≠ 0 → IsUnit (qDiff s n))

include hs in
/-- An interior point reduces the bracket to smaller determinants. -/
theorem satisfiesBracket_of_not_empty {x y : ℤ × ℤ} (hD : det x y ≠ 0)
    (ih : ∀ a b, (det a b).natAbs < (det x y).natAbs → SatisfiesBracket s w a b)
    (h : ¬ IsEmptyTriangle x y) : SatisfiesBracket s w x y := by
  simp only [IsEmptyTriangle, not_and, not_forall, not_not] at h
  obtain ⟨a, h1, h2, h3⟩ := h hD
  obtain ⟨b, rfl⟩ : ∃ b, x = a + b := ⟨x - a, by abel⟩
  have hlt : ∀ {e D : ℤ}, -(D * D) < e * D → e * D < D * D → e.natAbs < D.natAbs := by
    intro e D l r
    rcases lt_trichotomy D 0 with hD' | hD' | hD'
    · have : D < e ∧ e < -D := ⟨by nlinarith, by nlinarith⟩
      omega
    · subst hD'; simp at l
    · have : -D < e ∧ e < D := ⟨by nlinarith, by nlinarith⟩
      omega
  have eD : det (a + b) y = det a y + det b y := by simp [det]; ring
  have e1 : det a (a + b + y) = det a b + det a y := by simp [det]; ring
  have e2 : det (a + b) a = -det a b := by simp [det]; ring
  have e4 : det b (a + y) = -det a b + det b y := by simp [det]; ring
  have e5 : det a (b + y) = det a b + det a y := by simp [det]; ring
  rw [e1, eD] at h1
  rw [e2, eD] at h2
  rw [e1, e2, eD] at h3
  refine satisfiesBracket_of_split (hs _ fun he => ?_) (ih _ _ (hlt ?_ ?_))
    (ih _ _ (hlt ?_ ?_)) (ih _ _ (hlt ?_ ?_)) (ih _ _ (hlt ?_ ?_)) (ih _ _ (hlt ?_ ?_))
  · simp [he] at h2
  all_goals (try simp only [e4, e5, eD])
  all_goals linarith

variable (hline : ∀ x y, det x y = 0 → Commute (w x) (w y))
  (hprim : ∀ x y, deg x = 1 → deg y = 1 → deg (x + y) = (det x y).natAbs →
    SatisfiesBracket s w x y)
  (htwo : ∀ x y, deg x = 1 → deg y = 2 → det x y = 2 → SatisfiesBracket s w x y)

include hline in
/-- The bracket holds on a line. -/
theorem satisfiesBracket_of_det_eq_zero {x y : ℤ × ℤ} (h : det x y = 0) :
    SatisfiesBracket s w x y := by
  simp [SatisfiesBracket, h, (hline x y h).eq, qDiff]

/-- Opposite vectors have one length. -/
theorem deg_neg_vec (x : ℤ × ℤ) : deg (-x) = deg x := by simp [deg]

include hs hline hprim htwo in
/-- The bracket of an empty triangle whose side `y` has the length `|det x y|`. -/
theorem satisfiesBracket_of_deg_right {x y : ℤ × ℤ} (hx : deg x = 1) (hxy : deg (x + y) = 1)
    (hy : deg y = (det x y).natAbs) (hD : det x y ≠ 0)
    (ih : ∀ a b, (det a b).natAbs < (det x y).natAbs → SatisfiesBracket s w a b) :
    SatisfiesBracket s w x y := by
  by_cases h1 : (det x y).natAbs = 1
  · exact hprim x y hx (hy.trans h1) (hxy.trans h1.symm)
  by_cases h2 : det x y = 2
  · exact htwo x y hx (by rw [hy, h2]; rfl) h2
  -- the multiples of `y` and of `2 x + y` by the length
  obtain ⟨q, hq⟩ : ∃ q, y = (deg y : ℤ) • q := ⟨_, (deg_zsmul_primitivePart y).symm⟩
  have hdvd : deg (2 • x + y) = (det x y).natAbs → (det x y).natAbs ∣ 2 := fun h => by
    have hk : ∀ u : ℤ × ℤ, deg u = (det x y).natAbs →
        ((det x y).natAbs : ℤ) ∣ u.1 ∧ ((det x y).natAbs : ℤ) ∣ u.2 := fun u hu =>
      ⟨hu ▸ Int.gcd_dvd_left _ _, hu ▸ Int.gcd_dvd_right _ _⟩
    obtain ⟨a1, a2⟩ := hk _ h
    obtain ⟨b1, b2⟩ := hk y hy
    have e : (Int.gcd (2 * x.1) (2 * x.2) : ℕ) = 2 := by
      rw [Int.gcd_mul_left]
      simp only [deg] at hx
      simp [hx]
    rw [← e]
    refine Int.dvd_gcd ?_ ?_
    · simpa [two_mul] using dvd_sub a1 b1
    · simpa [two_mul] using dvd_sub a2 b2
  have hneg : deg (-x) = 1 := (deg_neg_vec x).trans hx
  have d1 : det (-x) (x + y) = -det x y := by simp [det]; ring
  have d2 : det (x + y) x = -det x y := by simp [det]; ring
  have d3 : det (-x) (2 • x + y) = -det x y := by simp [det]; ring
  have e2 : x + y + x = 2 • x + y := by module
  have key : SatisfiesBracket s w (-x + (x + y)) x := by
    refine satisfiesBracket_of_split (hs _ (by rw [d1]; exact neg_ne_zero.2 hD))
      (hprim _ _ hneg hxy (by rw [neg_add_cancel_left, d1, Int.natAbs_neg, hy])) ?_
      (satisfiesBracket_of_det_eq_zero hline (by simp [det]; ring)) ?_
      (satisfiesBracket_of_det_eq_zero hline (by simp [det]))
    · by_cases h3 : deg (2 • x + y) = (det x y).natAbs
      · exact hprim _ _ hxy hx (by rw [e2, h3, d2, Int.natAbs_neg])
      refine satisfiesBracket_of_not_empty hs (by rw [d2]; exact neg_ne_zero.2 hD)
        (fun a b hab => ih a b (by rwa [d2, Int.natAbs_neg] at hab)) fun he => ?_
      rcases he.deg_cases hxy with ⟨-, hs'⟩ | ⟨-, hs'⟩
      · exact h3 (by rw [← e2, hs', d2, Int.natAbs_neg])
      · exact h1 (by rw [← Int.natAbs_neg, ← d2, ← hs', hx])
    · rw [e2]
      by_cases h3 : deg (2 • x + y) = (det x y).natAbs
      · have h4 := Nat.le_of_dvd two_pos (hdvd h3)
        exact htwo _ _ hneg (by rw [h3]; omega) (by rw [d3]; omega)
      refine satisfiesBracket_of_not_empty hs (by rw [d3]; exact neg_ne_zero.2 hD)
        (fun a b hab => ih a b (by rwa [d3, Int.natAbs_neg] at hab)) fun he => ?_
      rcases he.deg_cases hneg with ⟨-, hs'⟩ | ⟨-, hs'⟩
      · rw [show -x + (2 • x + y) = x + y by module, hxy, d3, Int.natAbs_neg] at hs'
        exact h1 hs'.symm
      · exact h3 (by rw [hs', d3, Int.natAbs_neg])
  rw [neg_add_cancel_left] at key
  exact key.symm

include hs hline hprim htwo in
/-- The bracket with a primitive vector reduces to smaller determinants. -/
theorem satisfiesBracket_of_deg_eq_one {x y : ℤ × ℤ} (hx : deg x = 1)
    (ih : ∀ a b, (det a b).natAbs < (det x y).natAbs → SatisfiesBracket s w a b) :
    SatisfiesBracket s w x y := by
  by_cases hD : det x y = 0
  · exact satisfiesBracket_of_det_eq_zero hline hD
  by_cases he : IsEmptyTriangle x y
  swap
  · exact satisfiesBracket_of_not_empty hs hD ih he
  rcases he.deg_cases hx with ⟨hy, hxy⟩ | ⟨hxy, hy⟩
  · exact hprim x y hx hy hxy
  · exact satisfiesBracket_of_deg_right hs hline hprim htwo hx hxy hy hD ih

include hs hline hprim htwo in
/-- Commutation on lines, the pairs of primitive vectors with a sum of length `|det|`, and the
pairs of determinant `2` with sides of lengths `1` and `2` give the bracket of all pairs. -/
theorem satisfiesBracket_of_bases (x y : ℤ × ℤ) : SatisfiesBracket s w x y := by
  induction hn : (det x y).natAbs using Nat.strong_induction_on generalizing x y with
  | _ n ihn =>
    have ih : ∀ a b, (det a b).natAbs < (det x y).natAbs → SatisfiesBracket s w a b :=
      fun a b hab => ihn _ (hn ▸ hab) a b rfl
    by_cases hD : det x y = 0
    · exact satisfiesBracket_of_det_eq_zero hline hD
    by_cases he : IsEmptyTriangle x y
    swap
    · exact satisfiesBracket_of_not_empty hs hD ih he
    by_cases h1 : deg x = 1
    · exact satisfiesBracket_of_deg_eq_one hs hline hprim htwo h1 ih
    by_cases h2 : deg y = 1
    · refine (satisfiesBracket_of_deg_eq_one hs hline hprim htwo h2 fun a b hab =>
        ih a b ?_).symm
      rwa [show det y x = -det x y by simp [det]; ring, Int.natAbs_neg] at hab
    have hx : x ≠ 0 := fun hh => hD (by simp [hh, det])
    have hy : y ≠ 0 := fun hh => hD (by simp [hh, det])
    have := deg_pos hx
    have := deg_pos hy
    have hE := he
    rw [← deg_zsmul_primitivePart x, ← deg_zsmul_primitivePart y] at hE
    obtain ⟨hd, hg, hk⟩ :=
      eq_two_of_emptyTriangle (by omega) (by omega) (deg_primitivePart hx) hE
    rw [← deg_zsmul_primitivePart x, ← deg_zsmul_primitivePart y, hd, hg] at ih ⊢
    generalize primitivePart x = p at *
    generalize primitivePart y = q at *
    push_cast at ih ⊢
    have hlt : ∀ a b : ℤ × ℤ, (det a b).natAbs < 4 → SatisfiesBracket s w a b :=
      fun a b hab => ih a b (by
        have : det ((2 : ℤ) • p) ((2 : ℤ) • q) = 4 * det p q := by simp [det]; ring
        omega)
    have e : (2 : ℤ) • p = (p + q) + (p - q) := by module
    rw [e]
    have d1 : det (p + q) (p - q) = -2 * det p q := by simp [det]; ring
    have d2 : det (p - q) ((2 : ℤ) • q) = 2 * det p q := by simp [det]; ring
    have d3 : det (p + q) ((2 : ℤ) • q) = 2 * det p q := by simp [det]; ring
    have d4 : det (p + q) (p - q + (2 : ℤ) • q) = 0 := by simp [det]; ring
    have d5 : det (p - q) (p + q + (2 : ℤ) • q) = 4 * det p q := by simp [det]; ring
    have d6 : det (p - q) q = det p q := by simp [det]; ring
    exact satisfiesBracket_of_split (hs _ (by omega)) (hlt _ _ (by omega))
      (hlt _ _ (by omega)) (hlt _ _ (by omega)) (satisfiesBracket_of_det_eq_zero hline d4)
      (satisfiesBracket_of_deg_eq_one hs hline hprim htwo
        (deg_eq_one_of_det (b := q) (by omega)) fun a b hab => hlt a b (by omega))

end EllipticHall
