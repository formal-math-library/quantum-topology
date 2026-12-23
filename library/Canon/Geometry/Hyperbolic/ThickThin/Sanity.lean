import Canon.Geometry.Hyperbolic.ThickThin
import Canon.Lemmas.Hyperbolic.LineIsometries
import Canon.Lemmas.Hyperbolic.LorentzSums
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Tests: the hyperboloid model of hyperbolic space

`Hyperboloid.minkowskiForm` is the Lorentz form `-v₀ w₀ + v₁ w₁ + ⋯ + vₙ wₙ` on `ℝⁿ⁺¹` and
`Hyperboloid.upperSheet n` is the sheet `⟨x, x⟩ = -1`, `x₀ > 0` of the hyperboloid, the
hyperboloid model of hyperbolic `n`-space.  The tests check that

* the form is symmetric, bilinear and non-degenerate, of signature `(n, 1)` with the negative
  direction first, and is the polar form of the Lorentz quadratic form `Hyperboloid.lorentzForm`;
* on the upper sheet `⟨x, y⟩ ≤ -1`, with equality only for `x = y`, so that the hyperbolic
  distance `arcosh (-⟨x, y⟩)` is defined and separates points, and the form is positive definite
  on the tangent spaces `x^⊥` of the sheet;
* the upper sheet is the graph `x₀ = √(1 + x₁² + ⋯ + xₙ²)`, a point for `n = 0` and the branch
  `(cosh t, sinh t)` of the hyperbola for `n = 1`; it excludes the lower sheet, the origin and the
  space-like and light-like vectors, and it is `Hyperboloid.sheet`.
-/

namespace Hyperboloid.ThickThinSanity

open Set Finset

variable {n : ℕ}

/-! ### The Minkowski form -/

/-- The form is symmetric. -/
theorem minkowskiForm_comm (v w : Fin (n + 1) → ℝ) : minkowskiForm v w = minkowskiForm w v := by
  simp only [minkowskiForm, mul_comm]

/-- The form is additive in its first argument. -/
theorem minkowskiForm_add_left (u v w : Fin (n + 1) → ℝ) :
    minkowskiForm (u + v) w = minkowskiForm u w + minkowskiForm v w := by
  simp only [minkowskiForm, Pi.add_apply, add_mul, sum_add_distrib]
  ring

/-- The form is homogeneous in its first argument. -/
theorem minkowskiForm_smul_left (a : ℝ) (v w : Fin (n + 1) → ℝ) :
    minkowskiForm (a • v) w = a * minkowskiForm v w := by
  simp only [minkowskiForm, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
  ring

/-- The form is additive in its second argument. -/
theorem minkowskiForm_add_right (u v w : Fin (n + 1) → ℝ) :
    minkowskiForm u (v + w) = minkowskiForm u v + minkowskiForm u w := by
  rw [minkowskiForm_comm, minkowskiForm_add_left, minkowskiForm_comm v, minkowskiForm_comm w]

/-- The form is homogeneous in its second argument. -/
theorem minkowskiForm_smul_right (a : ℝ) (v w : Fin (n + 1) → ℝ) :
    minkowskiForm v (a • w) = a * minkowskiForm v w := by
  rw [minkowskiForm_comm, minkowskiForm_smul_left, minkowskiForm_comm]

/-- In the plane the form is `-(a c) + b d`: the first coordinate is the negative one. -/
theorem minkowskiForm_two (a b c d : ℝ) : minkowskiForm ![a, b] ![c, d] = -(a * c) + b * d := by
  simp [minkowskiForm]

/-- In dimension three the form is `-(a₀ b₀) + a₁ b₁ + a₂ b₂`. -/
theorem minkowskiForm_three (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    minkowskiForm ![a₀, a₁, a₂] ![b₀, b₁, b₂] = -(a₀ * b₀) + a₁ * b₁ + a₂ * b₂ := by
  simp [minkowskiForm, Fin.sum_univ_succ]
  ring

/-- The form on the plane, for two vectors not given by their coordinates. -/
theorem minkowskiForm_fin_two (v w : Fin 2 → ℝ) :
    minkowskiForm v w = -(v 0 * w 0) + v 1 * w 1 := by
  simp [minkowskiForm]

/-- The form in dimension three, for two vectors not given by their coordinates. -/
theorem minkowskiForm_fin_three (v w : Fin 3 → ℝ) :
    minkowskiForm v w = -(v 0 * w 0) + (v 1 * w 1 + v 2 * w 2) := by
  simp [minkowskiForm, Fin.sum_univ_two]

/-- The standard basis is orthogonal, the first vector has square `-1` and the others have square
`1`: the form has signature `(n, 1)`. -/
theorem minkowskiForm_single (i j : Fin (n + 1)) :
    minkowskiForm (Pi.single i 1) (Pi.single j 1) =
      if i = j then (if i = 0 then -1 else 1) else 0 := by
  simp only [minkowskiForm]
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp [Fin.succ_ne_zero]
    | succ j => simp [Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm]
  | succ i =>
    induction j using Fin.cases with
    | zero => simp [Fin.succ_ne_zero]
    | succ j =>
      by_cases h : i = j
      · subst h
        have hs : ∑ k : Fin n, (Pi.single i.succ (1 : ℝ) : Fin (n + 1) → ℝ) k.succ *
            (Pi.single i.succ (1 : ℝ) : Fin (n + 1) → ℝ) k.succ = 1 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk
            simp [hk]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        simp [hs, (Fin.succ_ne_zero i).symm]
      · have h' : ∀ k : Fin n, (Pi.single i.succ (1 : ℝ) : Fin (n + 1) → ℝ) k.succ *
            (Pi.single j.succ (1 : ℝ) : Fin (n + 1) → ℝ) k.succ = 0 := by
          intro k
          by_cases hk : k = i
          · subst hk
            simp [h]
          · simp [Pi.single_apply, hk]
        simp [h, h', (Fin.succ_ne_zero i).symm, (Fin.succ_ne_zero j).symm]

/-- The value of the form against a vector of the standard basis: minus the first coordinate, or
one of the other coordinates. -/
theorem minkowskiForm_single_right (v : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    minkowskiForm v (Pi.single j 1) = if j = 0 then -v 0 else v j := by
  simp only [minkowskiForm]
  induction j using Fin.cases with
  | zero => simp [Fin.succ_ne_zero]
  | succ j =>
    rw [Finset.sum_eq_single j]
    · simp [Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm]
    · intro k _ hk
      simp [hk]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

/-- The form is non-degenerate. -/
theorem eq_zero_of_minkowskiForm_eq_zero (v : Fin (n + 1) → ℝ)
    (h : ∀ w, minkowskiForm v w = 0) : v = 0 := by
  funext j
  have hj := h (Pi.single j 1)
  rw [minkowskiForm_single_right] at hj
  by_cases h0 : j = 0
  · subst h0
    simpa using hj
  · simpa [h0] using hj

/-- The square of a vector for the form is its value under the Lorentz quadratic form. -/
theorem minkowskiForm_self (x : Fin (n + 1) → ℝ) : minkowskiForm x x = lorentzForm n x := by
  simp [minkowskiForm, lorentzForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_succ,
    Fin.succ_ne_zero]

/-- The form is the polar form of the Lorentz quadratic form. -/
theorem minkowskiForm_eq_polar (v w : Fin (n + 1) → ℝ) :
    2 * minkowskiForm v w = lorentzForm n (v + w) - lorentzForm n v - lorentzForm n w := by
  rw [← minkowskiForm_self, ← minkowskiForm_self, ← minkowskiForm_self, minkowskiForm_add_left,
    minkowskiForm_add_right, minkowskiForm_add_right, minkowskiForm_comm w v]
  ring

/-- The reversed Cauchy–Schwarz inequality: two points of the upper sheet have product at most
`-1`.  So `-⟨x, y⟩ ≥ 1`, and the hyperbolic distance `arcosh (-⟨x, y⟩)` is defined. -/
theorem minkowskiForm_le_neg_one {x y : Fin (n + 1) → ℝ} (hx : x ∈ upperSheet n)
    (hy : y ∈ upperSheet n) : minkowskiForm x y ≤ -1 := by
  obtain ⟨hx1, hx0⟩ := hx
  obtain ⟨hy1, hy0⟩ := hy
  simp only [minkowskiForm] at hx1 hy1 ⊢
  have h := Finset.one_add_sum_mul_le_mul (s := Finset.univ) (f := fun i : Fin n => x i.succ)
    (g := fun i : Fin n => y i.succ) hx0 hy0 (by linarith) (by linarith)
  linarith

/-- Two points of the upper sheet have product `-1` only if they are equal. -/
theorem minkowskiForm_eq_neg_one_iff {x y : Fin (n + 1) → ℝ} (hx : x ∈ upperSheet n)
    (hy : y ∈ upperSheet n) : minkowskiForm x y = -1 ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ hx.1⟩
  obtain ⟨hx1, hx0⟩ := hx
  obtain ⟨hy1, hy0⟩ := hy
  simp only [minkowskiForm] at hx1 hy1 h
  obtain ⟨h0, h1⟩ := Finset.eq_of_one_add_sum_mul_eq_mul (s := Finset.univ)
    (f := fun i : Fin n => x i.succ) (g := fun i : Fin n => y i.succ) hx0 hy0 (by linarith)
    (by linarith) (by linarith)
  funext j
  induction j using Fin.cases with
  | zero => exact h0
  | succ j => exact h1 j (Finset.mem_univ j)

/-- The form is positive definite on the tangent space `x^⊥` of the upper sheet at a point `x`:
it makes the sheet a Riemannian manifold. -/
theorem minkowskiForm_pos_of_orthogonal {x v : Fin (n + 1) → ℝ} (hx : x ∈ upperSheet n)
    (hv : minkowskiForm x v = 0) (hv0 : v ≠ 0) : 0 < minkowskiForm v v := by
  obtain ⟨hx1, hx0⟩ := hx
  simp only [minkowskiForm] at hx1 hv ⊢
  have h := Finset.sum_mul_self_le_mul_sub (s := Finset.univ) (f := fun i : Fin n => x i.succ)
    (g := fun i : Fin n => v i.succ) (a := x 0) (c := v 0) (by linarith) (by linarith)
  have hS : 0 ≤ ∑ i : Fin n, v i.succ * v i.succ :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have ha : 0 < x 0 * x 0 := mul_pos hx0 hx0
  by_contra hneg
  have hle : ∑ i : Fin n, v i.succ * v i.succ - v 0 * v 0 ≤ 0 := by linarith
  have hS0 : ∑ i : Fin n, v i.succ * v i.succ = 0 := by nlinarith
  have hv00 : v 0 * v 0 = 0 := by nlinarith [mul_self_nonneg (v 0)]
  apply hv0
  funext j
  induction j using Fin.cases with
  | zero => exact mul_self_eq_zero.1 hv00
  | succ j =>
    exact mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 hS0 j (Finset.mem_univ j))

/-! ### The upper sheet of the hyperboloid -/

/-- The first vector of the standard basis is a point of the upper sheet. -/
theorem single_zero_mem_upperSheet : (Pi.single 0 1 : Fin (n + 1) → ℝ) ∈ upperSheet n :=
  ⟨by rw [minkowskiForm_single]; simp, by simp⟩

/-- Its opposite, on the lower sheet of the hyperboloid, is not a point of the upper sheet. -/
theorem neg_single_zero_notMem_upperSheet : -(Pi.single 0 1 : Fin (n + 1) → ℝ) ∉ upperSheet n := by
  rintro ⟨-, h⟩
  simp at h
  linarith

/-- The origin is not a point of the upper sheet. -/
theorem zero_notMem_upperSheet : (0 : Fin (n + 1) → ℝ) ∉ upperSheet n := by
  rintro ⟨-, h⟩
  simp at h

/-- The space-like vectors of the standard basis are not points of the upper sheet. -/
theorem single_succ_notMem_upperSheet (i : Fin n) :
    (Pi.single i.succ 1 : Fin (n + 1) → ℝ) ∉ upperSheet n := by
  rintro ⟨h, -⟩
  rw [minkowskiForm_single] at h
  simp [Fin.succ_ne_zero] at h
  linarith

/-- A light-like vector is not a point of the upper sheet. -/
theorem lightlike_notMem_upperSheet : (![1, 1] : Fin 2 → ℝ) ∉ upperSheet 1 := by
  rintro ⟨h, -⟩
  rw [minkowskiForm_two] at h
  norm_num at h

/-- The upper sheet is the graph of the function `√(1 + x₁² + ⋯ + xₙ²)` of the last `n`
coordinates. -/
theorem mem_upperSheet_iff_eq_sqrt (x : Fin (n + 1) → ℝ) :
    x ∈ upperSheet n ↔ x 0 = Real.sqrt (1 + ∑ i : Fin n, x i.succ ^ 2) := by
  have hS : 0 ≤ ∑ i : Fin n, x i.succ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have e : ∑ i : Fin n, x i.succ * x i.succ = ∑ i : Fin n, x i.succ ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq _).symm
  constructor
  · rintro ⟨h1, h0⟩
    simp only [minkowskiForm] at h1
    rw [← Real.sqrt_sq h0.le]
    congr 1
    rw [← e]
    linarith [sq (x 0)]
  · intro h
    have h0 : 0 < x 0 := by
      rw [h]
      exact Real.sqrt_pos.2 (by linarith)
    refine ⟨?_, h0⟩
    simp only [minkowskiForm]
    have h2 : x 0 * x 0 = 1 + ∑ i : Fin n, x i.succ ^ 2 := by
      rw [h]
      exact Real.mul_self_sqrt (by linarith)
    rw [e]
    linarith

/-- The first coordinate of a point of the upper sheet is at least `1`. -/
theorem one_le_apply_zero {x : Fin (n + 1) → ℝ} (hx : x ∈ upperSheet n) : 1 ≤ x 0 := by
  have hS : 0 ≤ ∑ i : Fin n, x i.succ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [(mem_upperSheet_iff_eq_sqrt x).1 hx]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Hyperbolic `0`-space is one point. -/
theorem upperSheet_zero : upperSheet 0 = {fun _ => 1} := by
  ext x
  rw [mem_upperSheet_iff_eq_sqrt]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Real.sqrt_one, mem_singleton_iff]
  constructor
  · intro h
    funext i
    rw [Fin.fin_one_eq_zero i, h]
  · intro h
    rw [h]

/-- Hyperbolic `1`-space is the branch `(cosh t, sinh t)` of the hyperbola `x₀² - x₁² = 1`. -/
theorem mem_upperSheet_one_iff (x : Fin 2 → ℝ) :
    x ∈ upperSheet 1 ↔ ∃ t : ℝ, x = ![Real.cosh t, Real.sinh t] := by
  constructor
  · intro hx
    refine ⟨Real.arsinh (x 1), ?_⟩
    have h := (mem_upperSheet_iff_eq_sqrt x).1 hx
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
    funext i
    fin_cases i
    · simpa [Real.cosh_arsinh] using h
    · simp [Real.sinh_arsinh]
  · rintro ⟨t, rfl⟩
    refine ⟨?_, by simpa using Real.cosh_pos t⟩
    rw [minkowskiForm_two]
    nlinarith [Real.cosh_sq t]

/-- The Lorentz boosts of the plane preserve hyperbolic `1`-space. -/
theorem boost_mem_upperSheet_one (s : ℝ) {x : Fin 2 → ℝ} (hx : x ∈ upperSheet 1) :
    ![Real.cosh s * x 0 + Real.sinh s * x 1, Real.sinh s * x 0 + Real.cosh s * x 1] ∈
      upperSheet 1 := by
  obtain ⟨t, rfl⟩ := (mem_upperSheet_one_iff x).1 hx
  refine (mem_upperSheet_one_iff _).2 ⟨s + t, ?_⟩
  simp [Real.cosh_add, Real.sinh_add]

/-- The upper sheet is the sheet `Hyperboloid.sheet` of the Lorentz quadratic form. -/
theorem upperSheet_eq_sheet : upperSheet n = sheet n := by
  ext x
  simp only [upperSheet, sheet, mem_ofPred_eq, minkowskiForm_self]

/-- The hyperbolic distance between two points of the upper sheet vanishes only if they are
equal. -/
theorem hyperbolicDist_eq_zero_iff {x y : Fin (n + 1) → ℝ} (hx : x ∈ upperSheet n)
    (hy : y ∈ upperSheet n) : hyperbolicDist x y = 0 ↔ x = y := by
  rw [hyperbolicDist, Real.arcosh_eq_zero_iff (by linarith [minkowskiForm_le_neg_one hx hy]),
    neg_eq_iff_eq_neg, minkowskiForm_eq_neg_one_iff hx hy]

/-- On hyperbolic `1`-space, the hyperbolic distance between the points with parameters `s` and
`t` is `|s - t|`: the parameter of the hyperbola is the arc length. -/
theorem hyperbolicDist_cosh_sinh (s t : ℝ) :
    hyperbolicDist ![Real.cosh s, Real.sinh s] ![Real.cosh t, Real.sinh t] = |s - t| := by
  rw [hyperbolicDist, minkowskiForm_two]
  have h : -(-(Real.cosh s * Real.cosh t) + Real.sinh s * Real.sinh t) = Real.cosh |s - t| := by
    rw [Real.cosh_abs, Real.cosh_sub]
    ring
  rw [h, Real.arcosh_cosh (abs_nonneg _)]

/-! ### The group of isometries

`Hyperboloid.lorentzGroup n` is the group of the invertible matrices that keep the form and carry
the upper sheet into itself, the group of isometries of hyperbolic `n`-space in this model.  The
tests check that

* its elements keep the hyperbolic distance;
* a matrix that keeps the form lies in it as soon as it carries the base point to a vector with
  positive first coordinate, while `-1` keeps the form and does not lie in it: it exchanges the
  two sheets;
* it holds the translations and the reflection of the hyperbolic line, the quarter turn and the
  parabolic isometries of the hyperbolic plane (these are tested with the groups that they
  generate, below); the reflection has determinant `-1`, so the group is not made of the
  isometries that keep the orientation only.
-/

open Matrix

section Isometries

variable {g : GL (Fin (n + 1)) ℝ}

/-- An isometry keeps the hyperbolic distance. -/
theorem hyperbolicDist_mulVec_mulVec (hg : g ∈ lorentzGroup n) (x y : Fin (n + 1) → ℝ) :
    hyperbolicDist ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ x)
      ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ y) = hyperbolicDist x y := by
  rw [hyperbolicDist, hg.1, hyperbolicDist]

/-- A vector of square `-1` whose form with a point of the upper sheet is negative lies on the
upper sheet too: the form of a point of the upper sheet with a point of the lower sheet is at
least `1`. -/
theorem pos_of_minkowskiForm_neg {x y : Fin (n + 1) → ℝ} (hx : x ∈ upperSheet n)
    (hy : minkowskiForm y y = -1) (hxy : minkowskiForm x y < 0) : 0 < y 0 := by
  by_contra hpos
  have hne : y 0 ≠ 0 := fun h0 => by
    rw [minkowskiForm, h0, zero_mul, neg_zero, zero_add] at hy
    linarith [Finset.sum_nonneg (s := Finset.univ) fun (i : Fin n) _ => mul_self_nonneg (y i.succ)]
  have hneg : (-1 : ℝ) • y ∈ upperSheet n :=
    ⟨by rw [minkowskiForm_smul_left, minkowskiForm_smul_right, hy]; norm_num,
      by simpa using lt_of_le_of_ne (not_lt.1 hpos) hne⟩
  have h := minkowskiForm_le_neg_one hx hneg
  rw [minkowskiForm_smul_right] at h
  linarith

/-- A matrix that keeps the form and carries the base point `(1, 0, …, 0)` to a vector with
positive first coordinate is an isometry. -/
theorem mem_lorentzGroup_of_pos
    (hform : ∀ v w, minkowskiForm ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v)
      ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ w) = minkowskiForm v w)
    (h0 : 0 < ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ Pi.single 0 1) 0) :
    g ∈ lorentzGroup n := by
  have he := single_zero_mem_upperSheet (n := n)
  have hb : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ Pi.single 0 1 ∈ upperSheet n :=
    ⟨by rw [hform]; exact he.1, h0⟩
  refine ⟨hform, fun x => ⟨fun hx => ⟨by rw [← hform, hx.1], ?_⟩, fun hx => ⟨by rw [hform, hx.1],
    pos_of_minkowskiForm_neg hb (by rw [hform, hx.1]) ?_⟩⟩⟩
  · refine pos_of_minkowskiForm_neg he (by rw [← hform, hx.1]) ?_
    rw [← hform]
    linarith [minkowskiForm_le_neg_one hb hx]
  · rw [hform]
    linarith [minkowskiForm_le_neg_one he hx]

/-- The matrix `-1` keeps the form. -/
theorem minkowskiForm_neg_one_mulVec (v w : Fin (n + 1) → ℝ) :
    minkowskiForm (((-1 : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v)
      (((-1 : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ w) =
        minkowskiForm v w := by
  simp [minkowskiForm, Matrix.neg_mulVec]

/-- The matrix `-1` is not an isometry of hyperbolic space, though it keeps the form: it carries
the upper sheet to the lower one. -/
theorem neg_one_notMem_lorentzGroup : (-1 : GL (Fin (n + 1)) ℝ) ∉ lorentzGroup n := fun h => by
  have h1 := (h.2 _).2 (single_zero_mem_upperSheet (n := n))
  rw [Units.val_neg, Units.val_one, Matrix.neg_mulVec, Matrix.one_mulVec] at h1
  exact neg_single_zero_notMem_upperSheet h1

end Isometries

/-! ### The near-identity subgroups

`Hyperboloid.nearIdentitySubgroup Γ hΓ ε x hx` is the subgroup `Γ_ε(x)` of the group `Γ` of
isometries generated by the elements that move the point `x` of the upper sheet by a hyperbolic
distance at most `ε`, and `Hyperboloid.nearIdentitySubgroup' Γ hΓ ε x hx` is the subgroup
`Γ'_ε(x)` generated by those of them whose derivative at `x`, carried back to `x` along the
geodesic, is within `ε` of the identity.  The tests check that

* `Γ'_ε(x) ≤ Γ_ε(x) ≤ Γ`, both grow with `ε` and with `Γ`, and `Γ_ε(x)` is trivial for `ε < 0`;
* the transport that carries the derivative back to `x` lands in the tangent space at `x`, is the
  identity from `x` to itself and is an isometry between the tangent spaces of two points of the
  upper sheet, so that for an isometry the condition on the derivative is the bound
  `‖P (dg v) - v‖ ≤ |ε| ‖v‖` on the tangent space at `x`;
* for the group generated by a translation of length `ℓ` of the hyperbolic line both are the
  whole group when `ℓ ≤ ε` and trivial otherwise, at every point: a translation moves every point
  by `ℓ` and its derivative is the parallel transport;
* for the group of order two generated by the reflection of the hyperbolic line in its base
  point, `Γ_ε(x)` is the whole group exactly when `x` is within `ε / 2` of the base point, and at
  the base point `Γ'_ε` is the whole group only for `ε ≥ 2`, the derivative being `-1`;
* for the group of order four generated by a quarter turn of the hyperbolic plane about its base
  point, `Γ_ε` at the base point is the whole group for `ε ≥ 0`, while `Γ'_ε` is the whole group
  for `ε ≥ √2` and trivial otherwise; the half turn lies in `Γ'_√2` though its derivative is at
  distance `2` from the identity, so the generators of `Γ'_ε(x)` are not closed under products;
* for the group generated by a parabolic isometry of the hyperbolic plane, `Γ_ε(x)` is the whole
  group for `x` far enough towards the fixed point at infinity and trivial far enough the other
  way.
-/

section General

variable (Γ : Subgroup (GL (Fin (n + 1)) ℝ)) (hΓ : Γ ≤ lorentzGroup n) (ε : ℝ)
  (x : Fin (n + 1) → ℝ) (hx : x ∈ upperSheet n)

/-- `Γ_ε(x)` is a subgroup of `Γ`. -/
theorem nearIdentitySubgroup_le : nearIdentitySubgroup Γ hΓ ε x hx ≤ Γ :=
  (Subgroup.closure_le Γ).2 fun _ hg => hg.1

/-- `Γ'_ε(x)` is a subgroup of `Γ_ε(x)`. -/
theorem nearIdentitySubgroup'_le :
    nearIdentitySubgroup' Γ hΓ ε x hx ≤ nearIdentitySubgroup Γ hΓ ε x hx :=
  Subgroup.closure_mono fun _ hg => ⟨hg.1, hg.2.1⟩

/-- The trivial group has trivial near-identity subgroups. -/
theorem nearIdentitySubgroup_bot : nearIdentitySubgroup ⊥ bot_le ε x hx = ⊥ :=
  le_bot_iff.1 (nearIdentitySubgroup_le ⊥ bot_le ε x hx)

end General

section General

variable {Γ : Subgroup (GL (Fin (n + 1)) ℝ)} {ε : ℝ} {x : Fin (n + 1) → ℝ}

/-- An element of `Γ` that moves `x` by at most `ε` lies in `Γ_ε(x)`. -/
theorem mem_nearIdentitySubgroup (hΓ : Γ ≤ lorentzGroup n) (hx : x ∈ upperSheet n)
    {g : GL (Fin (n + 1)) ℝ} (hg : g ∈ Γ)
    (h : hyperbolicDist x ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ x) ≤ ε) :
    g ∈ nearIdentitySubgroup Γ hΓ ε x hx :=
  Subgroup.subset_closure ⟨hg, h⟩

/-- The subgroups `Γ_ε(x)` grow with `ε`. -/
theorem nearIdentitySubgroup_mono (hΓ : Γ ≤ lorentzGroup n) (hx : x ∈ upperSheet n) {ε' : ℝ}
    (h : ε ≤ ε') : nearIdentitySubgroup Γ hΓ ε x hx ≤ nearIdentitySubgroup Γ hΓ ε' x hx :=
  Subgroup.closure_mono fun _ hg => ⟨hg.1, hg.2.trans h⟩

/-- The subgroups `Γ_ε(x)` grow with `Γ`. -/
theorem nearIdentitySubgroup_mono_left (hx : x ∈ upperSheet n)
    {Γ' : Subgroup (GL (Fin (n + 1)) ℝ)} (hΓ' : Γ' ≤ lorentzGroup n) (h : Γ ≤ Γ') :
    nearIdentitySubgroup Γ (h.trans hΓ') ε x hx ≤ nearIdentitySubgroup Γ' hΓ' ε x hx :=
  Subgroup.closure_mono fun _ hg => ⟨h hg.1, hg.2⟩

/-- If every element of `Γ` moves `x` by at most `ε`, then `Γ_ε(x)` is all of `Γ`. -/
theorem nearIdentitySubgroup_eq_of_forall (hΓ : Γ ≤ lorentzGroup n) (hx : x ∈ upperSheet n)
    (h : ∀ g ∈ Γ, hyperbolicDist x ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ x) ≤ ε) :
    nearIdentitySubgroup Γ hΓ ε x hx = Γ :=
  le_antisymm (nearIdentitySubgroup_le Γ hΓ ε x hx) fun g hg =>
    mem_nearIdentitySubgroup hΓ hx hg (h g hg)

/-- If every element of `Γ` other than the identity moves `x` by more than `ε`, then `Γ_ε(x)` is
trivial. -/
theorem nearIdentitySubgroup_eq_bot_of_forall (hΓ : Γ ≤ lorentzGroup n) (hx : x ∈ upperSheet n)
    (h : ∀ g ∈ Γ, g ≠ 1 →
      ε < hyperbolicDist x ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ x)) :
    nearIdentitySubgroup Γ hΓ ε x hx = ⊥ :=
  Subgroup.closure_eq_bot_iff.2 fun g hg => by
    by_contra hne
    exact absurd hg.2 (not_le.2 (h g hg.1 hne))

/-- A point of the upper sheet is at distance `0` from itself. -/
theorem hyperbolicDist_self (hx : x ∈ upperSheet n) : hyperbolicDist x x = 0 :=
  (hyperbolicDist_eq_zero_iff hx hx).2 rfl

/-- The hyperbolic distance between two points of the upper sheet is not negative. -/
theorem hyperbolicDist_nonneg {y : Fin (n + 1) → ℝ} (hx : x ∈ upperSheet n)
    (hy : y ∈ upperSheet n) : 0 ≤ hyperbolicDist x y :=
  Real.arcosh_nonneg (by linarith [minkowskiForm_le_neg_one hx hy])

/-- For `ε < 0` the subgroup `Γ_ε(x)` is trivial: no point is moved by a negative distance. -/
theorem nearIdentitySubgroup_of_neg (hΓ : Γ ≤ lorentzGroup n) (hx : x ∈ upperSheet n)
    (hε : ε < 0) : nearIdentitySubgroup Γ hΓ ε x hx = ⊥ :=
  nearIdentitySubgroup_eq_bot_of_forall hΓ hx fun _ hg _ =>
    hε.trans_le (hyperbolicDist_nonneg hx (((hΓ hg).2 x).2 hx))

/-- For `ε < 0` the subgroup `Γ'_ε(x)` is trivial as well. -/
theorem nearIdentitySubgroup'_of_neg (hΓ : Γ ≤ lorentzGroup n) (hx : x ∈ upperSheet n)
    (hε : ε < 0) : nearIdentitySubgroup' Γ hΓ ε x hx = ⊥ :=
  le_bot_iff.1 ((nearIdentitySubgroup'_le Γ hΓ ε x hx).trans
    (nearIdentitySubgroup_of_neg hΓ hx hε).le)

/-- A tangent vector of the upper sheet has a square that is not negative. -/
theorem minkowskiForm_self_nonneg_of_orthogonal {v : Fin (n + 1) → ℝ} (hx : x ∈ upperSheet n)
    (hv : minkowskiForm x v = 0) : 0 ≤ minkowskiForm v v := by
  by_cases hv0 : v = 0
  · subst hv0
    simp [minkowskiForm]
  · exact (minkowskiForm_pos_of_orthogonal hx hv hv0).le

/-- The transport from `y` to `x` carries every vector to a tangent vector at `x`, when `x` has
square `-1` and `⟨x, y⟩ ≠ 1`, in particular for two points of the upper sheet. -/
theorem minkowskiForm_parallelTransport {y : Fin (n + 1) → ℝ} (hx : minkowskiForm x x = -1)
    (hy : minkowskiForm x y ≠ 1) (w : Fin (n + 1) → ℝ) :
    minkowskiForm x (parallelTransport x y w) = 0 := by
  have h1 : 1 - minkowskiForm x y ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
  rw [parallelTransport, minkowskiForm_add_right, minkowskiForm_smul_right,
    minkowskiForm_add_right, hx]
  field_simp
  ring

/-- The transport from a point to itself is the identity on its tangent space. -/
theorem parallelTransport_self {v : Fin (n + 1) → ℝ} (hv : minkowskiForm x v = 0) :
    parallelTransport x x v = v := by
  simp [parallelTransport, hv]

/-- The transport between two points of the upper sheet is an isometry of the tangent spaces: it
keeps the form of two tangent vectors at `y`. -/
theorem minkowskiForm_parallelTransport_parallelTransport {y w w' : Fin (n + 1) → ℝ}
    (hx : x ∈ upperSheet n) (hy : y ∈ upperSheet n) (hw : minkowskiForm y w = 0)
    (hw' : minkowskiForm y w' = 0) :
    minkowskiForm (parallelTransport x y w) (parallelTransport x y w') = minkowskiForm w w' := by
  have hd : 1 - minkowskiForm x y ≠ 0 := by
    have h := minkowskiForm_le_neg_one hx hy
    intro h0
    linarith
  simp only [parallelTransport, minkowskiForm_add_left, minkowskiForm_add_right,
    minkowskiForm_smul_left, minkowskiForm_smul_right]
  rw [minkowskiForm_comm w x, minkowskiForm_comm w y, minkowskiForm_comm y x, hx.1, hy.1, hw,
    hw']
  field_simp
  ring

/-- For an isometry `g` and a point `x` of the upper sheet, the derivative of `g` at `x` carried
back to `x` is a tangent vector at `x`, and the condition on the derivative is the bound
`‖P (dg v) - v‖² ≤ ε² ‖v‖²` for the tangent vectors `v` at `x`: the derivative carried back is
within `|ε|` of the identity in the operator norm of the tangent space. -/
theorem isDerivNearOne_iff_of_mem_lorentzGroup {g : GL (Fin (n + 1)) ℝ} (hg : g ∈ lorentzGroup n)
    (hx : x ∈ upperSheet n) (ε : ℝ) :
    IsDerivNearOne (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) x ε ↔
      ∀ v, minkowskiForm x v = 0 →
        minkowskiForm
          (parallelTransport x ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ x)
            ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v) - v)
          (parallelTransport x ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ x)
            ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v) - v) ≤
          ε ^ 2 * minkowskiForm v v := by
  have hne : minkowskiForm x ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ x) ≠ 1 := by
    linarith [minkowskiForm_le_neg_one hx ((hg.2 x).2 hx)]
  refine forall_congr' fun v => forall_congr' fun hv => ?_
  have h0 : minkowskiForm x
      (parallelTransport x ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ x)
        ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v) - v) = 0 := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ v, minkowskiForm_add_right, minkowskiForm_smul_right,
      hv, minkowskiForm_parallelTransport hx.1 hne]
    ring
  rw [h0]
  simp

/-- The subgroups `Γ'_ε(x)` grow with `ε ≥ 0`. -/
theorem nearIdentitySubgroup'_mono (hΓ : Γ ≤ lorentzGroup n) (hx : x ∈ upperSheet n) {ε' : ℝ}
    (h0 : 0 ≤ ε) (h : ε ≤ ε') :
    nearIdentitySubgroup' Γ hΓ ε x hx ≤ nearIdentitySubgroup' Γ hΓ ε' x hx :=
  Subgroup.closure_mono fun _ hg => ⟨hg.1, hg.2.1.trans h, fun v hv =>
    (hg.2.2 v hv).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h 2)
      (minkowskiForm_self_nonneg_of_orthogonal hx hv))⟩

end General

/-! #### Translations of the hyperbolic line -/

/-- The Lorentz boost of the plane with parameter `t`, as an invertible matrix: the translation of
length `t` along hyperbolic `1`-space. -/
noncomputable def boost (t : ℝ) : GL (Fin 2) ℝ where
  val := !![Real.cosh t, Real.sinh t; Real.sinh t, Real.cosh t]
  inv := !![Real.cosh t, -Real.sinh t; -Real.sinh t, Real.cosh t]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [Real.cosh_sq t]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [Real.cosh_sq t]

/-- The group generated by the translation of length `ℓ` of the hyperbolic line: a discrete group
of isometries of hyperbolic `1`-space. -/
noncomputable def boostGroup (ℓ : ℝ) : Subgroup (GL (Fin 2) ℝ) :=
  Subgroup.zpowers (boost ℓ)

theorem boost_val (t : ℝ) : (boost t : Matrix (Fin 2) (Fin 2) ℝ) =
    !![Real.cosh t, Real.sinh t; Real.sinh t, Real.cosh t] :=
  rfl

/-- The translations of the hyperbolic line are isometries. -/
theorem boost_mem_lorentzGroup (t : ℝ) : boost t ∈ lorentzGroup 1 := by
  refine mem_lorentzGroup_of_pos (fun v w => ?_) ?_
  · rw [LorentzPlane.boost_mulVec boost_val, LorentzPlane.boost_mulVec boost_val,
      minkowskiForm_two, minkowskiForm_fin_two]
    linear_combination (v 1 * w 1 - v 0 * w 0) * Real.cosh_sq t
  · rw [LorentzPlane.boost_mulVec boost_val]
    simpa using Real.cosh_pos t

/-- The group of a translation of the hyperbolic line is a group of isometries. -/
theorem boostGroup_le (ℓ : ℝ) : boostGroup ℓ ≤ lorentzGroup 1 :=
  (Subgroup.zpowers_le).2 (boost_mem_lorentzGroup ℓ)

/-- The group of the translation of length `ℓ ≠ 0` is not trivial. -/
theorem boostGroup_ne_bot {ℓ : ℝ} (hℓ : ℓ ≠ 0) : boostGroup ℓ ≠ ⊥ := fun h =>
  LorentzPlane.boost_ne_one boost_val hℓ
    (Subgroup.mem_bot.1 (h ▸ Subgroup.mem_zpowers (boost ℓ)))

/-- The boost with parameter `t` moves every point of the hyperbolic line by the distance
`|t|`. -/
theorem hyperbolicDist_boost (t : ℝ) {x : Fin 2 → ℝ} (hx : x ∈ upperSheet 1) :
    hyperbolicDist x ((boost t : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) = |t| := by
  obtain ⟨s, rfl⟩ := (mem_upperSheet_one_iff x).1 hx
  rw [LorentzPlane.boost_mulVec_cosh_sinh boost_val, hyperbolicDist_cosh_sinh,
    sub_add_cancel_right, abs_neg]

/-- The near-identity subgroup of the group of the translation of length `ℓ > 0` of the hyperbolic
line, at any point: the whole group when `ℓ ≤ ε`, and the trivial group otherwise. -/
theorem nearIdentitySubgroup_boostGroup {ℓ : ℝ} (hℓ : 0 < ℓ) (ε : ℝ) {x : Fin 2 → ℝ}
    (hx : x ∈ upperSheet 1) :
    nearIdentitySubgroup (boostGroup ℓ) (boostGroup_le ℓ) ε x hx =
      if ℓ ≤ ε then boostGroup ℓ else ⊥ := by
  split_ifs with h
  · refine le_antisymm (nearIdentitySubgroup_le _ _ ε x hx) ?_
    refine (Subgroup.zpowers_le).2 ?_
    refine mem_nearIdentitySubgroup _ hx (Subgroup.mem_zpowers _) ?_
    rw [hyperbolicDist_boost ℓ hx, abs_of_pos hℓ]
    exact h
  · refine nearIdentitySubgroup_eq_bot_of_forall _ hx fun g hg hne => ?_
    obtain ⟨k, rfl⟩ := (LorentzPlane.mem_zpowers_boost_iff boost_val ℓ g).1 hg
    have hk : k ≠ 0 := by
      rintro rfl
      exact hne (by
        rw [Int.cast_zero, zero_mul]
        exact LorentzPlane.eq_one_of_add (LorentzPlane.boost_add boost_val))
    rw [hyperbolicDist_boost _ hx]
    exact (not_le.1 h).trans_le (LorentzPlane.le_abs_intCast_mul hℓ hk)

/-- The derivative of a boost, carried back along the hyperbolic line, is the identity of the
tangent line. -/
theorem parallelTransport_boost (t s : ℝ) {v : Fin 2 → ℝ}
    (hv : minkowskiForm ![Real.cosh s, Real.sinh s] v = 0) :
    parallelTransport ![Real.cosh s, Real.sinh s]
      ((boost t : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![Real.cosh s, Real.sinh s])
      ((boost t : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) = v := by
  have hpos : 0 < 1 + Real.cosh t := by linarith [Real.cosh_pos t]
  have hv' : Real.cosh s * v 0 = Real.sinh s * v 1 := by
    simp only [minkowskiForm, Fin.sum_univ_one] at hv
    simp at hv
    linarith
  have h1 : minkowskiForm ![Real.cosh s, Real.sinh s]
      ![Real.cosh t * Real.cosh s + Real.sinh t * Real.sinh s,
        Real.sinh t * Real.cosh s + Real.cosh t * Real.sinh s] = -Real.cosh t := by
    rw [minkowskiForm_two]
    linear_combination (-Real.cosh t) * Real.cosh_sq s
  have h2 : minkowskiForm ![Real.cosh s, Real.sinh s]
      ![Real.cosh t * v 0 + Real.sinh t * v 1, Real.sinh t * v 0 + Real.cosh t * v 1] =
        Real.sinh t * (Real.sinh s * v 0 - Real.cosh s * v 1) := by
    rw [minkowskiForm_two]
    linear_combination (-Real.cosh t) * hv'
  rw [LorentzPlane.boost_mulVec boost_val, LorentzPlane.boost_mulVec boost_val, parallelTransport]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h1, h2, sub_neg_eq_add]
  obtain ⟨e0, e1⟩ := LorentzPlane.boost_transport (Real.cosh_sq s) (Real.cosh_sq t) hpos hv'
    (div_mul_cancel₀ (Real.sinh t * (Real.sinh s * v 0 - Real.cosh s * v 1)) hpos.ne')
  funext i
  fin_cases i
  · simpa using e0
  · simpa using e1

/-- The derivative of a translation of the hyperbolic line is within any `ε` of the identity, even
within `0`: it is the parallel transport along the line. -/
theorem isDerivNearOne_boost (t ε : ℝ) {x : Fin 2 → ℝ} (hx : x ∈ upperSheet 1) :
    IsDerivNearOne (boost t : Matrix (Fin 2) (Fin 2) ℝ) x ε := by
  intro v hv
  obtain ⟨s, rfl⟩ := (mem_upperSheet_one_iff x).1 hx
  rw [parallelTransport_boost t s hv, sub_self]
  have h0 : ∀ w : Fin 2 → ℝ, minkowskiForm w 0 = 0 := fun w => by simp [minkowskiForm]
  rw [h0, h0]
  simpa using mul_nonneg (sq_nonneg ε) (minkowskiForm_self_nonneg_of_orthogonal hx hv)

/-- The subgroup `Γ'_ε(x)` of the group of the translation of length `ℓ > 0` of the hyperbolic
line is `Γ_ε(x)`: the whole group when `ℓ ≤ ε`, and the trivial group otherwise. -/
theorem nearIdentitySubgroup'_boostGroup {ℓ : ℝ} (hℓ : 0 < ℓ) (ε : ℝ) {x : Fin 2 → ℝ}
    (hx : x ∈ upperSheet 1) :
    nearIdentitySubgroup' (boostGroup ℓ) (boostGroup_le ℓ) ε x hx =
      if ℓ ≤ ε then boostGroup ℓ else ⊥ := by
  refine le_antisymm ?_ ?_
  · rw [← nearIdentitySubgroup_boostGroup hℓ ε hx]
    exact nearIdentitySubgroup'_le _ _ ε x hx
  · split_ifs with h
    · refine (Subgroup.zpowers_le).2 ?_
      refine Subgroup.subset_closure ⟨Subgroup.mem_zpowers _, ?_, isDerivNearOne_boost ℓ ε hx⟩
      rw [hyperbolicDist_boost ℓ hx, abs_of_pos hℓ]
      exact h
    · exact bot_le

/-! #### The reflection of the hyperbolic line in its base point -/

/-- The reflection of the hyperbolic line in its base point `(1, 0)`, as an invertible matrix: it
exchanges the points with parameters `s` and `-s`. -/
def baseReflection : GL (Fin 2) ℝ where
  val := !![1, 0; 0, -1]
  inv := !![1, 0; 0, -1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The group of order two generated by the reflection in the base point: a finite group of
isometries of hyperbolic `1`-space, the stabiliser of the base point. -/
def reflectionGroup : Subgroup (GL (Fin 2) ℝ) :=
  Subgroup.zpowers baseReflection

theorem baseReflection_mulVec (x : Fin 2 → ℝ) :
    (baseReflection : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x = ![x 0, -x 1] := by
  funext i
  fin_cases i <;> simp [baseReflection, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem baseReflection_mul_self : baseReflection * baseReflection = 1 :=
  Units.ext baseReflection.val_inv

theorem baseReflection_ne_one : baseReflection ≠ 1 := by
  intro h
  have h' := congrArg (fun g : GL (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1) h
  norm_num [baseReflection] at h'

/-- The reflection in the base point is an isometry of the hyperbolic line. -/
theorem baseReflection_mem_lorentzGroup : baseReflection ∈ lorentzGroup 1 := by
  refine mem_lorentzGroup_of_pos (fun v w => ?_) ?_
  · rw [baseReflection_mulVec, baseReflection_mulVec, minkowskiForm_two, minkowskiForm_fin_two]
    ring
  · rw [baseReflection_mulVec]
    simp

/-- The reflection has determinant `-1`: the group of isometries holds the isometries that
reverse the orientation. -/
theorem det_baseReflection : (baseReflection : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
  simp [baseReflection, Matrix.det_fin_two]

/-- The group generated by the reflection is a group of isometries. -/
theorem reflectionGroup_le : reflectionGroup ≤ lorentzGroup 1 :=
  (Subgroup.zpowers_le).2 baseReflection_mem_lorentzGroup

/-- The reflection moves the point with parameter `s` of the hyperbolic line by the distance
`2 |s|`. -/
theorem hyperbolicDist_baseReflection (s : ℝ) :
    hyperbolicDist ![Real.cosh s, Real.sinh s]
      ((baseReflection : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![Real.cosh s, Real.sinh s]) = 2 * |s| := by
  have h : (baseReflection : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![Real.cosh s, Real.sinh s] =
      ![Real.cosh (-s), Real.sinh (-s)] := by
    rw [baseReflection_mulVec, Real.cosh_neg, Real.sinh_neg]
    simp
  rw [h, hyperbolicDist_cosh_sinh, sub_neg_eq_add, ← two_mul, abs_mul, abs_two]

/-- The near-identity subgroup depends on the point: for the group generated by the reflection in
the base point, at the point with parameter `s` it is the whole group when `2 |s| ≤ ε` and the
trivial group otherwise.  At the base point itself it is the whole group for every `ε ≥ 0`. -/
theorem nearIdentitySubgroup_reflectionGroup (s ε : ℝ)
    (hx : ![Real.cosh s, Real.sinh s] ∈ upperSheet 1) :
    nearIdentitySubgroup reflectionGroup reflectionGroup_le ε ![Real.cosh s, Real.sinh s] hx =
      if 2 * |s| ≤ ε then reflectionGroup else ⊥ := by
  split_ifs with h
  · refine le_antisymm (nearIdentitySubgroup_le _ _ ε _ hx) ?_
    refine (Subgroup.zpowers_le).2 ?_
    refine mem_nearIdentitySubgroup _ hx (Subgroup.mem_zpowers _) ?_
    rw [hyperbolicDist_baseReflection]
    exact h
  · refine nearIdentitySubgroup_eq_bot_of_forall _ hx fun g hg hne => ?_
    rcases (LorentzPlane.mem_zpowers_iff_of_mul_self baseReflection_mul_self g).1 hg with
      rfl | rfl
    · exact absurd rfl hne
    · rw [hyperbolicDist_baseReflection]
      exact not_le.1 h

/-- The derivative of the reflection at the base point is `-1` on the tangent line, at distance `2`
from the identity: it is within `ε` of the identity exactly when `2 ≤ |ε|`. -/
theorem isDerivNearOne_baseReflection_iff (ε : ℝ) :
    IsDerivNearOne (baseReflection : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] ε ↔ 2 ≤ |ε| := by
  have hAx : (baseReflection : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] = ![1, 0] := by
    rw [baseReflection_mulVec]
    simp
  have hu : ∀ v : Fin 2 → ℝ, v 0 = 0 →
      parallelTransport ![1, 0] ![1, 0] ((baseReflection : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) - v =
        ![0, -2 * v 1] := by
    intro v hv0
    rw [baseReflection_mulVec, parallelTransport, minkowskiForm_fin_two]
    funext i
    fin_cases i
    · simp [hv0]
    · simp [hv0]
      ring
  have h0 : ∀ v : Fin 2 → ℝ, minkowskiForm ![1, 0] v = 0 → v 0 = 0 := by
    intro v hv
    rw [minkowskiForm_fin_two] at hv
    simpa using hv
  constructor
  · intro h
    have h1 := h ![0, 1] (by rw [minkowskiForm_two]; norm_num)
    rw [hAx, hu _ (by simp), minkowskiForm_two, minkowskiForm_two, minkowskiForm_two] at h1
    have h2 : (2 : ℝ) ^ 2 ≤ ε ^ 2 := by
      norm_num at h1 ⊢
      linarith
    simpa using sq_le_sq.1 h2
  · intro h v hv
    have hv0 := h0 v hv
    have h2 : (2 : ℝ) ^ 2 ≤ ε ^ 2 := sq_le_sq.2 (by simpa using h)
    rw [hAx, hu v hv0, minkowskiForm_two, minkowskiForm_two, minkowskiForm_fin_two, hv0]
    nlinarith [sq_nonneg (v 1)]

/-- The two subgroups differ: for the group generated by the reflection in the base point, at the
base point, `Γ_ε` is the whole group for every `ε ≥ 0`, while `Γ'_ε` is the whole group only for
`ε ≥ 2` and is trivial for `ε < 2`, the derivative of the reflection being `-1`. -/
theorem nearIdentitySubgroup'_reflectionGroup (ε : ℝ) (hx : ![1, 0] ∈ upperSheet 1) :
    nearIdentitySubgroup' reflectionGroup reflectionGroup_le ε ![1, 0] hx =
      if 2 ≤ ε then reflectionGroup else ⊥ := by
  have hAx : (baseReflection : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] = ![1, 0] := by
    rw [baseReflection_mulVec]
    simp
  split_ifs with h
  · refine le_antisymm
      ((nearIdentitySubgroup'_le _ _ ε _ hx).trans (nearIdentitySubgroup_le _ _ ε _ hx)) ?_
    refine (Subgroup.zpowers_le).2 ?_
    refine Subgroup.subset_closure ⟨Subgroup.mem_zpowers _, ?_,
      (isDerivNearOne_baseReflection_iff ε).2 (h.trans (le_abs_self ε))⟩
    rw [hAx, hyperbolicDist_self hx]
    linarith
  · refine Subgroup.closure_eq_bot_iff.2 fun g hg => ?_
    rcases (LorentzPlane.mem_zpowers_iff_of_mul_self baseReflection_mul_self g).1 hg.1 with
      rfl | rfl
    · rfl
    · have h1 := hg.2.1
      rw [hAx, hyperbolicDist_self hx] at h1
      have h2 := (isDerivNearOne_baseReflection_iff ε).1 hg.2.2
      rw [abs_of_nonneg h1] at h2
      exact absurd h2 h

/-! #### A quarter turn of the hyperbolic plane -/

/-- The base point `(1, 0, 0)` of the hyperbolic plane. -/
theorem base_mem_upperSheet_two : (![1, 0, 0] : Fin 3 → ℝ) ∈ upperSheet 2 :=
  ⟨by rw [minkowskiForm_three]; norm_num, by simp⟩

/-- The quarter turn of the hyperbolic plane about its base point `(1, 0, 0)`, as an invertible
matrix. -/
def quarterTurn : GL (Fin 3) ℝ where
  val := !![1, 0, 0; 0, 0, -1; 0, 1, 0]
  inv := !![1, 0, 0; 0, 0, 1; 0, -1, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- The group of order four generated by the quarter turn about the base point: a finite group of
isometries of the hyperbolic plane that fixes the base point. -/
def turnGroup : Subgroup (GL (Fin 3) ℝ) :=
  Subgroup.zpowers quarterTurn

theorem quarterTurn_val :
    (quarterTurn : Matrix (Fin 3) (Fin 3) ℝ) = !![1, 0, 0; 0, 0, -1; 0, 1, 0] :=
  rfl

/-- The quarter turn is an isometry of the hyperbolic plane. -/
theorem quarterTurn_mem_lorentzGroup : quarterTurn ∈ lorentzGroup 2 := by
  refine mem_lorentzGroup_of_pos (fun v w => ?_) ?_
  · rw [LorentzPlane.turn_mulVec quarterTurn_val, LorentzPlane.turn_mulVec quarterTurn_val,
      minkowskiForm_three, minkowskiForm_fin_three]
    ring
  · rw [LorentzPlane.turn_mulVec quarterTurn_val]
    simp

/-- The group of the quarter turn is a group of isometries. -/
theorem turnGroup_le : turnGroup ≤ lorentzGroup 2 :=
  (Subgroup.zpowers_le).2 quarterTurn_mem_lorentzGroup

/-- The derivative condition at the base point of the hyperbolic plane, for a matrix that fixes
the first coordinate and acts on the other two by the matrix `(a, b; c, d)`: the matrix
`(a, b; c, d)` is within `ε` of the identity in the operator norm of the Euclidean plane. -/
theorem isDerivNearOne_base_iff {A : Matrix (Fin 3) (Fin 3) ℝ} {a b c d : ℝ}
    (hA : ∀ v : Fin 3 → ℝ, A *ᵥ v = ![v 0, a * v 1 + b * v 2, c * v 1 + d * v 2]) (ε : ℝ) :
    IsDerivNearOne A ![1, 0, 0] ε ↔
      ∀ y z : ℝ, (a * y + b * z - y) ^ 2 + (c * y + d * z - z) ^ 2 ≤ ε ^ 2 * (y ^ 2 + z ^ 2) := by
  have hAx : A *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
    rw [hA]
    simp
  have hu : ∀ v : Fin 3 → ℝ, v 0 = 0 →
      parallelTransport ![1, 0, 0] ![1, 0, 0] (A *ᵥ v) - v =
        ![0, a * v 1 + b * v 2 - v 1, c * v 1 + d * v 2 - v 2] := by
    intro v hv0
    rw [hA, parallelTransport, minkowskiForm_fin_three]
    funext i
    fin_cases i <;> simp [hv0]
  constructor
  · intro h y z
    have h1 := h ![0, y, z] (by rw [minkowskiForm_three]; ring)
    rw [hAx, hu _ (by simp), minkowskiForm_three, minkowskiForm_three, minkowskiForm_three] at h1
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val_zero] at h1
    nlinarith [h1]
  · intro h v hv
    have hv0 : v 0 = 0 := by
      rw [minkowskiForm_fin_three] at hv
      simpa using hv
    rw [hAx, hu v hv0, minkowskiForm_three, minkowskiForm_three, minkowskiForm_fin_three, hv0]
    nlinarith [h (v 1) (v 2)]

/-- The derivative of the quarter turn at the base point is at distance `√2` from the identity. -/
theorem isDerivNearOne_quarterTurn_iff (ε : ℝ) :
    IsDerivNearOne (quarterTurn : Matrix (Fin 3) (Fin 3) ℝ) ![1, 0, 0] ε ↔ 2 ≤ ε ^ 2 := by
  rw [isDerivNearOne_base_iff (a := 0) (b := -1) (c := 1) (d := 0) (fun v => by
    rw [LorentzPlane.turn_mulVec quarterTurn_val]; simp)]
  constructor
  · intro h
    nlinarith [h 1 0]
  · intro h y z
    nlinarith [sq_nonneg y, sq_nonneg z]

/-- The derivative of the half turn at the base point is `-1`, at distance `2` from the
identity. -/
theorem isDerivNearOne_quarterTurn_sq_iff (ε : ℝ) :
    IsDerivNearOne ((quarterTurn ^ 2 : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) ![1, 0, 0] ε ↔
      4 ≤ ε ^ 2 := by
  rw [isDerivNearOne_base_iff (a := -1) (b := 0) (c := 0) (d := -1) (fun v => by
    rw [LorentzPlane.turn_sq_mulVec quarterTurn_val]; simp)]
  constructor
  · intro h
    nlinarith [h 1 0]
  · intro h y z
    nlinarith [sq_nonneg y, sq_nonneg z]

/-- The derivative of the three-quarter turn at the base point is at distance `√2` from the
identity. -/
theorem isDerivNearOne_quarterTurn_cube_iff (ε : ℝ) :
    IsDerivNearOne ((quarterTurn ^ 3 : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) ![1, 0, 0] ε ↔
      2 ≤ ε ^ 2 := by
  rw [isDerivNearOne_base_iff (a := 0) (b := 1) (c := -1) (d := 0) (fun v => by
    rw [LorentzPlane.turn_cube_mulVec quarterTurn_val]; simp)]
  constructor
  · intro h
    nlinarith [h 1 0]
  · intro h y z
    nlinarith [sq_nonneg y, sq_nonneg z]

/-- Every element of the group of the quarter turn fixes the base point. -/
theorem turnGroup_mulVec_base {g : GL (Fin 3) ℝ} (hg : g ∈ turnGroup) :
    (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
  rcases (LorentzPlane.mem_zpowers_iff_of_pow_four
    (LorentzPlane.turn_pow_four quarterTurn_val) g).1 hg with rfl | rfl | rfl | rfl
  · simp
  · rw [LorentzPlane.turn_mulVec quarterTurn_val]
    simp
  · rw [LorentzPlane.turn_sq_mulVec quarterTurn_val]
    simp
  · rw [LorentzPlane.turn_cube_mulVec quarterTurn_val]
    simp

/-- At the base point, the near-identity subgroup of the group of the quarter turn is the whole
group for every `ε ≥ 0`: the group is the stabiliser of the point. -/
theorem nearIdentitySubgroup_turnGroup {ε : ℝ} (hε : 0 ≤ ε) (hx : ![1, 0, 0] ∈ upperSheet 2) :
    nearIdentitySubgroup turnGroup turnGroup_le ε ![1, 0, 0] hx = turnGroup :=
  nearIdentitySubgroup_eq_of_forall _ hx fun g hg => by
    rw [turnGroup_mulVec_base hg, hyperbolicDist_self hx]
    exact hε

/-- At the base point, the subgroup `Γ'_ε` of the group of the quarter turn is the whole group for
`ε ≥ √2` and trivial for `ε < √2`: the quarter turn has derivative at distance `√2` from the
identity, and it generates the group. -/
theorem nearIdentitySubgroup'_turnGroup (ε : ℝ) (hx : ![1, 0, 0] ∈ upperSheet 2) :
    nearIdentitySubgroup' turnGroup turnGroup_le ε ![1, 0, 0] hx =
      if √2 ≤ ε then turnGroup else ⊥ := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  split_ifs with h
  · refine le_antisymm
      ((nearIdentitySubgroup'_le _ _ ε _ hx).trans (nearIdentitySubgroup_le _ _ ε _ hx)) ?_
    refine (Subgroup.zpowers_le).2 ?_
    refine Subgroup.subset_closure ⟨Subgroup.mem_zpowers _, ?_,
      (isDerivNearOne_quarterTurn_iff ε).2 ?_⟩
    · rw [turnGroup_mulVec_base (Subgroup.mem_zpowers _), hyperbolicDist_self hx]
      exact (Real.sqrt_nonneg 2).trans h
    · rw [← h2]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg 2) h 2
  · refine Subgroup.closure_eq_bot_iff.2 fun g hg => ?_
    have h0 : 0 ≤ ε := by
      have h1 := hg.2.1
      rwa [turnGroup_mulVec_base hg.1, hyperbolicDist_self hx] at h1
    have key : ∀ c : ℝ, 2 ≤ c → ¬c ≤ ε ^ 2 := by
      intro c hc hle
      exact h (by
        rw [← Real.sqrt_sq h0]
        exact Real.sqrt_le_sqrt (hc.trans hle))
    rcases (LorentzPlane.mem_zpowers_iff_of_pow_four
      (LorentzPlane.turn_pow_four quarterTurn_val) g).1 hg.1 with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd ((isDerivNearOne_quarterTurn_iff ε).1 hg.2.2) (key 2 le_rfl)
    · exact absurd ((isDerivNearOne_quarterTurn_sq_iff ε).1 hg.2.2) (key 4 (by norm_num))
    · exact absurd ((isDerivNearOne_quarterTurn_cube_iff ε).1 hg.2.2) (key 2 le_rfl)

/-- The generators of `Γ'_ε(x)` are not closed under products: the half turn, the square of the
quarter turn, lies in `Γ'_√2` at the base point, but its own derivative is not within `√2` of the
identity. -/
theorem quarterTurn_sq_mem_nearIdentitySubgroup' (hx : ![1, 0, 0] ∈ upperSheet 2) :
    quarterTurn ^ 2 ∈ nearIdentitySubgroup' turnGroup turnGroup_le (√2) ![1, 0, 0] hx ∧
      ¬IsDerivNearOne ((quarterTurn ^ 2 : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
        ![1, 0, 0] (√2) := by
  constructor
  · rw [nearIdentitySubgroup'_turnGroup, if_pos le_rfl]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 2
  · rw [isDerivNearOne_quarterTurn_sq_iff, Real.sq_sqrt (by norm_num)]
    norm_num

/-! #### A parabolic group of the hyperbolic plane -/

/-- The parabolic isometry of the hyperbolic plane with parameter `s` that fixes the light-like
vector `(1, 1, 0)`, as an invertible matrix: in the upper half-plane it is the horizontal
translation by `s`, a Euclidean isometry of the boundary line. -/
noncomputable def parabolic (s : ℝ) : GL (Fin 3) ℝ where
  val := !![1 + s ^ 2 / 2, -(s ^ 2 / 2), s; s ^ 2 / 2, 1 - s ^ 2 / 2, s; s, -s, 1]
  inv := !![1 + s ^ 2 / 2, -(s ^ 2 / 2), -s; s ^ 2 / 2, 1 - s ^ 2 / 2, -s; -s, s, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The group generated by the parabolic isometry with parameter `1`: a discrete group of
Euclidean isometries of the boundary line acting on the hyperbolic plane. -/
noncomputable def parabolicGroup : Subgroup (GL (Fin 3) ℝ) :=
  Subgroup.zpowers (parabolic 1)

theorem parabolic_val (s : ℝ) : (parabolic s : Matrix (Fin 3) (Fin 3) ℝ) =
    !![1 + s ^ 2 / 2, -(s ^ 2 / 2), s; s ^ 2 / 2, 1 - s ^ 2 / 2, s; s, -s, 1] :=
  rfl

/-- The parabolic matrices are isometries of the hyperbolic plane. -/
theorem parabolic_mem_lorentzGroup (s : ℝ) : parabolic s ∈ lorentzGroup 2 := by
  refine mem_lorentzGroup_of_pos (fun v w => ?_) ?_
  · rw [LorentzPlane.parabolic_mulVec parabolic_val, LorentzPlane.parabolic_mulVec parabolic_val,
      minkowskiForm_three, minkowskiForm_fin_three]
    ring
  · rw [LorentzPlane.parabolic_mulVec parabolic_val]
    simp
    positivity

/-- The parabolic group is a group of isometries. -/
theorem parabolicGroup_le : parabolicGroup ≤ lorentzGroup 2 :=
  (Subgroup.zpowers_le).2 (parabolic_mem_lorentzGroup 1)

/-- The points `(cosh τ, sinh τ, 0)` of the hyperbolic plane: in the upper half-plane, the point
at height `e^τ` over the origin. -/
theorem cosh_sinh_zero_mem_upperSheet (τ : ℝ) :
    (![Real.cosh τ, Real.sinh τ, 0] : Fin 3 → ℝ) ∈ upperSheet 2 := by
  refine ⟨?_, by simpa using Real.cosh_pos τ⟩
  rw [minkowskiForm_three]
  nlinarith [Real.cosh_sq τ]

/-- The parabolic isometry with parameter `s` moves the point at height `e^τ` by the distance
`arcosh (1 + s² e^(-2τ) / 2)`, which tends to `0` as the point rises. -/
theorem hyperbolicDist_parabolic (s τ : ℝ) :
    hyperbolicDist ![Real.cosh τ, Real.sinh τ, 0]
      ((parabolic s : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![Real.cosh τ, Real.sinh τ, 0]) =
        Real.arcosh (1 + s ^ 2 * Real.exp (-2 * τ) / 2) := by
  have he : Real.exp (-2 * τ) = (Real.cosh τ - Real.sinh τ) ^ 2 := by
    rw [Real.cosh_sub_sinh, sq, ← Real.exp_add]
    ring_nf
  rw [LorentzPlane.parabolic_mulVec parabolic_val, hyperbolicDist, minkowskiForm_three, he]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  linear_combination (Real.cosh_sq τ)

/-- The near-identity subgroup of the parabolic group at the point at height `e^τ`: the whole
group when the generator moves the point by at most `ε`, and the trivial group otherwise. -/
theorem nearIdentitySubgroup_parabolicGroup (τ ε : ℝ)
    (hx : ![Real.cosh τ, Real.sinh τ, 0] ∈ upperSheet 2) :
    nearIdentitySubgroup parabolicGroup parabolicGroup_le ε ![Real.cosh τ, Real.sinh τ, 0] hx =
      if Real.arcosh (1 + Real.exp (-2 * τ) / 2) ≤ ε then parabolicGroup else ⊥ := by
  have hadd := LorentzPlane.parabolic_add parabolic_val
  split_ifs with h
  · refine le_antisymm (nearIdentitySubgroup_le _ _ ε _ hx) ?_
    refine (Subgroup.zpowers_le).2 ?_
    refine mem_nearIdentitySubgroup _ hx (Subgroup.mem_zpowers _) ?_
    rw [hyperbolicDist_parabolic, one_pow, one_mul]
    exact h
  · refine nearIdentitySubgroup_eq_bot_of_forall _ hx fun g hg hne => ?_
    obtain ⟨k, rfl⟩ := (LorentzPlane.mem_zpowers_iff_of_add hadd 1 g).1 hg
    have hk : k ≠ 0 := by
      rintro rfl
      exact hne (by
        rw [Int.cast_zero, zero_mul]
        exact LorentzPlane.eq_one_of_add hadd)
    have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hk
      nlinarith [sq_abs (k : ℝ)]
    have hexp := Real.exp_pos (-2 * τ)
    rw [hyperbolicDist_parabolic, mul_one]
    refine (not_le.1 h).trans_le ((Real.arcosh_le_arcosh (by positivity) (by positivity)).2 ?_)
    nlinarith

/-- For the parabolic group, `Γ_ε(x) = Γ` for every `x` high enough. -/
theorem exists_nearIdentitySubgroup_parabolicGroup_eq {ε : ℝ} (hε : 0 < ε) :
    ∃ τ₀ : ℝ, ∀ τ, τ₀ ≤ τ → ∀ hx : ![Real.cosh τ, Real.sinh τ, 0] ∈ upperSheet 2,
      nearIdentitySubgroup parabolicGroup parabolicGroup_le ε ![Real.cosh τ, Real.sinh τ, 0] hx =
        parabolicGroup := by
  have hδ : 0 < 2 * (Real.cosh ε - 1) := by linarith [Real.one_lt_cosh.2 hε.ne']
  refine ⟨-Real.log (2 * (Real.cosh ε - 1)) / 2, fun τ hτ hx => ?_⟩
  rw [nearIdentitySubgroup_parabolicGroup, if_pos]
  have h1 : Real.exp (-2 * τ) ≤ 2 * (Real.cosh ε - 1) := by
    rw [← Real.exp_log hδ]
    exact Real.exp_le_exp.2 (by linarith)
  have hexp := Real.exp_pos (-2 * τ)
  rw [← Real.arcosh_cosh hε.le]
  exact (Real.arcosh_le_arcosh (by positivity) (Real.cosh_pos ε)).2 (by linarith)

/-- For the parabolic group, `Γ_ε(x)` is trivial for every `x` low enough. -/
theorem exists_nearIdentitySubgroup_parabolicGroup_eq_bot (ε : ℝ) :
    ∃ τ₁ : ℝ, ∀ τ, τ ≤ τ₁ → ∀ hx : ![Real.cosh τ, Real.sinh τ, 0] ∈ upperSheet 2,
      nearIdentitySubgroup parabolicGroup parabolicGroup_le ε ![Real.cosh τ, Real.sinh τ, 0] hx =
        ⊥ := by
  have hδ : 0 < 2 * Real.cosh |ε| := by linarith [Real.cosh_pos |ε|]
  refine ⟨-Real.log (2 * Real.cosh |ε|) / 2, fun τ hτ hx => ?_⟩
  rw [nearIdentitySubgroup_parabolicGroup, if_neg]
  have h1 : 2 * Real.cosh |ε| ≤ Real.exp (-2 * τ) := by
    rw [← Real.exp_log hδ]
    exact Real.exp_le_exp.2 (by linarith)
  rw [not_le]
  refine (le_abs_self ε).trans_lt ?_
  rw [← Real.arcosh_cosh (abs_nonneg ε)]
  exact (Real.arcosh_lt_arcosh (Real.cosh_pos _) (by positivity)).2 (by linarith)

end Hyperboloid.ThickThinSanity
