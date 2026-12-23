import Canon.Geometry.Hyperbolic.PolarHyperplane
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# Tests for the hyperplane orthogonal to a vector of real length

* The Lorentz form: symmetry, linearity, its values on the coordinate vectors and in dimension
  three.
* The sheet `Hⁿ`: the base point, the points `(sinh t, cosh t)` of `H¹`, and points that are not
  on it (the origin, the lower sheet).
* The hyperplane and its positive side: computed members in `H²`; the hyperplane of the first
  coordinate vector; the three sets `Y^⊥`, the positive side and the positive side for `-Y` are
  disjoint and cover `Hⁿ`; they depend on `Y` only up to a positive factor.
* The hyperplane of a vector of real length is not empty; if the hyperplane of `Y` is not empty
  then `Y · Y ≥ 0`, so a vector of imaginary length has an empty hyperplane.
* Orientation: from a point of the hyperplane of a unit vector `Y`, the geodesic with velocity
  `Y` runs into the positive side.
-/

namespace Hyperboloid

variable {n : ℕ}

/-! ### The Lorentz form -/

/-- The Lorentz form is symmetric. -/
theorem lorentzInner_comm (X Y : Fin (n + 1) → ℝ) : lorentzInner X Y = lorentzInner Y X := by
  unfold lorentzInner
  rw [mul_comm (X (Fin.last n))]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The Lorentz form is additive in the second argument. -/
theorem lorentzInner_add_right (X Y Z : Fin (n + 1) → ℝ) :
    lorentzInner X (Y + Z) = lorentzInner X Y + lorentzInner X Z := by
  unfold lorentzInner
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- The Lorentz form is homogeneous in the second argument. -/
theorem lorentzInner_smul_right (c : ℝ) (X Y : Fin (n + 1) → ℝ) :
    lorentzInner X (c • Y) = c * lorentzInner X Y := by
  unfold lorentzInner
  simp only [Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

/-- The Lorentz form is additive in the first argument. -/
theorem lorentzInner_add_left (X Y Z : Fin (n + 1) → ℝ) :
    lorentzInner (X + Y) Z = lorentzInner X Z + lorentzInner Y Z := by
  rw [lorentzInner_comm, lorentzInner_add_right, lorentzInner_comm Z X, lorentzInner_comm Z Y]

/-- The Lorentz form is homogeneous in the first argument. -/
theorem lorentzInner_smul_left (c : ℝ) (X Y : Fin (n + 1) → ℝ) :
    lorentzInner (c • X) Y = c * lorentzInner X Y := by
  rw [lorentzInner_comm, lorentzInner_smul_right, lorentzInner_comm]

/-- The last coordinate vector has square `-1`. -/
theorem lorentzInner_single_last :
    lorentzInner (Pi.single (Fin.last n) (1 : ℝ)) (Pi.single (Fin.last n) 1) = -1 := by
  unfold lorentzInner
  simp

/-- Each of the other coordinate vectors has square `1`. -/
theorem lorentzInner_single_castSucc (i : Fin n) :
    lorentzInner (Pi.single i.castSucc (1 : ℝ)) (Pi.single i.castSucc 1) = 1 := by
  unfold lorentzInner
  have h : (Pi.single i.castSucc (1 : ℝ) : Fin (n + 1) → ℝ) (Fin.last n) = 0 :=
    Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne' _
  rw [h, mul_zero, sub_zero, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have h2 : (Pi.single i.castSucc (1 : ℝ) : Fin (n + 1) → ℝ) j.castSucc = 0 :=
      Pi.single_eq_of_ne (fun h3 => hj (Fin.castSucc_injective n h3)) _
    rw [h2, mul_zero]
  · intro h2
    exact absurd (Finset.mem_univ i) h2

/-- The Lorentz form of `ℝ³`: `X · Y = X₁ Y₁ + X₂ Y₂ - X₃ Y₃`. -/
theorem lorentzInner_fin_three (X Y : Fin 3 → ℝ) :
    lorentzInner X Y = X 0 * Y 0 + X 1 * Y 1 - X 2 * Y 2 := by
  unfold lorentzInner
  rw [Fin.sum_univ_two]
  rfl

/-- The Lorentz form of `ℝ²`: `X · Y = X₁ Y₁ - X₂ Y₂`. -/
theorem lorentzInner_fin_two (X Y : Fin 2 → ℝ) : lorentzInner X Y = X 0 * Y 0 - X 1 * Y 1 := by
  unfold lorentzInner
  rw [Fin.sum_univ_one]
  rfl

/-! ### The sheet -/

/-- The last coordinate vector is a point of `Hⁿ`. -/
theorem single_last_mem_upperHyperboloid :
    Pi.single (Fin.last n) (1 : ℝ) ∈ upperHyperboloid n :=
  ⟨lorentzInner_single_last, by simp⟩

/-- The points `(sinh t, cosh t)` lie on `H¹`. -/
theorem sinh_cosh_mem_upperHyperboloid (t : ℝ) :
    ![Real.sinh t, Real.cosh t] ∈ upperHyperboloid 1 := by
  refine ⟨?_, ?_⟩
  · rw [lorentzInner_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [Real.cosh_sq t]
  · exact Real.cosh_pos t

/-- The origin is not a point of `Hⁿ`. -/
theorem zero_notMem_upperHyperboloid : (0 : Fin (n + 1) → ℝ) ∉ upperHyperboloid n := by
  rintro ⟨-, h⟩
  simp at h

/-- The opposite of the base point, on the lower sheet, is not a point of `Hⁿ`. -/
theorem neg_single_last_notMem_upperHyperboloid :
    -Pi.single (Fin.last n) (1 : ℝ) ∉ upperHyperboloid n := by
  rintro ⟨-, h⟩
  simp at h
  linarith

/-- On `Hⁿ` the last coordinate is the square root of one plus the sum of the squares of the
others. -/
theorem sum_sq_eq_of_mem_upperHyperboloid {X : Fin (n + 1) → ℝ} (hX : X ∈ upperHyperboloid n) :
    ∑ i : Fin n, X i.castSucc * X i.castSucc = X (Fin.last n) * X (Fin.last n) - 1 := by
  have h := hX.1
  unfold lorentzInner at h
  linarith

/-- On `Hⁿ` the last coordinate is at least `1`. -/
theorem one_le_last_of_mem_upperHyperboloid {X : Fin (n + 1) → ℝ}
    (hX : X ∈ upperHyperboloid n) : 1 ≤ X (Fin.last n) := by
  have h := sum_sq_eq_of_mem_upperHyperboloid hX
  have h2 : 0 ≤ ∑ i : Fin n, X i.castSucc * X i.castSucc :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  nlinarith [hX.2]

/-! ### The hyperplane and its positive side: computed members -/

/-- The point `(3/4, 0, 5/4)` of `H²` lies on the hyperplane of `Y = (5, 0, 3)`. -/
theorem mem_polarHyperplane_fst_example :
    (![3 / 4, 0, 5 / 4] : Fin 3 → ℝ) ∈ (polarHyperplane ![5, 0, 3]).1 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [lorentzInner_fin_three]; simp; norm_num
  · simp [Fin.last]
  · rw [lorentzInner_fin_three]; simp; norm_num

/-- The point `(4/3, 0, 5/3)` of `H²` lies on the positive side for `Y = (5, 0, 3)`, and not on
the hyperplane. -/
theorem mem_polarHyperplane_snd_example :
    (![4 / 3, 0, 5 / 3] : Fin 3 → ℝ) ∈ (polarHyperplane ![5, 0, 3]).2 ∧
      (![4 / 3, 0, 5 / 3] : Fin 3 → ℝ) ∉ (polarHyperplane ![5, 0, 3]).1 := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [lorentzInner_fin_three]; simp; norm_num
  · simp [Fin.last]
  · rw [lorentzInner_fin_three]; simp; norm_num
  · rintro ⟨-, h⟩
    rw [lorentzInner_fin_three] at h
    simp at h
    norm_num at h

/-- The base point `(0, 0, 1)` of `H²` is on neither the hyperplane nor the positive side for
`Y = (5, 0, 3)`; it is on the positive side for `-Y`. -/
theorem basePoint_polarHyperplane_example :
    (![0, 0, 1] : Fin 3 → ℝ) ∉ (polarHyperplane ![5, 0, 3]).1 ∧
      (![0, 0, 1] : Fin 3 → ℝ) ∉ (polarHyperplane ![5, 0, 3]).2 ∧
      (![0, 0, 1] : Fin 3 → ℝ) ∈ (polarHyperplane (-![5, 0, 3])).2 := by
  refine ⟨?_, ?_, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rintro ⟨-, h⟩
    rw [lorentzInner_fin_three] at h
    simp at h
  · rintro ⟨-, h⟩
    rw [lorentzInner_fin_three] at h
    simp at h
    linarith
  · rw [lorentzInner_fin_three]; simp
  · simp [Fin.last]
  · rw [lorentzInner_fin_three]; simp

/-- The hyperplane of the first coordinate vector of `ℝ³` is the geodesic `X₁ = 0` of `H²`, and
its positive side is the half-plane `X₁ > 0`. -/
theorem polarHyperplane_single_zero (X : Fin 3 → ℝ) :
    (X ∈ (polarHyperplane ![1, 0, 0]).1 ↔ X ∈ upperHyperboloid 2 ∧ X 0 = 0) ∧
      (X ∈ (polarHyperplane ![1, 0, 0]).2 ↔ X ∈ upperHyperboloid 2 ∧ 0 < X 0) := by
  have h : lorentzInner X ![1, 0, 0] = X 0 := by
    rw [lorentzInner_fin_three]; simp
  constructor
  · change (X ∈ upperHyperboloid 2 ∧ lorentzInner X ![1, 0, 0] = 0) ↔ _
    rw [h]
  · change (X ∈ upperHyperboloid 2 ∧ 0 < lorentzInner X ![1, 0, 0]) ↔ _
    rw [h]

/-- The points `(0, sinh t, cosh t)` lie on the hyperplane of the first coordinate vector. -/
theorem sinh_cosh_mem_polarHyperplane (t : ℝ) :
    ![0, Real.sinh t, Real.cosh t] ∈ (polarHyperplane ![1, 0, 0]).1 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [lorentzInner_fin_three]
    simp
    nlinarith [Real.cosh_sq t]
  · exact Real.cosh_pos t
  · rw [lorentzInner_fin_three]; simp

/-! ### The hyperplane and its sides in `Hⁿ` -/

/-- The hyperplane consists of points of `Hⁿ`: in particular they have positive last
coordinate. -/
theorem last_pos_of_mem_polarHyperplane_fst {X Y : Fin (n + 1) → ℝ}
    (hX : X ∈ (polarHyperplane Y).1) : 0 < X (Fin.last n) :=
  hX.1.2

/-- The positive side consists of points of `Hⁿ`: in particular they have positive last
coordinate. -/
theorem last_pos_of_mem_polarHyperplane_snd {X Y : Fin (n + 1) → ℝ}
    (hX : X ∈ (polarHyperplane Y).2) : 0 < X (Fin.last n) :=
  hX.1.2

/-- The hyperplane does not meet its positive side. -/
theorem polarHyperplane_disjoint (Y : Fin (n + 1) → ℝ) :
    Disjoint (polarHyperplane Y).1 (polarHyperplane Y).2 := by
  rw [Set.disjoint_left]
  rintro X ⟨-, h1⟩ ⟨-, h2⟩
  rw [h1] at h2
  exact lt_irrefl _ h2

/-- The positive sides for `Y` and for `-Y` do not meet. -/
theorem polarHyperplane_snd_disjoint_neg (Y : Fin (n + 1) → ℝ) :
    Disjoint (polarHyperplane Y).2 (polarHyperplane (-Y)).2 := by
  rw [Set.disjoint_left]
  rintro X ⟨-, h1⟩ ⟨-, h2⟩
  rw [← neg_one_smul ℝ Y, lorentzInner_smul_right] at h2
  linarith

/-- Hyperbolic space is the union of the hyperplane and its two sides: the positive side and
the positive side for `-Y`. -/
theorem polarHyperplane_union (Y : Fin (n + 1) → ℝ) :
    (polarHyperplane Y).1 ∪ (polarHyperplane Y).2 ∪ (polarHyperplane (-Y)).2 =
      upperHyperboloid n := by
  ext X
  have hneg : lorentzInner X (-Y) = -lorentzInner X Y := by
    rw [← neg_one_smul ℝ Y, lorentzInner_smul_right]; ring
  constructor
  · rintro ((h | h) | h) <;> exact h.1
  · intro hX
    rcases lt_trichotomy (lorentzInner X Y) 0 with h | h | h
    · exact Or.inr ⟨hX, by rw [hneg]; linarith⟩
    · exact Or.inl (Or.inl ⟨hX, h⟩)
    · exact Or.inl (Or.inr ⟨hX, h⟩)

/-- The vector `-Y` has the same hyperplane as `Y`. -/
theorem polarHyperplane_neg_fst (Y : Fin (n + 1) → ℝ) :
    (polarHyperplane (-Y)).1 = (polarHyperplane Y).1 := by
  ext X
  have hneg : lorentzInner X (-Y) = -lorentzInner X Y := by
    rw [← neg_one_smul ℝ Y, lorentzInner_smul_right]; ring
  change (X ∈ upperHyperboloid n ∧ lorentzInner X (-Y) = 0) ↔
    (X ∈ upperHyperboloid n ∧ lorentzInner X Y = 0)
  rw [hneg, neg_eq_zero]

/-- A positive multiple of `Y` has the same hyperplane and the same positive side. -/
theorem polarHyperplane_smul {c : ℝ} (hc : 0 < c) (Y : Fin (n + 1) → ℝ) :
    polarHyperplane (c • Y) = polarHyperplane Y := by
  refine Prod.ext ?_ ?_
  · ext X
    change (X ∈ upperHyperboloid n ∧ lorentzInner X (c • Y) = 0) ↔
      (X ∈ upperHyperboloid n ∧ lorentzInner X Y = 0)
    rw [lorentzInner_smul_right, mul_eq_zero, or_iff_right hc.ne']
  · ext X
    change (X ∈ upperHyperboloid n ∧ 0 < lorentzInner X (c • Y)) ↔
      (X ∈ upperHyperboloid n ∧ 0 < lorentzInner X Y)
    rw [lorentzInner_smul_right, mul_pos_iff_of_pos_left hc]

/-! ### Vectors of real and of imaginary length -/

/-- The hyperplane of a vector of real length, `Y · Y > 0`, is not empty. -/
theorem polarHyperplane_fst_nonempty {Y : Fin (n + 1) → ℝ} (hY : 0 < lorentzInner Y Y) :
    (polarHyperplane Y).1.Nonempty := by
  set S : ℝ := ∑ i : Fin n, Y i.castSucc * Y i.castSucc with hS
  set y : ℝ := Y (Fin.last n) with hy
  have hq : 0 < S - y * y := hY
  have hS0 : 0 < S := by nlinarith [mul_self_nonneg y]
  set r : ℝ := Real.sqrt (S * (S - y * y)) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (mul_pos hS0 hq)
  have hr2 : r * r = S * (S - y * y) := Real.mul_self_sqrt (mul_pos hS0 hq).le
  let X : Fin (n + 1) → ℝ := Fin.snoc (fun i : Fin n => y * Y i.castSucc / r) (S / r)
  have hXc : ∀ i : Fin n, X i.castSucc = y * Y i.castSucc / r := fun i => by
    simp [X, Fin.snoc_castSucc]
  have hXl : X (Fin.last n) = S / r := by simp [X, Fin.snoc_last]
  have h1 : ∑ i : Fin n, X i.castSucc * Y i.castSucc = y / r * S := by
    rw [hS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hXc]; ring
  have h2 : ∑ i : Fin n, X i.castSucc * X i.castSucc = y / r * (y / r) * S := by
    rw [hS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hXc]; ring
  refine ⟨X, ⟨?_, ?_⟩, ?_⟩
  · change ∑ i : Fin n, X i.castSucc * X i.castSucc - X (Fin.last n) * X (Fin.last n) = -1
    rw [h2, hXl]
    field_simp
    nlinarith [hr2]
  · rw [hXl]
    exact div_pos hS0 hr0
  · change ∑ i : Fin n, X i.castSucc * Y i.castSucc - X (Fin.last n) * Y (Fin.last n) = 0
    rw [h1, hXl]
    field_simp
    ring

/-- If a point `X` of `Hⁿ` is orthogonal to `Y`, then the square of the last coordinate of `Y`
is at most `(X_{n+1}² - 1) / X_{n+1}²` times the sum of the squares of its other coordinates. -/
theorem last_sq_le_of_mem_polarHyperplane_fst {X Y : Fin (n + 1) → ℝ}
    (hX : X ∈ (polarHyperplane Y).1) :
    X (Fin.last n) ^ 2 * Y (Fin.last n) ^ 2 ≤
      (X (Fin.last n) ^ 2 - 1) * ∑ i : Fin n, Y i.castSucc ^ 2 := by
  obtain ⟨hH, hXY⟩ := hX
  have h1 := sum_sq_eq_of_mem_upperHyperboloid hH
  have h2 : ∑ i : Fin n, X i.castSucc * Y i.castSucc = X (Fin.last n) * Y (Fin.last n) := by
    unfold lorentzInner at hXY
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => X i.castSucc)
    (fun i : Fin n => Y i.castSucc)
  have h3 : ∑ i : Fin n, X i.castSucc ^ 2 = X (Fin.last n) ^ 2 - 1 := by
    rw [sq, ← h1]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, h3] at hcs
  nlinarith [hcs]

/-- If the hyperplane of `Y` is not empty, then `Y · Y ≥ 0`. -/
theorem lorentzInner_self_nonneg_of_nonempty {Y : Fin (n + 1) → ℝ}
    (h : (polarHyperplane Y).1.Nonempty) : 0 ≤ lorentzInner Y Y := by
  obtain ⟨X, hX⟩ := h
  have h1 := last_sq_le_of_mem_polarHyperplane_fst hX
  have h2 := one_le_last_of_mem_upperHyperboloid hX.1
  have h3 : 0 ≤ ∑ i : Fin n, Y i.castSucc ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h4 : ∑ i : Fin n, Y i.castSucc * Y i.castSucc = ∑ i : Fin n, Y i.castSucc ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  change 0 ≤ ∑ i : Fin n, Y i.castSucc * Y i.castSucc - Y (Fin.last n) * Y (Fin.last n)
  rw [h4]
  by_contra hcon
  rw [not_le] at hcon
  nlinarith [sq_nonneg (Y (Fin.last n)), mul_pos (lt_of_lt_of_le one_pos h2)
    (lt_of_lt_of_le one_pos h2)]

/-- A vector of imaginary length, `Y · Y < 0`, has an empty hyperplane: its orthogonal
complement does not meet `Hⁿ`. -/
theorem polarHyperplane_fst_eq_empty {Y : Fin (n + 1) → ℝ} (hY : lorentzInner Y Y < 0) :
    (polarHyperplane Y).1 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro X hX
  exact absurd (lorentzInner_self_nonneg_of_nonempty ⟨X, hX⟩) (not_le.mpr hY)

/-- The base point `(0, …, 0, 1)`, of imaginary length, has an empty hyperplane, and every point
of `Hⁿ` is on the positive side for its opposite. -/
theorem polarHyperplane_single_last :
    (polarHyperplane (Pi.single (Fin.last n) (1 : ℝ))).1 = ∅ ∧
      (polarHyperplane (-Pi.single (Fin.last n) (1 : ℝ))).2 = upperHyperboloid n := by
  refine ⟨polarHyperplane_fst_eq_empty (by rw [lorentzInner_single_last]; norm_num), ?_⟩
  ext X
  have h2 : lorentzInner X (-Pi.single (Fin.last n) (1 : ℝ)) = X (Fin.last n) := by
    unfold lorentzInner
    simp
  change (X ∈ upperHyperboloid n ∧ 0 < lorentzInner X (-Pi.single (Fin.last n) (1 : ℝ))) ↔ _
  rw [h2]
  exact ⟨fun h3 => h3.1, fun h3 => ⟨h3, h3.2⟩⟩

/-! ### The orientation -/

/-- The positive side is the side into which `Y` points: from a point `X` of the hyperplane of a
unit vector `Y`, the geodesic `cosh t • X + sinh t • Y` of `Hⁿ` with velocity `Y` lies on the
positive side for every `t > 0`. -/
theorem cosh_smul_add_sinh_smul_mem_polarHyperplane_snd {X Y : Fin (n + 1) → ℝ}
    (hY : lorentzInner Y Y = 1) (hX : X ∈ (polarHyperplane Y).1) {t : ℝ} (ht : 0 < t) :
    Real.cosh t • X + Real.sinh t • Y ∈ (polarHyperplane Y).2 := by
  have hXX : lorentzInner X X = -1 := hX.1.1
  have hXY : lorentzInner X Y = 0 := hX.2
  have hYX : lorentzInner Y X = 0 := by rw [lorentzInner_comm, hXY]
  have hsinh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hcs := Real.cosh_sq t
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [lorentzInner_add_left, lorentzInner_add_right, lorentzInner_smul_left,
      lorentzInner_smul_right, hXX, hXY, hYX, hY]
    nlinarith
  · have h1 := last_sq_le_of_mem_polarHyperplane_fst hX
    have h2 := one_le_last_of_mem_upperHyperboloid hX.1
    have h4 : ∑ i : Fin n, Y i.castSucc ^ 2 = 1 + Y (Fin.last n) ^ 2 := by
      have h5 : ∑ i : Fin n, Y i.castSucc * Y i.castSucc - Y (Fin.last n) * Y (Fin.last n) = 1 :=
        hY
      have h6 : ∑ i : Fin n, Y i.castSucc * Y i.castSucc = ∑ i : Fin n, Y i.castSucc ^ 2 :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [← h6]
      linarith
    rw [h4] at h1
    have h7 : Y (Fin.last n) ^ 2 < X (Fin.last n) ^ 2 := by nlinarith
    have h8 : |Y (Fin.last n)| < X (Fin.last n) := by
      rw [← abs_of_nonneg (le_trans zero_le_one h2)]
      exact sq_lt_sq.mp h7
    have h9 : Real.sinh t < Real.cosh t := Real.sinh_lt_cosh t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h10 : -X (Fin.last n) < Y (Fin.last n) := (abs_lt.mp h8).1
    nlinarith [Real.cosh_pos t]
  · simp only [lorentzInner_add_left, lorentzInner_smul_left, hXY, hY]
    linarith

end Hyperboloid
