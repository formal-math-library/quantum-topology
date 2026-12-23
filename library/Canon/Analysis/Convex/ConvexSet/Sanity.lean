import Canon.Analysis.Convex.ConvexSet
import Mathlib.Analysis.Convex.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `IsConvexSet`

The notion agrees with Mathlib's `Convex ℝ` and with containing the closed segment between any
two points; on the real line it means being an interval. Intervals, the closed unit disc, a
closed half-plane, subspaces, intersections and linear images are convex; a pair of points, the
unit circle, a punctured line, a union of two separated intervals and the rational numbers are
not.
-/

namespace IsConvexSet

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The notion agrees with Mathlib's convexity over the real numbers. -/
theorem iff_convex (T : Set V) : IsConvexSet T ↔ Convex ℝ T := by
  constructor
  · intro h x hx y hy a b _ hb hab
    have h1 := h x hx y hy b hb (by linarith)
    rwa [show 1 - b = a by linarith] at h1
  · intro h x hx y hy t ht0 ht1
    exact h hx hy (by linarith) ht0 (by ring)

/-- A set is convex exactly when it contains the closed segment joining any two of its
points. -/
theorem iff_segment_subset (T : Set V) :
    IsConvexSet T ↔ ∀ x ∈ T, ∀ y ∈ T, segment ℝ x y ⊆ T :=
  (iff_convex T).trans convex_iff_segment_subset

/-- A convex set contains the midpoint of any two of its points. -/
theorem midpoint_mem {T : Set V} (hT : IsConvexSet T) {x y : V} (hx : x ∈ T) (hy : y ∈ T) :
    (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y ∈ T := by
  have h := hT x hx y hy 2⁻¹ (by norm_num) (by norm_num)
  rwa [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] at h

/-- A subset of the real line is convex exactly when it is an interval: with any two of its
points it contains all points between them. -/
theorem real_iff_ordConnected (T : Set ℝ) : IsConvexSet T ↔ T.OrdConnected :=
  (iff_convex T).trans convex_iff_ordConnected

/-! ### Convex sets -/

/-- The whole space is convex. -/
theorem univ : IsConvexSet (Set.univ : Set V) := fun _ _ _ _ _ _ _ ↦ Set.mem_univ _

/-- A set with one point is convex. -/
theorem singleton (x : V) : IsConvexSet ({x} : Set V) := by
  rintro _ rfl _ rfl t _ _
  rw [← add_smul, sub_add_cancel, one_smul]
  rfl

/-- A closed interval of the real line is convex. -/
theorem Icc (a b : ℝ) : IsConvexSet (Set.Icc a b) := by
  rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ t ht0 ht1
  have h1 : 0 ≤ 1 - t := by linarith
  constructor
  · have := mul_le_mul_of_nonneg_left hx1 h1
    have := mul_le_mul_of_nonneg_left hy1 ht0
    simp only [smul_eq_mul]
    linarith
  · have := mul_le_mul_of_nonneg_left hx2 h1
    have := mul_le_mul_of_nonneg_left hy2 ht0
    simp only [smul_eq_mul]
    linarith

/-- The closed upper half-plane is convex. -/
theorem upperHalfPlane : IsConvexSet {p : ℝ × ℝ | 0 ≤ p.2} := by
  intro x hx y hy t ht0 ht1
  have h1 : 0 ≤ 1 - t := by linarith
  have hx' : 0 ≤ x.2 := hx
  have hy' : 0 ≤ y.2 := hy
  change 0 ≤ (1 - t) * x.2 + t * y.2
  positivity

/-- The closed unit disc of the plane is convex. -/
theorem unitDisc : IsConvexSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
  intro x hx y hy t ht0 ht1
  have hx' : x.1 ^ 2 + x.2 ^ 2 ≤ 1 := hx
  have hy' : y.1 ^ 2 + y.2 ^ 2 ≤ 1 := hy
  change ((1 - t) * x.1 + t * y.1) ^ 2 + ((1 - t) * x.2 + t * y.2) ^ 2 ≤ 1
  have h1 : 0 ≤ 1 - t := by linarith
  nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2), mul_nonneg ht0 h1,
    mul_nonneg (mul_nonneg ht0 h1) (sq_nonneg (x.1 - y.1)),
    mul_nonneg (mul_nonneg ht0 h1) (sq_nonneg (x.2 - y.2)),
    mul_nonneg h1 (sub_nonneg.mpr hx'), mul_nonneg ht0 (sub_nonneg.mpr hy')]

/-- A linear subspace is convex. -/
theorem submodule (W : Submodule ℝ V) : IsConvexSet (W : Set V) := fun _ hx _ hy _ _ _ ↦
  W.add_mem (W.smul_mem _ hx) (W.smul_mem _ hy)

/-- The intersection of two convex sets is convex. -/
theorem inter {S T : Set V} (hS : IsConvexSet S) (hT : IsConvexSet T) : IsConvexSet (S ∩ T) :=
  fun x hx y hy t ht0 ht1 ↦ ⟨hS x hx.1 y hy.1 t ht0 ht1, hT x hx.2 y hy.2 t ht0 ht1⟩

/-- The image of a convex set under a linear map is convex. -/
theorem image {W : Type*} [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) {T : Set V}
    (hT : IsConvexSet T) : IsConvexSet (f '' T) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ t ht0 ht1
  exact ⟨_, hT x hx y hy t ht0 ht1, by rw [map_add, map_smul, map_smul]⟩

/-! ### Sets that are not convex -/

/-- Two distinct points do not form a convex set: their midpoint is missing. -/
theorem not_pair : ¬ IsConvexSet ({0, 1} : Set ℝ) := by
  intro h
  have h1 := h 0 (by simp) 1 (by simp) 2⁻¹ (by norm_num) (by norm_num)
  rcases h1 with h1 | h1 <;> norm_num at h1

/-- The unit circle is not convex: the midpoint of two opposite points is the centre. -/
theorem not_unitCircle : ¬ IsConvexSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} := by
  intro h
  have h1 := h (1, 0) (by simp) (-1, 0) (by simp) 2⁻¹ (by norm_num) (by norm_num)
  have h2 : ((1 - 2⁻¹ : ℝ) * 1 + 2⁻¹ * (-1)) ^ 2 + ((1 - 2⁻¹ : ℝ) * 0 + 2⁻¹ * 0) ^ 2 = 1 := h1
  norm_num at h2

/-- The real line without the origin is not convex. -/
theorem not_compl_zero : ¬ IsConvexSet ({0}ᶜ : Set ℝ) := by
  intro h
  have h1 := h (-1) (by simp) 1 (by simp) 2⁻¹ (by norm_num) (by norm_num)
  exact h1 (by simp only [smul_eq_mul, Set.mem_singleton_iff]; norm_num)

/-- A union of two convex sets need not be convex. -/
theorem not_union : ¬ IsConvexSet (Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3) := by
  intro h
  have h1 := h 1 (Or.inl ⟨by norm_num, le_rfl⟩) 2 (Or.inr ⟨le_rfl, by norm_num⟩) 2⁻¹
    (by norm_num) (by norm_num)
  simp only [smul_eq_mul, Set.mem_union, Set.mem_Icc] at h1
  rcases h1 with ⟨-, h1⟩ | ⟨h1, -⟩ <;> norm_num at h1

/-- The rational numbers contain the midpoint of any two of their points, but they are not a
convex subset of the real line. -/
theorem not_range_ratCast : ¬ IsConvexSet (Set.range ((↑) : ℚ → ℝ)) := by
  intro h
  have h2 : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h3 : √2 ≤ 2 := by
    rw [show (2 : ℝ) = √4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h1 := h 0 ⟨0, by simp⟩ 1 ⟨1, by simp⟩ (√2 - 1) (by linarith) (by linarith)
  rw [smul_zero, zero_add, smul_eq_mul, mul_one] at h1
  exact (irrational_sqrt_two.sub_ratCast 1) (by simpa using h1)

end IsConvexSet
