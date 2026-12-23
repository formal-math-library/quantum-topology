/-
Tests for regular values throughout a subset.
-/
import Canon.Geometry.Manifold.RegularValueOn
import Canon.Geometry.Manifold.Transversality.Sanity
import Canon.Lemmas.Geometry.Manifold.RealSubmersion
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Canon.Lemmas.FurtherNotions.MathlibLinks.SmoothMaps

/-!
# Tests for regular values throughout a subset

Tests for `Manifold.IsRegularValueOn I J f y X`: the point `y` is a regular value of `f`
throughout the subset `X` of the source.

* The condition is on the points of `f⁻¹(y) ∩ X` (`isRegularValueOn_iff_forall_mem_inter`); for a
  smooth map it is the surjectivity of the differentials alone
  (`isRegularValueOn_iff_of_contMDiff`), and a point where the map is not differentiable is never
  regular (`not_isRegularValueOn_of_not_mdifferentiableAt`).
* For `X = Set.univ` it is the library's `Manifold.IsRegularValue`
  (`isRegularValueOn_univ_iff_isRegularValue`); for a smooth map this says that the differential
  is surjective at every point of the fibre (`isRegularValueOn_univ_iff_of_contMDiff`).
* For a smooth map it says that the map is a submersion, in Mathlib's sense, at the points of
  `f⁻¹(y) ∩ X` (`isRegularValueOn_iff_isSubmersionAt`).
* It is transversality to the point `y` throughout `X` in the sense of `Manifold.IsTransverseOn`
  (`isTransverseOn_point_iff_isRegularValueOn`).
* It is local in `X`: it passes to subsets and unions and holds for the empty set, and only the
  part of `X` in the fibre matters (`isRegularValueOn_mono`, `isRegularValueOn_union`,
  `isRegularValueOn_empty`, `isRegularValueOn_iff_forall_singleton`,
  `isRegularValueOn_inter_preimage_iff`); a value that is not taken on `X` is regular throughout
  `X` (`isRegularValueOn_of_disjoint`).
* A regular value that is taken on `X` forces `dim N ≤ dim M`
  (`finrank_le_of_isRegularValueOn`).
* Examples: `0` is a regular value of `x ↦ x³ - x²` throughout `X` exactly when `0 ∉ X`: the
  fibre is `{0, 1}`, and the derivative vanishes at `0` but not at `1`
  (`isRegularValueOn_cube_sub_sq_zero_iff`), so `0` is not a regular value of this function
  (`not_isRegularValueOn_cube_sub_sq_zero_univ`).  The value `c` of `x² + y²` on the plane is
  regular throughout `X` unless `c = 0` and `X` contains the origin (`isRegularValueOn_sumSq_iff`).
  Every value of a coordinate projection of the plane is regular (`isRegularValueOn_fst`), and no
  value taken by the inclusion of a line in the plane is regular (`not_isRegularValueOn_inl`).
  The value `0` of the absolute value is not regular throughout any set containing `0`
  (`not_isRegularValueOn_abs_zero`).
-/

namespace Manifold.RegularValueOnSanity

open Set
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The condition is on the points of `f⁻¹(y) ∩ X`. -/
theorem isRegularValueOn_iff_forall_mem_inter (f : M → N) (y : N) (X : Set M) :
    IsRegularValueOn I J f y X ↔
      ∀ x ∈ f ⁻¹' {y} ∩ X,
        MDifferentiableAt I J f x ∧ Function.Surjective (mfderiv I J f x) :=
  ⟨fun h x hx => h x hx.2 hx.1, fun h x hx hy => h x ⟨hy, hx⟩⟩

/-- **For a smooth map the notion is the one of the source**: `y` is a regular value of `f`
throughout `X` exactly when the differential of `f` is surjective at every point of
`f⁻¹(y) ∩ X`. -/
theorem isRegularValueOn_iff_of_contMDiff {f : M → N} (hf : ContMDiff I J ∞ f) (y : N)
    (X : Set M) :
    IsRegularValueOn I J f y X ↔
      ∀ x ∈ f ⁻¹' {y} ∩ X, Function.Surjective (mfderiv I J f x) :=
  ⟨fun h x hx => (h x hx.2 hx.1).2,
    fun h x hx hy => ⟨hf.mdifferentiableAt (by simp), h x ⟨hy, hx⟩⟩⟩

/-- A point of `f⁻¹(y) ∩ X` where `f` is not differentiable prevents `y` from being a regular
value throughout `X`. -/
theorem not_isRegularValueOn_of_not_mdifferentiableAt {f : M → N} {y : N} {X : Set M} {x : M}
    (hx : x ∈ X) (hy : f x = y) (hf : ¬ MDifferentiableAt I J f x) :
    ¬ IsRegularValueOn I J f y X :=
  fun h => hf (h x hx hy).1

/-- **Throughout the whole source** the notion is the library's `Manifold.IsRegularValue`. -/
theorem isRegularValueOn_univ_iff_isRegularValue (f : M → N) (y : N) :
    IsRegularValueOn I J f y univ ↔ IsRegularValue I J f y :=
  ⟨fun h x hx => h x (mem_univ x) hx, fun h x _ hx => h x hx⟩

/-- **A regular value of a smooth map**: the differential is surjective at every point of the
fibre. -/
theorem isRegularValueOn_univ_iff_of_contMDiff {f : M → N} (hf : ContMDiff I J ∞ f) (y : N) :
    IsRegularValueOn I J f y univ ↔ ∀ x, f x = y → Function.Surjective (mfderiv I J f x) :=
  ⟨fun h x hx => (h x (mem_univ x) hx).2,
    fun h x _ hx => ⟨hf.mdifferentiableAt (by simp), h x hx⟩⟩

/-- **Transversality to a point**: `y` is a regular value of `f` throughout `X` exactly when `f`
is transverse throughout `X` to the point `y`, regarded as a submanifold of dimension zero. -/
theorem isTransverseOn_point_iff_isRegularValueOn (f : M → N) (y : N) (X : Set M) :
    IsTransverseOn I J 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) f
        (fun _ : EuclideanSpace ℝ (Fin 0) => y) X ↔
      IsRegularValueOn I J f y X := by
  constructor
  · intro h x hxX hx
    obtain ⟨h1, -, h3⟩ := h x hxX 0 hx
    refine ⟨h1, fun z => ?_⟩
    obtain ⟨a, ⟨b, rfl⟩, w, ⟨q, rfl⟩, hz⟩ := Submodule.mem_sup.1 (Submodule.eq_top_iff'.1 h3 z)
    refine ⟨b, ?_⟩
    subst hz
    rw [mfderiv_const]
    exact (add_zero _).symm
  · intro h x hxX p hx
    obtain ⟨h1, h3⟩ := h x hxX hx
    exact ⟨h1, mdifferentiableAt_const, eq_top_iff.2 fun z _ => Submodule.mem_sup_left (h3 z)⟩

/-- A regular value throughout a set is a regular value throughout every subset. -/
theorem isRegularValueOn_mono {f : M → N} {y : N} {X X' : Set M} (hX : X ⊆ X')
    (h : IsRegularValueOn I J f y X') : IsRegularValueOn I J f y X :=
  fun x hx hy => h x (hX hx) hy

/-- Every point is a regular value throughout the empty set. -/
theorem isRegularValueOn_empty (f : M → N) (y : N) : IsRegularValueOn I J f y ∅ :=
  fun _ hx => hx.elim

/-- A point is a regular value throughout a union exactly when it is one throughout both
sets. -/
theorem isRegularValueOn_union (f : M → N) (y : N) (X X' : Set M) :
    IsRegularValueOn I J f y (X ∪ X') ↔
      IsRegularValueOn I J f y X ∧ IsRegularValueOn I J f y X' :=
  ⟨fun h => ⟨isRegularValueOn_mono subset_union_left h,
    isRegularValueOn_mono subset_union_right h⟩,
    fun h x hx hy => hx.elim (fun hx => h.1 x hx hy) fun hx => h.2 x hx hy⟩

/-- The condition is pointwise in `X`. -/
theorem isRegularValueOn_iff_forall_singleton (f : M → N) (y : N) (X : Set M) :
    IsRegularValueOn I J f y X ↔ ∀ x ∈ X, IsRegularValueOn I J f y {x} :=
  ⟨fun h _ hx => isRegularValueOn_mono (singleton_subset_iff.2 hx) h,
    fun h x hx hy => h x hx x rfl hy⟩

/-- Only the part of `X` inside the fibre of `y` matters. -/
theorem isRegularValueOn_inter_preimage_iff (f : M → N) (y : N) (X : Set M) :
    IsRegularValueOn I J f y (f ⁻¹' {y} ∩ X) ↔ IsRegularValueOn I J f y X :=
  ⟨fun h x hx hy => h x ⟨hy, hx⟩ hy, isRegularValueOn_mono inter_subset_right⟩

/-- A value that `f` does not take on `X` is a regular value of `f` throughout `X`. -/
theorem isRegularValueOn_of_disjoint {f : M → N} {y : N} {X : Set M}
    (h : Disjoint (f ⁻¹' {y}) X) : IsRegularValueOn I J f y X :=
  fun _ hx hy => (disjoint_left.1 h hy hx).elim

/-- A regular value that is taken on `X` forces the dimension of the target to be at most the
dimension of the source. -/
theorem finrank_le_of_isRegularValueOn [FiniteDimensional ℝ E] {f : M → N} {y : N} {X : Set M}
    (h : IsRegularValueOn I J f y X) {x : M} (hx : x ∈ X) (hy : f x = y) :
    Module.finrank ℝ E' ≤ Module.finrank ℝ E :=
  LinearMap.finrank_le_finrank_of_surjective
    (f := (mfderiv I J f x : TangentSpace I x →ₗ[ℝ] TangentSpace J (f x))) (h x hx hy).2

end General

/-- A value of a smooth map is regular throughout a set exactly when the map is a submersion, in
Mathlib's sense, at the points of the set with this value. -/
theorem isRegularValueOn_iff_isSubmersionAt {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') ∞ N] {f : M → N}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f) (y : N) (X : Set M) :
    IsRegularValueOn 𝓘(ℝ, E) 𝓘(ℝ, E') f y X ↔
      ∀ x ∈ X, f x = y → IsSubmersionAt 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f x :=
  FurtherNotions.MathlibLinks.isRegularValueOn_iff_isSubmersionAt hf y X

section Examples

/-- **Example**: `0` is a regular value of `x ↦ x³ - x²` throughout `X` exactly when `0 ∉ X`.
The fibre of `0` is `{0, 1}`; the derivative `3x² - 2x` vanishes at `0` and is `1` at `1`. -/
theorem isRegularValueOn_cube_sub_sq_zero_iff (X : Set ℝ) :
    IsRegularValueOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 3 - x ^ 2) 0 X ↔ (0 : ℝ) ∉ X := by
  constructor
  · intro h h0
    have h1 := (Real.hasDerivAt_cube_sub_sq 0).mdifferentiableAt_and_surjective_mfderiv_iff.1
      (h 0 h0 (by norm_num))
    norm_num at h1
  · intro h0 x hx hy
    refine (Real.hasDerivAt_cube_sub_sq x).mdifferentiableAt_and_surjective_mfderiv_iff.2 ?_
    rcases (Real.cube_sub_sq_eq_zero_iff x).1 hy with rfl | rfl
    · exact (h0 hx).elim
    · norm_num

/-- **Non-example**: `0` is not a regular value of `x ↦ x³ - x²`. -/
theorem not_isRegularValueOn_cube_sub_sq_zero_univ :
    ¬ IsRegularValueOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => x ^ 3 - x ^ 2) 0 univ :=
  fun h => (isRegularValueOn_cube_sub_sq_zero_iff univ).1 h (mem_univ 0)

/-- **Example**: the value `c` of the function `x² + y²` on the plane is a regular value
throughout `X`, unless `c = 0` and `X` contains the origin. -/
theorem isRegularValueOn_sumSq_iff (c : ℝ) (X : Set (EuclideanSpace ℝ (Fin 2))) :
    IsRegularValueOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) TransversalitySanity.sumSq c X ↔
      (c = 0 → (0 : EuclideanSpace ℝ (Fin 2)) ∉ X) := by
  constructor
  · rintro h rfl h0
    obtain ⟨-, hs⟩ := h 0 h0 (by simp [TransversalitySanity.sumSq])
    rw [TransversalitySanity.mfderiv_sumSq] at hs
    have hs' : Function.Surjective ⇑(2 • innerSL ℝ (0 : EuclideanSpace ℝ (Fin 2))) := hs
    obtain ⟨w, hw⟩ := hs' 1
    simp at hw
  · intro h v hv hc
    refine ⟨TransversalitySanity.mdifferentiableAt_sumSq v, ?_⟩
    have hv0 : v ≠ 0 := by
      rintro rfl
      refine h ?_ hv
      rw [← hc]
      simp [TransversalitySanity.sumSq]
    rw [TransversalitySanity.mfderiv_sumSq]
    exact TransversalitySanity.surjective_two_innerSL hv0

/-- **Example**: every value of the first coordinate of the plane is a regular value. -/
theorem isRegularValueOn_fst (y : ℝ) (X : Set (ℝ × ℝ)) :
    IsRegularValueOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) y X := by
  intro p _ _
  refine ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).mdifferentiableAt, ?_⟩
  rw [ContinuousLinearMap.mfderiv_eq]
  exact fun t => ⟨(t, 0), rfl⟩

/-- **Non-example**: the value `0` of the inclusion of a line in the plane is not a regular
value: the differential of the inclusion is injective, but not surjective. -/
theorem not_isRegularValueOn_inl :
    ¬ IsRegularValueOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (ContinuousLinearMap.inl ℝ ℝ ℝ) 0 univ := by
  intro h
  obtain ⟨-, hs⟩ := h 0 (mem_univ 0) (map_zero _)
  rw [ContinuousLinearMap.mfderiv_eq] at hs
  obtain ⟨t, ht⟩ := hs ((0, 1) : ℝ × ℝ)
  have h2 : (0 : ℝ) = 1 := congrArg Prod.snd ht
  exact zero_ne_one h2

/-- **Non-example**: the value `0` of the absolute value is not regular throughout a set that
contains `0`, where the absolute value is not differentiable. -/
theorem not_isRegularValueOn_abs_zero {X : Set ℝ} (h0 : (0 : ℝ) ∈ X) :
    ¬ IsRegularValueOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (abs : ℝ → ℝ) 0 X :=
  not_isRegularValueOn_of_not_mdifferentiableAt h0 abs_zero fun h =>
    not_differentiableAt_abs_zero (mdifferentiableAt_iff_differentiableAt.1 h)

end Examples

end Manifold.RegularValueOnSanity
