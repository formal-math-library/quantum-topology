/-
The model spaces of surfaces with corners: the plane, the half-planes and the quadrant.
-/
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Orthants of the plane as model spaces

For a set `σ` of coordinates of the plane, `FactorizationHomology.Orthant σ` is the closed
subset of the plane where the coordinates in `σ` are nonnegative: the plane itself when `σ` is
empty, a half-plane when `σ` has one element, the quadrant when `σ` has both.  It is the model
space of a model with corners, `FactorizationHomology.orthantCorners σ`, so that it is a
manifold with corners with the single chart given by the inclusion into the plane.
-/

open Set
open scoped Manifold

noncomputable section

namespace FactorizationHomology

/-- The closed subset of the plane `ℝ²` where the coordinates with index in `σ` are
nonnegative: the plane for `σ = ∅`, the half-planes `ℝ≥0 × ℝ` and `ℝ × ℝ≥0` for `σ = {0}` and
`σ = {1}`, and the quadrant `ℝ≥0 × ℝ≥0` for `σ = {0, 1}`. -/
def Orthant (σ : Finset (Fin 2)) : Type :=
  {y : EuclideanSpace ℝ (Fin 2) // ∀ i ∈ σ, 0 ≤ y i}

namespace Orthant

variable {σ : Finset (Fin 2)}

instance : TopologicalSpace (Orthant σ) :=
  instTopologicalSpaceSubtype

/-- The point of the plane that a point of an orthant is. -/
def val (x : Orthant σ) : EuclideanSpace ℝ (Fin 2) :=
  Subtype.val x

theorem continuous_val : Continuous (val : Orthant σ → EuclideanSpace ℝ (Fin 2)) :=
  continuous_subtype_val

theorem range_val : range (val : Orthant σ → EuclideanSpace ℝ (Fin 2)) = {y | ∀ i ∈ σ, 0 ≤ y i} :=
  Subtype.range_val

theorem convex (σ : Finset (Fin 2)) :
    Convex ℝ {y : EuclideanSpace ℝ (Fin 2) | ∀ i ∈ σ, 0 ≤ y i} :=
  fun _ hx _ hy _ _ _ _ _ i hi => by
    dsimp at hx hy ⊢
    specialize hx i hi
    specialize hy i hi
    positivity

/-- The interior of the subset of the plane where the coordinates in `σ` are nonnegative is
the subset where they are positive. -/
theorem interior_setOf_nonneg (σ : Finset (Fin 2)) :
    interior {y : EuclideanSpace ℝ (Fin 2) | ∀ i ∈ σ, 0 ≤ y i} = {y | ∀ i ∈ σ, 0 < y i} := by
  apply Subset.antisymm
  · intro y hy i hi
    by_contra hlt
    have hcont : Continuous fun t : ℝ => y - t • EuclideanSpace.single i (1 : ℝ) := by
      fun_prop
    have hmem : ∀ᶠ t in nhds (0 : ℝ), y - t • EuclideanSpace.single i (1 : ℝ) ∈
        interior {y : EuclideanSpace ℝ (Fin 2) | ∀ i ∈ σ, 0 ≤ y i} := by
      refine hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
      simpa using hy
    have hpos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, ht0⟩ := ((hmem.filter_mono nhdsWithin_le_nhds).and hpos).exists
    have h1 := interior_subset ht i hi
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, if_true,
      smul_eq_mul, mul_one] at h1
    linarith
  · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | ∀ i ∈ σ, 0 < y i} := by
      have h : {y : EuclideanSpace ℝ (Fin 2) | ∀ i ∈ σ, 0 < y i} =
          ⋂ i ∈ σ, {y | 0 < y i} := by
        ext y
        simp
      rw [h]
      exact isOpen_biInter_finset fun i _ =>
        isOpen_lt continuous_const (EuclideanSpace.proj i).continuous
    exact interior_maximal (fun y hy i hi => (hy i hi).le) hopen

/-- The frontier of the subset of the plane where the coordinates in `σ` are nonnegative: the
points of it at which one of these coordinates vanishes. -/
theorem frontier_setOf_nonneg (σ : Finset (Fin 2)) :
    frontier {y : EuclideanSpace ℝ (Fin 2) | ∀ i ∈ σ, 0 ≤ y i} =
      {y | (∀ i ∈ σ, 0 ≤ y i) ∧ ∃ i ∈ σ, y i = 0} := by
  have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin 2) | ∀ i ∈ σ, 0 ≤ y i} := by
    have h : {y : EuclideanSpace ℝ (Fin 2) | ∀ i ∈ σ, 0 ≤ y i} = ⋂ i ∈ σ, {y | 0 ≤ y i} := by
      ext y
      simp
    rw [h]
    exact isClosed_biInter fun i _ =>
      isClosed_le continuous_const (EuclideanSpace.proj i).continuous
  rw [hclosed.frontier_eq, interior_setOf_nonneg]
  ext y
  constructor
  · rintro ⟨hy, hn⟩
    refine ⟨hy, ?_⟩
    by_contra hne
    exact hn fun i hi => lt_of_le_of_ne (hy i hi) fun h => hne ⟨i, hi, h.symm⟩
  · rintro ⟨hy, i, hi, h0⟩
    exact ⟨hy, fun hpos => (hpos i hi).ne' h0⟩

end Orthant

/-- The model with corners of an orthant of the plane: the inclusion of the orthant into the
plane, with the retraction of the plane onto the orthant that replaces the negative
coordinates with index in `σ` by zero. -/
def orthantCorners (σ : Finset (Fin 2)) :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) (Orthant σ) where
  toFun := Orthant.val
  invFun x := ⟨WithLp.toLp 2 fun i => if i ∈ σ then max (x i) 0 else x i, fun i hi => by
    simp only [if_pos hi, le_sup_right]⟩
  source := univ
  target := {x | ∀ i ∈ σ, 0 ≤ x i}
  map_source' x _ := x.property
  map_target' _ _ := mem_univ _
  left_inv' x _ := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    by_cases hi : i ∈ σ
    · simp only [if_pos hi]
      exact max_eq_left (x.2 i hi)
    · simp only [if_neg hi]
      rfl
  right_inv' x hx := by
    refine PiLp.ext fun i => ?_
    by_cases hi : i ∈ σ
    · simp only [Orthant.val, PiLp.toLp_apply, if_pos hi]
      exact max_eq_left (hx i hi)
    · simp only [Orthant.val, PiLp.toLp_apply, if_neg hi]
  source_eq := rfl
  convex_range' := by
    simp only [instIsRCLikeNormedField, ↓reduceDIte]
    apply Convex.convex_isRCLikeNormedField
    rw [Orthant.range_val]
    exact Orthant.convex σ
  nonempty_interior' := by
    rw [Orthant.range_val]
    refine ⟨WithLp.toLp 2 fun _ => 1, ?_⟩
    have h : {y : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 ≤ y i} ⊆
        {y | ∀ i ∈ σ, 0 ≤ y i} := fun y hy i _ => hy i
    refine interior_mono h ?_
    rw [interior_euclideanQuadrant]
    intro i
    simp
  continuous_toFun := Orthant.continuous_val
  continuous_invFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun i => by
      by_cases hi : i ∈ σ
      · simp only [if_pos hi]
        exact (PiLp.continuous_apply 2 _ i).max continuous_const
      · simp only [if_neg hi]
        exact PiLp.continuous_apply 2 _ i) _

@[simp]
theorem orthantCorners_apply (σ : Finset (Fin 2)) (x : Orthant σ) :
    orthantCorners σ x = x.val :=
  rfl

theorem range_orthantCorners (σ : Finset (Fin 2)) :
    range (orthantCorners σ) = {y | ∀ i ∈ σ, 0 ≤ y i} :=
  Orthant.range_val

end FactorizationHomology
