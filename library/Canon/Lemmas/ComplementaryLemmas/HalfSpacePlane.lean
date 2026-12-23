import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The boundary plane of the half-space

The boundary of the closed half-space of dimension three is a plane. This file gives its
parametrization by two real numbers, and a map of the plane onto itself that is not injective.

## Main definitions

* `ComplementaryLemmas.HalfSpacePlane.incl`: the plane as the boundary of the half-space.
* `ComplementaryLemmas.HalfSpacePlane.fold`: a map of the plane onto itself that squeezes a strip.
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace ComplementaryLemmas.HalfSpacePlane

/-- The point `(0, a, b)` of the half-space. -/
def incl : C(ℝ × ℝ, EuclideanHalfSpace 3) where
  toFun p := ⟨WithLp.toLp 2 ![0, p.1, p.2], le_refl (0 : ℝ)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    exacts [continuous_const, continuous_fst, continuous_snd]

/-- The two parameters of a point of the half-space. -/
def param (x : EuclideanHalfSpace 3) : ℝ × ℝ :=
  ((Subtype.val x : EuclideanSpace ℝ (Fin 3)) 1, (Subtype.val x : EuclideanSpace ℝ (Fin 3)) 2)

theorem continuous_param : Continuous param :=
  ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).prodMk
    ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)

theorem param_incl (p : ℝ × ℝ) : param (incl p) = p := rfl

/-- The parametrized points are those with first coordinate `0`. -/
theorem range_incl_eq : range incl = {x | (Subtype.val x : EuclideanSpace ℝ (Fin 3)) 0 = 0} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    rfl
  · intro h
    refine ⟨param x, Subtype.ext (PiLp.ext fun i => ?_)⟩
    fin_cases i
    exacts [Eq.symm h, rfl, rfl]

/-- They are the points of the boundary. -/
theorem range_incl : range incl = (𝓡∂ 3).boundary (EuclideanHalfSpace 3) := by
  rw [range_incl_eq]
  ext x
  change _ ↔ (Subtype.val x : EuclideanSpace ℝ (Fin 3)) ∈ frontier (range (𝓡∂ 3))
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

/-- The plane is closed in the half-space. -/
theorem isClosedEmbedding_incl : IsClosedEmbedding incl where
  toIsEmbedding := .of_leftInverse param_incl continuous_param incl.continuous
  isClosed_range := by
    rw [range_incl_eq]
    exact isClosed_eq ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val) continuous_const

/-- The map of the plane onto itself that squeezes the strip `0 ≤ a ≤ 1` to a line. -/
def fold : C(ℝ × ℝ, ℝ × ℝ) where
  toFun p := (max (p.1 - 1) 0 + min p.1 0, p.2)
  continuous_toFun := by fun_prop

theorem surjective_fold : Function.Surjective fold := by
  rintro ⟨a, b⟩
  rcases le_total a 0 with h | h
  · exact ⟨(a, b), Prod.ext (by simp [fold, h, show a - 1 ≤ 0 by linarith]) rfl⟩
  · exact ⟨(a + 1, b), Prod.ext (by simp [fold, h, show 0 ≤ a + 1 by linarith]) rfl⟩

theorem fold_eq_fold : fold (0, 0) = fold (1, 0) := by simp [fold]

/-- The squeezed plane is still the whole boundary. -/
theorem range_incl_comp_fold :
    range (incl.comp fold) = (𝓡∂ 3).boundary (EuclideanHalfSpace 3) := by
  rw [ContinuousMap.coe_comp, surjective_fold.range_comp, range_incl]

end ComplementaryLemmas.HalfSpacePlane
