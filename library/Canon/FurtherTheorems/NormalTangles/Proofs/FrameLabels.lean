import Canon.HigherFusion.Ribbon.Proofs.ExactLabels
import Canon.Lemmas.FurtherTheorems.NormalTangles.FramePlane

/-!
# Frames of normal spaces as labels at the ends of paths of planes

The units of the operators of a space move its frames, and the plane of a moved frame is the
conjugate of the plane of the frame.  So tangles with trivialised normal bundles are, on every
level, weakly equivalent to the tangles with labels at the ends of paths of planes.

## Main results

* `FurtherTheorems.NormalTangles.exists_framePlane_eq`: every plane has a frame.
* `FurtherTheorems.NormalTangles.isWeakEquivalence_constPath_framePlane`: frames as labels.
-/

open HigherFusion TangleGeneral.Labels CategoryTheory

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace FurtherTheorems.NormalTangles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {c : ℕ}

/-- The vectors of a frame span its plane. -/
theorem toSubmodule_framePlane (v : StiefelManifold.opens E c) :
    (framePlane E c v).toSubmodule = Submodule.span ℝ (Set.range v.1) :=
  Submodule.range_starProjection _

/-- Every plane has a frame. -/
theorem exists_framePlane_eq (P : RealGrassmannian c E) : ∃ v, framePlane E c v = P := by
  let b := Module.finBasisOfFinrankEq ℝ P.toSubmodule P.2.2
  refine ⟨⟨fun i => (b i : E), b.linearIndependent.map' _ (Submodule.ker_subtype _)⟩,
    Subtype.ext (ContinuousLinearMap.IsStarProjection.ext (framePlane E c _).2.1 P.2.1 ?_)⟩
  refine (toSubmodule_framePlane _).trans ?_
  change Submodule.span ℝ (Set.range (P.toSubmodule.subtype ∘ b)) = P.toSubmodule
  rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

variable (E c) in
/-- Units of the operators move frames. -/
def moveFrame : C({u : E →L[ℝ] E // IsUnit u} × StiefelManifold.opens E c,
    StiefelManifold.opens E c) where
  toFun p := ⟨fun i => p.1.1 (p.2.1 i), p.2.2.map' (p.1.1 : E →ₗ[ℝ] E)
    (LinearMap.ker_eq_bot.2 (ContinuousLinearMap.isUnit_iff_bijective.1 p.1.2).1)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_subtype_val.comp continuous_fst).clm_apply
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

/-- The plane of a moved frame is the conjugate of the plane of the frame. -/
theorem framePlane_moveFrame (u : {u : E →L[ℝ] E // IsUnit u}) (v : StiefelManifold.opens E c)
    (P : RealGrassmannian c E) (h : u.1 * (framePlane E c v).1 = P.1 * u.1) :
    framePlane E c (moveFrame E c (u, v)) = P := by
  refine Subtype.ext (ContinuousLinearMap.IsStarProjection.ext (framePlane E c _).2.1 P.2.1 ?_)
  have hs : (u.1 : E →ₗ[ℝ] E).range = ⊤ :=
    LinearMap.range_eq_top.2 (ContinuousLinearMap.isUnit_iff_bijective.1 u.2).2
  calc (framePlane E c (moveFrame E c (u, v))).toSubmodule
      = Submodule.span ℝ (Set.range fun i => u.1 (v.1 i)) := toSubmodule_framePlane _
    _ = (Submodule.span ℝ (Set.range v.1)).map (u.1 : E →ₗ[ℝ] E) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    _ = ((framePlane E c v).1 : E →ₗ[ℝ] E).range.map (u.1 : E →ₗ[ℝ] E) :=
      congrArg _ (toSubmodule_framePlane v).symm
    _ = ((u.1 * (framePlane E c v).1 : E →L[ℝ] E) : E →ₗ[ℝ] E).range :=
      (LinearMap.range_comp _ _).symm
    _ = ((P.1 * u.1 : E →L[ℝ] E) : E →ₗ[ℝ] E).range := by rw [h]
    _ = (P.1 : E →ₗ[ℝ] E).range := LinearMap.range_comp_of_range_eq_top _ hs

variable {r e n : ℕ}

/-- **Tangles with trivialised normal bundles are tangles with labels at the ends of paths of
planes**, up to weak equivalence on every level. -/
theorem isWeakEquivalence_constPath_framePlane (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((Labelled.map (a' := pathStart (framePlane _ _))
      (a := framePlane (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) (r + e)) (constPath _)
      fun _ => rfl).app K) :=
  isWeakEquivalence_constPath _ (moveFrame _ _) (fun _ => rfl) framePlane_moveFrame K

end FurtherTheorems.NormalTangles
