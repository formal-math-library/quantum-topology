/-
A nonzero boundary theory has a nonzero value at the point.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.CurveValues
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.SurfaceValues

/-!
# A nonzero boundary theory has a nonzero value at the point

## Main results

* `HigherFusion.FusEmbedding.not_subsingleton_end_of_isNonzeroBoundaryTheory`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherBord CobordismProgram TensorCat

noncomputable section

namespace HigherFusion

/-- **A nonzero boundary theory whose value at the point is a 1-morphism out of a unit of the
fully dualizable part has there a value with an endomorphism other than the identity.** -/
theorem FusEmbedding.not_subsingleton_end_of_isNonzeroBoundaryTheory
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
    {Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj} (hZb : IsNonzeroBoundaryTheory Zb)
    {a b : (E.part.obj (1 : ℕ)).Obj} (ha : IsUnitObj E.part a)
    {f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj} (hf : E.IsPartBoundaryValue Zb f) :
    ¬ Subsingleton (End (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace a b).idHom f))) := fun _ =>
  hZb.elim (fun ⟨_, _, hq, hp, h⟩ => E.not_isNonzeroTwoMorphism_curve ha hf hq hp h)
    fun ⟨_, _, hq, hp, h⟩ => E.not_isNonzeroThreeMorphism_surface ha hf hq hp h

end HigherFusion

end
