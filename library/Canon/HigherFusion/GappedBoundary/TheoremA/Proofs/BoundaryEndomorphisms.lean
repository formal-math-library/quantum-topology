/-
The value at the point of a nonzero boundary theory has fusion endomorphisms.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.BoundaryValue
import Canon.HigherFusion.GappedBoundary.Proofs.EndFusionValue
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.Assembly

/-!
# The endomorphisms of a boundary value

* `HigherFusion.FusEmbedding.exists_boundaryInput`: the value at the point of a nonzero boundary
  theory is a 1-morphism of the fully dualizable part out of a unit whose endomorphisms form a
  fusion category.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
  CobordismProgram TensorCat

noncomputable section

namespace HigherFusion

/-- The value at the point of a nonzero boundary theory lies in the part and has fusion
endomorphisms. -/
theorem FusEmbedding.exists_boundaryInput {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (E : FusEmbedding C) {F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}
    {Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj} (hZb : IsFramedBoundaryTheory Zb F)
    (hnz : IsNonzeroBoundaryTheory Zb) :
    ∃ (a b : (E.part.obj (1 : ℕ)).Obj) (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj)
      (Φ : FinTensorCat.{0, 0, 1} ℂ),
      E.IsPartBoundaryValue Zb f ∧ IsUnitObj E.part a ∧
        E.IsObjLift b ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F) ∧
          IsFusionCat Φ ∧ E.IsEndCategory Φ.carrier f := by
  obtain ⟨a, b, f, hf, ha, hb⟩ := exists_isPartBoundaryValue E hZb
  obtain ⟨Φ, hΦ, hEnd⟩ := exists_isFusionCat_endCategory E f ha
    (E.not_subsingleton_end_of_isNonzeroBoundaryTheory hnz ha hf)
  exact ⟨a, b, f, Φ, hf, ha, hb, hΦ, hEnd⟩

end HigherFusion
