/-
The double loops at the value at the point as a semisimple braided category.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.PartTheory
import Canon.HigherFusion.GappedBoundary.Proofs.CircleClause.Multiples
import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.Existence
import Canon.HigherFusion.GappedBoundary.Proofs.Duality.LoopMultiples
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.TransposeMultiples
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.UnitArrowModel
import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-!
# The braided category of double loops at the value at the point

The value of a framed theory at the point lies in the fully dualizable part. The double loops at
it are linearly the arrows from an identity of a unit into a 1-morphism over the value at the
bounding circle, a semisimple category, which so inherits their braided monoidal structure.

## Main results

* `HigherFusion.FusEmbedding.exists_isObjLift_evalPoint`: the value at the point is in the part.
* `HigherFusion.FusEmbedding.exists_isLoopCategory`: the double loops as a braided category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord TensorCat

noncomputable section

namespace HigherFusion

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The value of a framed theory at the point lies in the fully dualizable part. -/
theorem exists_isObjLift_evalPoint (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj) :
    ∃ x : (E.part.obj (1 : ℕ)).Obj,
      E.IsObjLift x ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F) := by
  obtain ⟨D, ι, -, hD, hd, hv⟩ := CobordismGeneral.DualPart.exists_framedPart C E.isPart.1
  obtain ⟨κ, hκ⟩ := exists_comp_eq_of_isFullyDualizablePart E.isPart
    ((isFullyDualizableCategory_iff_complete_and_hasDuals D (by decide)).2 ⟨hD, hd⟩) ι
  obtain ⟨t, ht⟩ := hv F (1 : ℕ) (op (zeroIndex 3)) (PBordFrGamma.point 3)
  refine ⟨objMap (κ.app (1 : ℕ)) t, ?_⟩
  have e : objMap (E.partι.app (1 : ℕ)) (objMap (κ.app (1 : ℕ)) t) =
      (PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F := by
    refine (congrArg (fun ψ => objMap (ψ.app (1 : ℕ)) t) hκ).trans (ht.trans ?_)
    exact (congrArg (fun φ => φ.app (op ⦋0⦌) F)
      (symmMonoidalFun.evalObj_eq C (PBordFrGamma.point 3))).symm
  exact Eq.subst (motive := fun z => IsEquivalentObj (C.obj (1 : ℕ))
    (objMap (E.partι.app (1 : ℕ)) (objMap (κ.app (1 : ℕ)) t)) z) e (IsEquivalentObj.refl _ _)

/-- The double loops at an object of the part over the value at the point are linearly the arrows
from the identity of a unit into a 1-morphism over the value at the bounding circle. -/
theorem exists_linearComparison_loops (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj)
    {x : (E.part.obj (1 : ℕ)).Obj}
    (hx : E.IsObjLift x ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F)) :
    ∃ M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ), IsSemisimple M.carrier ∧
      ∃ L : hoCat (((E.part.obj (1 : ℕ)).homSpace x x).homSpace ((E.part.obj (1 : ℕ)).idHom x)
          ((E.part.obj (1 : ℕ)).idHom x)) ⥤ M.carrier,
        L.IsEquivalence ∧ E.PreservesScalarMultiples L := by
  obtain ⟨hD, T₂, O, a, c, w, hf, hd, hT, hcw, hcomp, hu, -⟩ :=
    Arm.exists_arrowLiesOver_boundingCircle E.isPart F hx
  obtain ⟨G, hG, hGm⟩ := exists_loops_arrowEnd_multiples hD a hf hd (isEquivalentObj_symm hT)
  obtain ⟨H, hH, hHm⟩ := exists_unitHom_equivalence_end (hD.2 (1 : ℕ)) hcw hcomp
  obtain ⟨M, hM, K, hK, hKl⟩ := E.exists_linearComparison_unitArrow hu w
  refine ⟨M, hM, G ⋙ H.inv ⋙ K, inferInstance, ?_⟩
  rintro z g h η θ ⟨b, φ, hφ, hm⟩
  simp only [Functor.comp_map]
  exact hKl z _ _ ⟨b, φ, hφ, IsUnitMultiple.inv_map hD H
    (fun {_ _} {r r'} => hHm _ (respectsComposition_isUnitMultiple hD φ) r r') (hGm φ η θ hm)⟩

/-- The double loops at an object of the part over the value at the point form a semisimple complex
linear braided category. -/
theorem exists_isLoopCategory (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj)
    {x : (E.part.obj (1 : ℕ)).Obj}
    (hx : E.IsObjLift x ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F)) :
    ∃ (B : Type 1) (_ : Category.{0} B) (_ : Preadditive B) (_ : Linear ℂ B)
      (_ : MonoidalCategory B) (_ : BraidedCategory B) (_ : IsLocallyFinite ℂ B),
      IsSemisimple B ∧ E.IsLoopCategory B x := by
  obtain ⟨M, hM, L, hL, hLl⟩ := E.exists_linearComparison_loops F hx
  obtain ⟨B₁, _, _, _, ⟨c₁⟩⟩ := exists_loopComparisons (x := x) (E.part_complete.2 (1 : ℕ))
  have := c₁.isEquivalence
  let e : B₁ ≌ M.carrier := c₁.realize.asEquivalence.symm.trans L.asEquivalence
  let _ : Preadditive (Monoidal.Transported e) := (inferInstance : Preadditive M.carrier)
  let _ : Linear ℂ (Monoidal.Transported e) := (inferInstance : Linear ℂ M.carrier)
  have := M.isFiniteAbelian
  have : IsLocallyFinite ℂ (Monoidal.Transported e) :=
    (inferInstance : IsLocallyFinite ℂ M.carrier)
  let c := c₁.push (Monoidal.equivalenceTransported e).functor
  have i : c.realize ≅ L :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight c₁.realize.asEquivalence.unitIso.symm L ≪≫ L.leftUnitor
  refine ⟨Monoidal.Transported e, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, this, hM, c.toLoopComparisons (E.part_complete.2 _),
      show E.PreservesScalarMultiples c.realize from ?_⟩
  intro z g h η θ hm
  rw [← NatIso.naturality_1 i.symm η, ← NatIso.naturality_1 i.symm θ, hLl z η θ hm,
    Linear.smul_comp, Linear.comp_smul]
  rfl

end FusEmbedding

end HigherFusion

end
