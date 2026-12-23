/-
A theory with a path to a restricted theory, as a natural map with a path of its image.
-/
import Canon.CobordismLow.Structured.Proofs.Mapping.FrameOrbits
import Canon.FusionFieldTheory.Proofs.Components.StrictHom
import Canon.Lemmas.HigherCat.Proofs.SourceFibres
import Canon.Lemmas.HigherCat.Strictification

/-!
# The witness of a theory and a path

Theories are natural maps on their bordisms, naturally in the targets.  A path from the image of
a theory to the restriction of a theory of other bordisms so gives a natural map with a path of
its image.

## Main definitions

* `FusionFieldTheory.CircleValue.theoryModel`: theories as natural maps on their bordisms.
* `FusionFieldTheory.CircleValue.pathWitness`: **the map with its path.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open CobordismLow (cellDiagram)
open CobordismLow.Local (Index model)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {A A' C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- Theories as natural maps on their bordisms. -/
def theoryModel (A C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    coherentNat (Functor.uncurry.obj A ⊗ cellDiagram (op (zeroIndex 2)))
        (Functor.uncurry.obj C) ⟶
        Canon.mapSpace (Functor.uncurry.obj A) (model C) :=
  coherentNat.precomp (symmMonoidalFun.pointCell A) _ ≫
    (Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom

/-- Theories as natural maps commute with maps of targets. -/
theorem theoryModel_postcomp (Ψ : C ⟶ C') :
    coherentNat.postcomp (Functor.uncurry.obj A ⊗ cellDiagram (op (zeroIndex 2)))
        (Functor.uncurry.map Ψ) ≫
        theoryModel A C' =
      theoryModel A C ≫ Canon.mapSpace.postcomp _
        (Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ)) := by
  rw [theoryModel, theoryModel, Category.assoc, ← Bridge.postcomp_coherentNatIso,
    ← Category.assoc, ← Category.assoc]
  rfl

/-- At a theory this is its natural map. -/
theorem theoryModel_app (T : coherentNat (Functor.uncurry.obj A ⊗ cellDiagram (op (zeroIndex 2)))
    (Functor.uncurry.obj C) _⦋0⦌) :
    (theoryModel A C).app (op ⦋0⦌) T =
      Canon.mapSpace.ofHom (symmMonoidalFun.pointCell A ≫ strictHom T) :=
  (ofHom_strictHom _).symm.trans
    (congrArg Canon.mapSpace.ofHom (strictHom_precomp (symmMonoidalFun.pointCell A) T))

/-- The natural map of a restricted theory is that of the theory along the restriction. -/
theorem pointCell_strictHom_precomp (ι : A ⟶ A')
    (S : coherentNat (Functor.uncurry.obj A' ⊗ cellDiagram (op (zeroIndex 2)))
        (Functor.uncurry.obj C) _⦋0⦌) :
    symmMonoidalFun.pointCell A ≫
        strictHom ((coherentNat.precomp (Functor.uncurry.map ι ▷ cellDiagram (op (zeroIndex 2)))
            _).app (op ⦋0⦌) S) =
      Functor.uncurry.map ι ≫ symmMonoidalFun.pointCell A' ≫ strictHom S := by
  rw [strictHom_precomp, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ strictHom S) ?_
  exact NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _
    fun p ↦ rfl)

variable (Ψ : C ⟶ C') (ι : A ⟶ A')
  (T : coherentNat (Functor.uncurry.obj A ⊗ cellDiagram (op (zeroIndex 2))) (Functor.uncurry.obj
      C) _⦋0⦌)
  (S : coherentNat (Functor.uncurry.obj A' ⊗ cellDiagram (op (zeroIndex 2))) (Functor.uncurry.obj
      C') _⦋0⦌)
  (P : SSet.Edge ((coherentNat.postcomp _ (Functor.uncurry.map Ψ)).app (op ⦋0⦌) T)
    ((coherentNat.precomp (Functor.uncurry.map ι ▷ cellDiagram (op (zeroIndex 2))) _).app
        (op ⦋0⦌)
        S))

/-- **A theory with its path** to a restricted theory, as a map with a path of its image. -/
def pathWitness : (Δ[0] : SSet.{0}) ⟶
    sourceFibre (Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ))
      (Functor.uncurry.map ι ≫ symmMonoidalFun.pointCell A' ≫ strictHom S) :=
  hoPullback.mk (SSet.const (Canon.mapSpace.ofHom (symmMonoidalFun.pointCell A ≫ strictHom T)))
    (𝟙 _) (pathSpace.ofHom (SSet.yonedaEquiv.symm P.edge ≫ theoryModel A C'))
    (by
      rw [pathSpace.ofHom_ev, SSet.const_comp, SSet.const_comp]
      refine congrArg SSet.const ?_
      rw [NatTrans.comp_app_apply, SSet.Edge.yonedaEquiv_symm_app_zero, ← theoryModel_app]
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app
        (theoryModel_postcomp (A := A) Ψ) (op ⦋0⦌)) T
      simp only [NatTrans.comp_app_apply] at e
      exact e.symm)
    (by
      rw [Category.id_comp, pathSpace.ofHom_ev, SSet.const_comp]
      refine congrArg SSet.const ?_
      rw [NatTrans.comp_app_apply, SSet.Edge.yonedaEquiv_symm_app_one, theoryModel_app,
        pointCell_strictHom_precomp])

end FusionFieldTheory.CircleValue

end
