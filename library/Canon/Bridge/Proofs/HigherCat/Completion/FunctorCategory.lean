import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CompletionInvariance
import Canon.CobordismLow.Powers.Proofs.Cell

/-!
# Completion does not change the functor category

Restriction along a map of `Γ`-objects that is, value by value, a levelwise weak equivalence
followed by a completion is a weak equivalence of symmetric monoidal functor categories into a
symmetric monoidal complete `n`-fold Segal space, at every multi-index: the product with a walking
cell keeps the map stably local at every value.

## Main results

* `HigherCat.Bridge.isWeakEquivalence_precomp_whiskerRight_cell`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open Canon (mapSpace)
open Canon.MultiSimplicialSpace (IsStablyLocal isStablyLocal_of_iso)
open CobordismLow.Powers (Diagram indexEquivalence cellDiagram cellShape)

namespace HigherCat.Bridge

variable {n : ℕ} {A B P C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- The product of a diagram with a walking cell, on the pointed form of the index category. -/
noncomputable def uncurryTensorCellIso (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (k : Fin n → SimplexCategory) :
    Functor.uncurry.obj A ⊗ cellDiagram k ≅ (indexEquivalence n).functor ⋙
      (toGammaSpace A ⊗ Canon.GammaSpace.constantLevels (cellShape k)) :=
  NatIso.ofComponents
    (fun d => (CobordismLow.Powers.uncurryToGammaSpaceIso A).app d ⊗ᵢ Iso.refl _)
    fun {d d'} u => by
      refine (tensorHom_comp_tensorHom _ _ _ _).trans
        (Eq.trans ?_ (tensorHom_comp_tensorHom _ _ _ _).symm)
      exact congrArg₂ (· ⊗ₘ ·) ((CobordismLow.Powers.uncurryToGammaSpaceIso A).hom.naturality u)
        ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- Restriction along the product with a walking cell of a map of `Γ`-objects that is, value by
value, a levelwise weak equivalence followed by a completion is a weak equivalence of coherent
transformations into a symmetric monoidal complete `n`-fold Segal space. -/
theorem isWeakEquivalence_precomp_whiskerRight_cell (j : A ⟶ P) (i : P ⟶ B)
    (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K)) (hi : ∀ m, IsCompletion (i.app m))
    (hC : IsSymmetricMonoidalComplete C) (k : Fin n → SimplexCategory) :
    IsWeakEquivalence (coherentNat.precomp (Functor.uncurry.map (j ≫ i) ▷ cellDiagram k)
      (Functor.uncurry.obj C)) := by
  obtain ⟨Z, β, hZ, hZ', hβ⟩ := CobordismLow.Powers.exists_fibrant_model hC
  refine CobordismLow.Powers.isWeakEquivalence_coherentNat_precomp_of_model hC hZ' hβ ?_
  have hloc : ∀ m, IsStablyLocal ((Functor.curry.map
      (toGammaSpaceMap (j ≫ i) ▷ Canon.GammaSpace.constantLevels (cellShape k))).app
        (Canon.SegalGamma.mk m)) := fun m => by
    have key : (Functor.curry.map (toGammaSpaceMap (j ≫ i))).app (Canon.SegalGamma.mk m) =
        (toGammaSpaceLevel A m).hom ≫ (j.app m ≫ i.app m) ≫ (toGammaSpaceLevel B m).inv :=
      NatTrans.ext (funext fun _ => ((Category.id_comp _).trans (Category.comp_id _)).symm)
    have h : IsStablyLocal ((Functor.curry.map (toGammaSpaceMap (j ≫ i))).app
        (Canon.SegalGamma.mk m)) := by
      rw [key]
      exact (isStablyLocal_of_iso (toGammaSpaceLevel A m)).comp
        ((CobordismGeneral.Models.isStablyLocal_of_isCompletion (hj m) (hi m)).comp
          (isStablyLocal_of_iso (toGammaSpaceLevel B m).symm))
    exact h.whiskerRight (cellShape k)
  have hW := Canon.GammaSpace.isWeakEquivalence_precomp_of_isStablyLocal hloc hZ.isComplete hZ'
  exact CobordismGeneral.Models.isWeakEquivalence_precomp_whiskerLeft_conj
    (indexEquivalence n).functor (uncurryTensorCellIso A k) (uncurryTensorCellIso B k) hW
    (f := Functor.uncurry.map (j ≫ i) ▷ cellDiagram k) fun d => by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rfl
      · rfl

end HigherCat.Bridge
