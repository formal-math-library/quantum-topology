/-
The endomorphisms of a 1-morphism whose value is the regular module.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.ArrowCells
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.Existence
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.RegularArrowModel
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.EndTransport
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.RegularReading
import Canon.HigherFusion.GappedBoundary.LoopValues
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowBetweenEnds
import Canon.Lemmas.FurtherNotions.EndAlgebra.Category

/-!
# The endomorphisms of a 1-morphism with regular value

A 1-morphism of the fully dualizable part whose image is the regular module of a multifusion
category `Φ` has `Φ` as its category of endomorphisms, composition being the tensor product and
multiples by scalars being multiples.

* `HigherFusion.FusEmbedding.isEndCategory_of_isArrowValue_regular`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  TensorCat
open TensorCat.TCPresentation (homSpaceArrow)
open FusionFieldTheory FusionFieldTheory.Dualizable CobordismProgram CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- Linear comparisons at a 1-morphism of finite tensor categories make their category the
category of endomorphisms of the image in the part of every model 1-morphism over it. -/
theorem isEndCategory_incl {B : Type*} [Category B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B]
    {x y : (E.model.obj (1 : ℕ)).Obj}
    (f : ((E.model.obj (1 : ℕ)).homSpace x y).Obj)
    (c : EndComparisons ((E.tc.obj (1 : ℕ)).homSpace
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x)
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y))
      (objMap (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x y) f) B)
    (hc : IsLinearFor (fun z {_ _} η θ => IsMultipleBy (fun {_} φ =>
      IsUnitMultiple φ (vectScalar E.pres 1) (vectScalar E.pres z)) η θ) c.realize) :
    E.IsEndCategory B (objMap (homSpaceMap (E.incl.app (1 : ℕ)) x y) f) := by
  have h₁ : (hoCat.map (homSpaceMapOfEq (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
      x y) (rfl : objMap _ f = _) (rfl : objMap _ f = _))).IsEquivalence :=
    E.isEquivalence_twoHomImage_tc (f := f) (f' := f)
  have h₂ : (hoCat.map (homSpaceMapOfEq (homSpaceMap (E.incl.app (1 : ℕ)) x y)
      (rfl : objMap _ f = _) (rfl : objMap _ f = _))).IsEquivalence :=
    E.isEquivalence_twoHomImage_incl (f := f) (f' := f)
  obtain ⟨c', ⟨i⟩⟩ := exists_endComparisons_map
    (isCompleteNFoldSegal_homSpace (E.model_complete.2 (1 : ℕ)) x y)
    (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) _ _)
    (homSpaceMap (E.incl.app (1 : ℕ)) x y) rfl
    (c.pullback (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x y) rfl)
  dsimp only [EndComparisons.pullback] at i
  exact (FurtherNotions.EndAlgebra.isEndCategory_iff E).2
    ⟨c', E.preservesScalarMultiples_of_model_image c'.realize c.realize hc i⟩

/-- **A 1-morphism with regular value has the category as endomorphisms.** -/
theorem isEndCategory_of_isArrowValue_regular {Φ : FinTensorCat.{0, 0, 1} ℂ}
    [IsMultifusion ℂ Φ.carrier] {a b : (E.part.obj (1 : ℕ)).Obj}
    (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj)
    (h : E.IsArrowValue (regularFromVect Φ) (objMap (homSpaceArrow _ _ _)
      (objMap (homSpaceMap (E.partι.app (1 : ℕ)) a b) f))) :
    E.IsEndCategory Φ.carrier f := by
  obtain ⟨a₀, ha, haf⟩ := h
  obtain ⟨x, y, f₀, rfl⟩ := exists_homSpaceArrow_eq (E.model.obj (1 : ℕ)) a₀
  let τ := (E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)
  let j := E.incl.app (1 : ℕ)
  obtain ⟨c, hc⟩ := exists_regularReading E.pres (E := Φ)
  have eτ : SSet.π₀.mk (objMap (homSpaceArrow _ _ _) (objMap (homSpaceMap τ x y) f₀)) =
      SSet.π₀.mk (objMap (homSpaceArrow _ _ _) (E.pres.one (vectRegular Φ))) :=
    (congrArg SSet.π₀.mk (congrArg (fun t => objMap t f₀)
      (BraidedDualizability.Reading.homSpaceMap_comp_homSpaceArrow τ x y))).trans
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_firstArrows E.pres.complete) _ _).1 ha)
  obtain ⟨c₁, hc₁⟩ := exists_linear_endComparisons E.pres.monoidal
    (fun z {_} φ => IsUnitMultiple φ (vectScalar E.pres 1) (vectScalar E.pres z)) eτ c
    (fun z g h η θ H => by obtain ⟨a, φ, hφ, hm⟩ := H; exact hc hφ hm)
  obtain ⟨c₂, hc₂⟩ := (FurtherNotions.EndAlgebra.isEndCategory_iff E).1 (E.isEndCategory_incl f₀ c₁ hc₁)
  have : SSet.KanComplex ((C.obj (1 : ℕ)).obj (op (arrowIndex 2))) :=
    (E.isPart.1.2 (1 : ℕ)).2.1 (arrowIndex 2)
  have ef : SSet.π₀.mk (objMap (homSpaceArrow _ a b) f) =
      SSet.π₀.mk (objMap (homSpaceArrow _ _ _) (objMap (homSpaceMap j x y) f₀)) := by
    refine injective_mapπ₀_of_componentInclusion
      (isComponentInclusion_of_isFullyDualizablePart E.isPart (1 : ℕ) (op (arrowIndex 2))) ?_
    refine Eq.trans ?_ (congrArg (SSet.mapπ₀ ((E.partι.app (1 : ℕ)).app (op (arrowIndex 2))))
      (congrArg SSet.π₀.mk (congrArg (fun t => objMap t f₀)
        (BraidedDualizability.Reading.homSpaceMap_comp_homSpaceArrow j x y)))).symm
    exact (congrArg SSet.π₀.mk (congrArg (fun t => objMap t f)
      (BraidedDualizability.Reading.homSpaceMap_comp_homSpaceArrow (E.partι.app (1 : ℕ)) a b))).symm.trans
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal
        (isCompleteNFoldSegal_firstArrows (E.isPart.1.2 (1 : ℕ))) _ _).1 haf).symm
  exact (FurtherNotions.EndAlgebra.isEndCategory_iff E).2
    (exists_linear_endComparisons E.part_complete (fun z {_} φ => E.IsUnitScalar z φ) ef c₂ hc₂)

end HigherFusion.FusEmbedding

end
