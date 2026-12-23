import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.CellPresentation
import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.CompletionArrow
import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.Presented
import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.SubCells
import Canon.Lemmas.PrTensor.Proofs.StrictModel.Morita

/-!
# `RigidBrTens` over `BrTens`

The completions of the cp-rigid strings and of all strings of Morita grids are presented as
`RigidBrTens` and as `BrTens`. The inclusion of the cp-rigid strings induces a map between them that
carries labels to labels and their composites to each other, over every field.

## Main results

* `BraidedDualizability.BrTensModel.CellData4.exists_carriesComposites`: the map for any
  sub-4-category cut out of the diagram of strings.
* `BraidedDualizability.BrTensModel.exists_carriesComposites_of_isRigidBrTens`: the map for
  `RigidBrTens`.
-/

universe u

open CategoryTheory HigherCat PrTensor

namespace BraidedDualizability.BrTensModel

open GridDiagram HigherCat.Bridge

variable {k : Type u} [Field k] {G : GridDiagram.{u + 1}} {S : SubBrTens k}
  {P : DiagramProperty G}

/-- The replaced grids of a Segal diagram of strings have symmetric monoidal completions. -/
theorem GridDiagram.IsSegalGrid.isSegalGamma (hG : G.IsSegalGrid) :
    IsSegalGamma (ofGammaSpace G.replacedGrids) :=
  ⟨hG.isSegalClassified.isNUpleSegal_upleSpace, hG.isSegalClassified.kanComplex_upleSpace,
    hG.isSegalClassified.isWeakEquivalence_piLift_upleSpace⟩

/-- Labels of a sub-4-category that a map carries to those of the Morita category are presentations,
with the same map. -/
theorem exists_presentation_of_carriesComposites
    {A' A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (hM : IsMoritaPr k 2 A)
    (hA' : IsSymmetricMonoidalComplete A') (hA : IsSymmetricMonoidalComplete A)
    {L' : BrTensLabels S A'} {L : BrTensLabels (⊤ : SubBrTens k) A} {F : A' ⟶ A}
    {h : L'.IsCarried L F} (hc : CarriesComposites h) :
    ∃ (A' A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4) (F : A' ⟶ A)
      (P' : BrTensPresentation S A') (P : BrTensPresentation (⊤ : SubBrTens k) A),
      IsSymmetricMonoidalComplete A' ∧ IsSymmetricMonoidalComplete A ∧
        ∃ hF : P'.toBrTensLabels.IsCarried P.toBrTensLabels F, CarriesComposites hF :=
  ⟨A', A, F, L'.presentation (isPartOfBrTens_iff.2 ⟨A, A', L, L', F, hM, h, .refl A'⟩),
    L.presentation (isPartOfBrTens_iff.2 ⟨A, A, L, L, 𝟙 A, hM, L.isCarried_id, .refl A⟩), hA', hA,
    h, hc⟩

/-- Cell data of `BrTens` that restrict to a sub-4-category give presented completions and a map
that carries labels to labels and their composites to each other, if the completions of the diagram
are the Morita category of algebras with two multiplications. -/
theorem CellData4.exists_carriesComposites (d : CellData4 (⊤ : SubBrTens k) G)
    (hS : d.labels.IsCutBy S P) (hP : P.IsGridLocal) (hG : G.IsSegalGrid)
    (hB : G.HasBoundaryLifts)
    (hM : ∀ {A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
      (i : ofGammaSpace G.replacedGrids ⋙ underlyingSegal 4 ⟶ A), (∀ m, IsCompletion (i.app m)) →
        IsSymmetricMonoidalComplete A → IsMoritaPr k 2 A) :
    ∃ (A' A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4) (F : A' ⟶ A)
      (P' : BrTensPresentation S A') (P : BrTensPresentation (⊤ : SubBrTens k) A),
      IsSymmetricMonoidalComplete A' ∧ IsSymmetricMonoidalComplete A ∧
        ∃ hF : P'.toBrTensLabels.IsCarried P.toBrTensLabels F, CarriesComposites hF := by
  have hG' := hP.isSegalGrid hG
  obtain ⟨A', A, i', i, F, hi', hi, hA', hA, hF⟩ := exists_completion_map_underlyingSegal
    (ofGammaMap (replacedGridsMap P.subι)) hG'.isSegalGamma hG.isSegalGamma
  have hc := (CellLabels4.liesOver_restrict hS).carriesComposites_labels hF
    (CellLabels4.isExhaustive_map_constantPointMap hG' (hP.hasBoundaryLifts hB)
      (CellLabels4.isExhaustive_restrict hS hP d.exhaustive))
    hG'.isSegalClassified.isInjectivelyFibrant_replacedGrids hi' hA'
    ((d.products.restrict hS hP).cells.map (constantPointMap P.sub))
    ((d.products.restrict hS hP).isUnitObj_vect_label hG' i' hA')
    (CellLabels4.isExhaustive_map_constantPointMap hG hB d.exhaustive)
    hG.isSegalClassified.isInjectivelyFibrant_replacedGrids hi hA
    (d.products.cells.map G.constantPointMap) (d.products.isUnitObj_vect_label hG i hA)
    (d.composites.liesOver_restrict hS hP)
  exact exists_presentation_of_carriesComposites (hM i hi hA) hA' hA hc

/-- **`RigidBrTens` maps to `BrTens`**: over every field there are symmetric monoidal complete
4-fold Segal spaces presented as `RigidBrTens` and as `BrTens`, and a map from the first to the
second that carries labels to labels and their composites to each other. -/
theorem exists_carriesComposites_of_isRigidBrTens (hS : S.IsRigidBrTens) :
    ∃ (A' A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4) (F : A' ⟶ A)
      (P' : BrTensPresentation S A') (P : BrTensPresentation (⊤ : SubBrTens k) A),
      IsSymmetricMonoidalComplete A' ∧ IsSymmetricMonoidalComplete A ∧
        ∃ hF : P'.toBrTensLabels.IsCarried P.toBrTensLabels F, CarriesComposites hF :=
  CellData4.exists_carriesComposites (G := (moritaGridCondition k).stringDiagram) (topCellData k)
    (isCutBy_topLabels_of_isRigidBrTens hS)
    (GridCondition.isGridLocal_cpRigidProperty fun h ↦ h.1) moritaGridCondition.isSegalGrid
    (moritaGridCondition.hasBoundaryLifts k) (isMoritaPr_of_isCompletion (k := k))

end BraidedDualizability.BrTensModel
