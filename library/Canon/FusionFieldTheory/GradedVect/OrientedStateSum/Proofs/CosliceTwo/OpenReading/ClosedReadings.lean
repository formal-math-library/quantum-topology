/-
The rows of the levels at a unit read through the base family.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedBases
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.SquareCells

/-!
# Closed edges read in the base family

A map out of the closed edges of the base family which reads those of the strict rows as their
cells reads the projection of the closed edges of the levels as their rows at the units.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.baseLevelsMap`: the strict bases in the base family.
* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_strictClosedUnit`: the closed strict rows.
* `FusionFieldTheory.CosliceTwo.sameClass_closedEdgePins_levelsBase`: **the comparison.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom colLevels lineFunctor)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- Maps of families compose on the closed edges. -/
theorem familyEdgesMap_trans {T T' T'' : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}
    (φ : T ⟶ T') (ψ : T' ⟶ T'') :
    familyEdgesMap (φ ≫ ψ) = familyEdgesMap φ ≫ familyEdgesMap ψ := by
  refine Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm
  refine hoPullbackFunctor.map_congr _ _ rfl ?_ ?_ <;> exact (tensorHom_comp_tensorHom _ _ _ _).symm

variable (Z : Canon.GammaSpace.{0} 3)

/-- The bases over the strict grids in the base family. -/
abbrev baseLevelsMap : baseLevels Z ⟶ baseFamily (firstTwo.obj Z) :=
  (flipFunctor _ _ _).map (byLength.map (baseEval Z)) ≫ baseRelabel (firstTwo.obj Z)

variable {Z} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ hZ' in
/-- **The closed strict rows are weakly equivalent to the closed edges of the strict bases.** -/
theorem isWeakEquivalence_strictClosedUnit (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((strictClosedUnit Z).app q) := by
  have hC := isTarget_rowsConstant hZ hZ' (colLevels.op.obj q)
  have hP := fun (r : ℕ) p ↦ kanComplex_placeRows r hZ hZ' p (colLevels.op.obj q)
  have hB : ∀ (r : ℕ) (n : SimplexCategory),
      SSet.KanComplex ((((baseLevels Z).obj (op n)).obj (r : SegalGamma)).obj q) := fun r n ↦
    Codiagonal.kanComplex_obj hC _
  have hw : ∀ (r : ℕ) (n : SimplexCategory), IsWeakEquivalence ((strictRowsUnit Z r n).app q) :=
    fun r n ↦ Codiagonal.isWeakEquivalence_baseUnit
      (isSymmetricMonoidal_rowCells (isTarget_gridPower hZ hZ' (colLevels.op.obj q))) _ _
  have : SSet.KanComplex ((colLevels.op ⋙ placeRows Z 1 (pairIndex ⦋1⦌ ⦋0⦌)).obj q) := hP 1 _
  have : SSet.KanComplex ((colLevels.op ⋙ placeRows Z 1 (pairIndex ⦋0⦌ ⦋0⦌)).obj q) := hP 1 _
  have : SSet.KanComplex ((colLevels.op ⋙ placeRows Z 0 (pairIndex ⦋0⦌ ⦋0⦌)).obj q) := hP 0 _
  have := hB 1 ⦋1⦌
  have := hB 1 ⦋0⦌
  have := hB 0 ⦋0⦌
  exact isWeakEquivalence_closedPointsMap _ _ _ (strictRowsUnit_rowCellEnd Z 1 0)
    (strictRowsUnit_rowCellEnd Z 1 1) (strictRowsUnit_rowLabel Z) q (hw 1 ⦋1⦌) (hw 1 ⦋0⦌) (hw 0 ⦋0⦌)

variable {ρ₀ : rowsValue Z 0 ⦋0⦌ ⦋0⦌ ⟶ stepCells Z 0 ⦋0⦌}
  {ρ : rowsValue Z 1 ⦋0⦌ ⦋0⦌ ⟶ stepCells Z 1 ⦋0⦌}
  {Q : rowsValue Z 1 ⦋0⦌ ⦋1⦌ ⟶ Canon.pathDiagram (stepCells Z 1 ⦋0⦌)}
  (hQ : ∀ e, Q ≫ Canon.pathDiagram.eval _ e = verEndRows Z 1 e ≫ ρ)
  {σ : rowsValue Z 1 ⦋1⦌ ⦋0⦌ ⟶ resolved (stepEnds Z 1)}
  (hσ' : σ ≫ resolvedImage _ = lift (horEndRows Z 1 0 ≫ ρ) (horEndRows Z 1 1 ≫ ρ))
  {τ₀ : resolved (resolvedImage (stepEnds Z 1)) ⟶ resolved (stepEnds Z 1)}
  (hτ₀' : τ₀ ≫ resolvedImage (stepEnds Z 1) = resolvedImage _)
  {K : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {k : K ⟶ stepCells Z 1 ⦋0⦌}
  (hK : Canon.IsInjectivelyFibrant K)
  {j₀ : stepCells Z 0 ⦋0⦌ ⟶ K} (hj : j₀ ≫ k = stepsUnit Z 1 ⦋0⦌)
  (hlabel : familyLabel (baseLevels Z) ⦋0⦌ ≫ baseTail ρ = baseTail ρ₀ ≫ stepsUnit Z 1 ⦋0⦌)
  (hρ : toRowsValue Z 1 ⦋0⦌ ⦋0⦌ ≫ ρ = pointTail Z 1)
  (hρ₀ : toRowsValue Z 0 ⦋0⦌ ⦋0⦌ ≫ ρ₀ = pointTail Z 0)
  (hQ' : toRowsValue Z 1 ⦋0⦌ ⦋1⦌ ≫ Q =
    rowsVertex Z 1 (p := sidePlace ⦋1⦌) (Codiagonal.rowCollapse.app (sidePlace ⦋0⦌)) ≫
      constPaths _)
  (hσ : toRowsValue Z 1 ⦋1⦌ ⦋0⦌ ≫ σ = edgeRowValue Z 1 ≫ resolve (stepEnds Z 1))
  (hτ₀ : resolve (resolvedImage (stepEnds Z 1)) ≫ τ₀ = 𝟙 _)

include hZ hZ' hK hρ hρ₀ hQ' hσ hτ₀ in
/-- **A reading of the closed edges of the base family reads the projection of the closed edges
of the levels as their rows at the units**, when it reads the strict rows as their cells. -/
theorem sameClass_closedEdgePins_levelsBase
    {g : familyEdges (baseFamily (firstTwo.obj Z)) ⟶ closedPins k}
    (hg : SameClass (strictClosedUnit Z ≫ familyEdgesMap (baseLevelsMap Z) ≫ g)
      (collapseRows Z ≫ rowPins hj (edgeRowValue_rowCellEnd hσ' hρ hσ))) :
    SameClass
      (closedEdgePins (levelsEnd Z 1 0) (levelsEnd Z 1 1) (levelsPins_spec hj hlabel) ≫
        overPins (resolvedImage (stepEnds Z 1)) (k ⊗ₘ k) (levelsRowValue hQ hσ' τ₀)
          (levelsRowValue_image hQ hσ' hτ₀'))
      (familyEdgesMap (levelsBase Z) ≫ g) := by
  have h : SameClass (basePins hQ hσ' hτ₀' hj hlabel) (familyEdgesMap (baseLevelsMap Z) ≫ g) :=
    sameClass_of_precomp (isInjectivelyFibrant_closedPins k hZ' hK)
      (fun q ↦ (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_strictClosedUnit hZ hZ' q))
      ((congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t))
        (strictClosedUnit_basePins hQ hσ' hτ₀' hj hlabel hρ hσ hρ₀ hQ' hτ₀)).trans hg.symm)
  rw [closedEdgePins_levelsRowValue hQ hσ' hτ₀' hj hlabel, levelsBase_eq Z, familyEdgesMap_trans,
    Category.assoc]
  exact Canon.mapSpace.π₀_mk_ofHom_comp_left (familyEdgesMap (toBase Z)) h

end FusionFieldTheory.CosliceTwo
