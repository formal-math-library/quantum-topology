/-
The squares of the levels at a unit over closed edges.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LevelsReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.UnitEdges

/-!
# The squares of the levels at a unit

Over the edges of the levels with both ends pinned at the units the squares at a unit read, at
the first chain, the rows of the edge with both ends pinned, and are degenerate at the last chain.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.levelsSquare`, `levelsRowValue`: the squares and the rows.
* `FusionFieldTheory.CosliceTwo.sameClass_levelsSquare_start`: **the corners forget.**
* `FusionFieldTheory.CosliceTwo.sameClass_levelsSquare_finish`: the last chain.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd toUnit)
open FusionFieldTheory.Codiagonal (pairIndex pairHom)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ}
  {ρ : rowsValue Z m ⦋0⦌ ⦋0⦌ ⟶ stepCells Z m ⦋0⦌}
  {Q : rowsValue Z m ⦋0⦌ ⦋1⦌ ⟶ Canon.pathDiagram (stepCells Z m ⦋0⦌)}
  (hQ : ∀ e, Q ≫ Canon.pathDiagram.eval _ e = verEndRows Z m e ≫ ρ)
  {v : chainsTimes (resolvedValue Z (levelEval m ⦋0⦌ ⦋1⦌)) ⟶ unitResolved Z m}
  (hv' : v ≫ unitTail Z m = snd _ _ ≫ resolvedImage _ ≫ verEndRows Z m 0 ≫ ρ)
  {τ : resolved (unitTail Z m) ⟶ unitResolved Z m}
  (hτ' : τ ≫ unitTail Z m = resolvedImage _)
  {σ : rowsValue Z m ⦋1⦌ ⦋0⦌ ⟶ resolved (stepEnds Z m)}
  (hσ' : σ ≫ resolvedImage _ = lift (horEndRows Z m 0 ≫ ρ) (horEndRows Z m 1 ≫ ρ))
  {τ₀ : resolved (resolvedImage (stepEnds Z m)) ⟶ resolved (stepEnds Z m)}
  (hτ₀' : τ₀ ≫ resolvedImage (stepEnds Z m) = resolvedImage _)

variable (τ) in
/-- The squares of the edges of the levels, with strict end at the end of the edge. -/
def levelsSquare : chainsTimes (levelsAt Z m ⦋1⦌) ⟶ unitResolved Z m :=
  chainsInto ◁ levelsReading Z m ⦋1⦌ ≫ totalSquare hQ hv' τ

include hτ' in
/-- The strict end of the squares. -/
theorem levelsSquare_tail :
    levelsSquare hQ hv' τ ≫ unitTail Z m = snd _ _ ≫ levelsEnd Z m 1 ≫ objectTail ρ := by
  rw [levelsSquare, Category.assoc, totalSquare_tail hQ hv' τ hτ', ← Category.assoc
    (chainsInto ◁ _), CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc,
    levelsReading_finishRows]

variable (τ₀) in
/-- The rows of the edges of the levels, read with ends at those of the edge. -/
def levelsRowValue : levelsAt Z m ⦋1⦌ ⟶ resolved (stepEnds Z m) :=
  levelsReading Z m ⦋1⦌ ≫ resolvedImage _ ≫ totalRowValue hQ hσ' τ₀

include hτ₀' in
/-- Their ends. -/
theorem levelsRowValue_image :
    levelsRowValue hQ hσ' τ₀ ≫ resolvedImage _ =
      lift (levelsEnd Z m 0 ≫ objectTail ρ) (levelsEnd Z m 1 ≫ objectTail ρ) := by
  rw [levelsRowValue, Category.assoc, Category.assoc, totalRowValue_image hQ hσ' τ₀ hτ₀',
    levelsReading_ends]

/-- A square of the levels at a constant chain. -/
theorem atChain_levelsSquare (e : Fin 2) :
    atChain e _ ≫ levelsSquare hQ hv' τ =
      levelsReading Z m ⦋1⦌ ≫ atChain e _ ≫ totalSquare hQ hv' τ := by
  rw [levelsSquare, ← Category.assoc, atChain_naturality, Category.assoc]

variable (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)
  (hρ : toRowsValue Z m ⦋0⦌ ⦋0⦌ ≫ ρ = pointTail Z m)
  {φ : resolvedValue Z (levelEval m ⦋0⦌ ⦋0⦌) ⟶ unitResolved Z m}
  (hφ : toResolvedValue Z m ⦋0⦌ ⦋0⦌ ≫ φ = unitPointCell Z m)
  (hφ' : φ ≫ unitTail Z m = resolvedImage _ ≫ ρ)
  (hv : chainsInto ◁ toResolvedValue Z m ⦋0⦌ ⦋1⦌ ≫ v = unitSquareCell Z m)
  (hτ : resolve (unitTail Z m) ≫ τ = 𝟙 _)
  {K : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {k : K ⟶ stepCells Z m ⦋0⦌}
  (hK : Canon.IsInjectivelyFibrant K)
  {j₀ : stepCells Z 0 ⦋0⦌ ⟶ K} (hj : j₀ ≫ k = stepsUnit Z m ⦋0⦌)
  {O₀ : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {l : O₀ ⟶ levelsAt Z m ⦋0⦌} {κ : O₀ ⟶ K}
  (hκ : κ ≫ k = l ≫ objectTail ρ) (hO : ∀ q, SSet.KanComplex ((levelsAt Z m ⦋0⦌).obj q))
  (hO₀ : ∀ q, SSet.KanComplex (O₀.obj q))
  (c₀ : 𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ⟶ K)
  (hpoint : SameClass (unitPointPins l (objectTail ρ) κ (objectReading Z m ≫ φ)
      (by rw [Category.assoc, hφ']) hκ ≫ pinStart Z m hj)
    (toUnit O₀ ≫ c₀ ≫ degeneratePins k))

include hZ hZ' hφ hv hτ hK hO hO₀ hpoint in
/-- **At the last chain the squares are degenerate.** -/
theorem sameClass_levelsSquare_finish
    (hQ' : toRowsValue Z m ⦋0⦌ ⦋1⦌ ≫ Q =
      rowsVertex Z m (p := sidePlace ⦋1⦌) (Codiagonal.rowCollapse.app (sidePlace ⦋0⦌)) ≫
        constPaths _) :
    SameClass
      (atChain 1 _ ≫ closedEdgeSquare hj (levelsEnd Z m 0) (levelsEnd Z m 1) hκ
        (levelsSquare_tail hQ hv' hτ'))
      (toUnit (closedPoints (levelsEnd Z m 0) (levelsEnd Z m 1) l) ≫ c₀ ≫ degeneratePins k) := by
  refine sameClass_closedEdgeSquare_finish hj _ _ hκ _
    (p := objectReading Z m ≫ φ) (by rw [Category.assoc, hφ']) hO hO₀ hZ' hK c₀ hpoint ?_
  have h := (sameOver_totalSquare_finish hQ hv' τ hZ hZ' hφ hφ' hv hτ hτ' hK hQ' (k := k)).precomp
    (levelsReading Z m ⦋1⦌) (levelsReading_finishRows ρ)
  rw [← Category.assoc (levelsReading Z m ⦋1⦌) (resolvedValueMap _ _), ← levelsReading_finish,
    Category.assoc] at h
  rwa [atChain_levelsSquare]

include hZ hZ' hρ hφ hv hτ hK hO hO₀ hpoint in
/-- **The corners forget**: at the first chain the squares are the rows, both ends pinned. -/
theorem sameClass_levelsSquare_start (hc : ∀ q, IsWeakEquivalence (toUnit (K.obj q)))
    (hσ : toRowsValue Z m ⦋1⦌ ⦋0⦌ ≫ σ = edgeRowValue Z m ≫ resolve (stepEnds Z m))
    (hτ₀ : resolve (resolvedImage (stepEnds Z m)) ≫ τ₀ = 𝟙 _) :
    SameClass
      (atChain 0 _ ≫ closedEdgeSquare hj (levelsEnd Z m 0) (levelsEnd Z m 1) hκ
        (levelsSquare_tail hQ hv' hτ'))
      (closedEdgePins (levelsEnd Z m 0) (levelsEnd Z m 1) hκ ≫
        overPins (resolvedImage (stepEnds Z m)) (k ⊗ₘ k) (levelsRowValue hQ hσ' τ₀)
          (levelsRowValue_image hQ hσ' hτ₀')) := by
  obtain ⟨T, hT, h₀, h₁, h₂⟩ := exists_totalFaces hQ hv' τ hσ' τ₀ hZ hZ' hρ hφ hφ' hv hτ hτ' hσ
    hτ₀ hτ₀' hK (k := k)
  refine sameClass_closedEdgeSquare_start hj _ _ hκ _ (p := objectReading Z m ≫ φ)
    (by rw [Category.assoc, hφ']) hO hO₀ hZ' hK c₀ hpoint hZ hc
    (T := levelsReading Z m ⦋1⦌ ≫ T) ?_ _ ?_ ?_ ?_
  · rw [Category.assoc, hT, levelsReading_ends]
  · have h := h₀.precomp (levelsReading Z m ⦋1⦌) (levelsReading_startRows ρ)
    rw [← Category.assoc (levelsReading Z m ⦋1⦌) (resolvedValueMap _ _), ← levelsReading_start,
      Category.assoc] at h
    rwa [Category.assoc]
  · rw [atChain_levelsSquare, Category.assoc]
    exact h₁.precomp (levelsReading Z m ⦋1⦌) (levelsReading_finishRows ρ)
  · rw [Category.assoc]
    exact h₂.precomp (levelsReading Z m ⦋1⦌) (levelsReading_ends ρ)

end FusionFieldTheory.CosliceTwo
