/-
The squares of the closed edges of the levels at a unit are the rows of the base.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubReadings
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.UnitPins

/-!
# The squares at the first chain in the base

At the label one the points at the units come from the label zero, so the squares of the closed
edges of the levels at the first chain are the rows of the edges with both ends pinned, and a
value of arrows which agrees with them there is the reading of the base after the projection.

## Main results

* `FusionFieldTheory.CosliceTwo.sameClass_levelsPointPins`: the points at the units.
* `FusionFieldTheory.CosliceTwo.sameClass_baseReading_of_squares`: **the corners forget to the
  base.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd toUnit)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)
  {ρ₀ : rowsValue Z 0 ⦋0⦌ ⦋0⦌ ⟶ stepCells Z 0 ⦋0⦌}
  {φ₀ : resolvedValue Z (levelEval 0 ⦋0⦌ ⦋0⦌) ⟶ unitResolved Z 0}
  (hφ₀' : φ₀ ≫ unitTail Z 0 = resolvedImage _ ≫ ρ₀)
  {ρ : rowsValue Z 1 ⦋0⦌ ⦋0⦌ ⟶ stepCells Z 1 ⦋0⦌}
  {φ : resolvedValue Z (levelEval 1 ⦋0⦌ ⦋0⦌) ⟶ unitResolved Z 1}
  (hφ' : φ ≫ unitTail Z 1 = resolvedImage _ ≫ ρ)
  (hφl : familyLabel (levels Z) ⦋0⦌ ≫ objectReading Z 1 ≫ φ =
    (objectReading Z 0 ≫ φ₀) ≫ unitResolvedLabel Z 1)
  {K : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {k : K ⟶ stepCells Z 1 ⦋0⦌}
  {j₀ : stepCells Z 0 ⦋0⦌ ⟶ K} (hj : j₀ ≫ k = stepsUnit Z 1 ⦋0⦌)
  (hlabel : familyLabel (baseLevels Z) ⦋0⦌ ≫ baseTail ρ = baseTail ρ₀ ≫ stepsUnit Z 1 ⦋0⦌)
  (u : 𝟙_ ((Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ⟶ stepCells Z 0 ⦋0⦌)

include hZ hZ' in
/-- The levels of one length at a label are Kan complexes. -/
theorem kanComplex_levelsAt (m : ℕ) (n : SimplexCategory) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((levelsAt Z m n).obj q) :=
  have h : ∀ {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}, CobordismLow.Local.IsTarget C →
      SSet.KanComplex ((C.obj (m : SegalGamma)).obj q) := fun {_} hC ↦ hC.kan ((m : SegalGamma), q)
  h (isTarget_levels hZ hZ' (op n))

include hZ hZ' hφ₀' hφl in
/-- **The points of the levels at the units are degenerate with their pins.** -/
theorem sameClass_levelsPointPins :
    SameClass (unitPointPins (familyLabel (levels Z) ⦋0⦌) (objectTail ρ) (objectTail ρ₀ ≫ j₀)
        (objectReading Z 1 ≫ φ) (by rw [Category.assoc, hφ']) (levelsPins_spec hj hlabel) ≫
          pinStart Z 1 hj)
      (toUnit (levelsAt Z 0 ⦋0⦌) ≫ (u ≫ j₀) ≫ degeneratePins k) := by
  have hp : (objectReading Z 1 ≫ φ) ≫ unitTail Z 1 = objectTail ρ := by
    rw [Category.assoc, hφ']
  have e : (objectReading Z 0 ≫ φ₀) ≫ unitTail Z 0 ≫ j₀ = objectTail ρ₀ ≫ j₀ := by
    rw [Category.assoc, ← Category.assoc φ₀, hφ₀', objectTail]
    simp only [Category.assoc]
  have h := sameClass_unitPointPins hZ hZ' hj hp hφl u
  have key : ∀ (κ : levelsAt Z 0 ⦋0⦌ ⟶ K) (hκ : κ ≫ k = familyLabel (levels Z) ⦋0⦌ ≫ objectTail ρ),
      κ = (objectReading Z 0 ≫ φ₀) ≫ unitTail Z 0 ≫ j₀ →
      SameClass (unitPointPins (familyLabel (levels Z) ⦋0⦌) (objectTail ρ) κ
          (objectReading Z 1 ≫ φ) hp hκ ≫ pinStart Z 1 hj)
        (toUnit (levelsAt Z 0 ⦋0⦌) ≫ (u ≫ j₀) ≫ degeneratePins k) := by
    rintro κ hκ rfl
    exact h
  exact key _ _ e.symm

variable
  {Q : rowsValue Z 1 ⦋0⦌ ⦋1⦌ ⟶ Canon.pathDiagram (stepCells Z 1 ⦋0⦌)}
  (hQ : ∀ e, Q ≫ Canon.pathDiagram.eval _ e = verEndRows Z 1 e ≫ ρ)
  {v : chainsTimes (resolvedValue Z (levelEval 1 ⦋0⦌ ⦋1⦌)) ⟶ unitResolved Z 1}
  (hv' : v ≫ unitTail Z 1 = snd _ _ ≫ resolvedImage _ ≫ verEndRows Z 1 0 ≫ ρ)
  {τ : resolved (unitTail Z 1) ⟶ unitResolved Z 1}
  (hτ' : τ ≫ unitTail Z 1 = resolvedImage _)
  {σ : rowsValue Z 1 ⦋1⦌ ⦋0⦌ ⟶ resolved (stepEnds Z 1)}
  (hσ' : σ ≫ resolvedImage _ = lift (horEndRows Z 1 0 ≫ ρ) (horEndRows Z 1 1 ≫ ρ))
  {τ₀ : resolved (resolvedImage (stepEnds Z 1)) ⟶ resolved (stepEnds Z 1)}
  (hτ₀' : τ₀ ≫ resolvedImage (stepEnds Z 1) = resolvedImage _)
  (hρ : toRowsValue Z 1 ⦋0⦌ ⦋0⦌ ≫ ρ = pointTail Z 1)
  (hρ₀ : toRowsValue Z 0 ⦋0⦌ ⦋0⦌ ≫ ρ₀ = pointTail Z 0)
  (hφ : toResolvedValue Z 1 ⦋0⦌ ⦋0⦌ ≫ φ = unitPointCell Z 1)
  (hv : chainsInto ◁ toResolvedValue Z 1 ⦋0⦌ ⦋1⦌ ≫ v = unitSquareCell Z 1)
  (hτ : resolve (unitTail Z 1) ≫ τ = 𝟙 _)
  (hQ' : toRowsValue Z 1 ⦋0⦌ ⦋1⦌ ≫ Q =
    rowsVertex Z 1 (p := sidePlace ⦋1⦌) (Codiagonal.rowCollapse.app (sidePlace ⦋0⦌)) ≫
      constPaths _)
  (hσ : toRowsValue Z 1 ⦋1⦌ ⦋0⦌ ≫ σ = edgeRowValue Z 1 ≫ resolve (stepEnds Z 1))
  (hτ₀ : resolve (resolvedImage (stepEnds Z 1)) ≫ τ₀ = 𝟙 _)
  (hK : Canon.IsInjectivelyFibrant K) (hj₀ : ∀ q, IsWeakEquivalence (j₀.app q))
  (hc : ∀ q, IsWeakEquivalence (toUnit (K.obj q)))

include hZ hZ' hφ₀' hφ' hφl u hσ' hτ₀' hρ hρ₀ hφ hv hτ hQ' hσ hτ₀ hK hj₀ hc in
/-- **The corners forget to the base.** A value in the hub of arrows lying over the replaced
closed edges of the levels which agrees with the squares at a unit at the first chain is a reading
of the base family after the projection. -/
theorem sameClass_baseReading_of_squares {A : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (e : A ⟶ familyEdges (modelFamily (levels Z))) {x : A ⟶ hubCells Z 1}
    {G : familyEdges (modelFamily (levels Z)) ⟶ closedPins k}
    (hG : SameClass (familyEdgesMap (modelFamilyUnit (levels Z)) ≫ G)
      (atChain 0 _ ≫ closedEdgeSquare hj (levelsEnd Z 1 0) (levelsEnd Z 1 1)
        (levelsPins_spec hj hlabel) (levelsSquare_tail hQ hv' hτ')))
    (hx : SameClass (x ≫ hubPins hj) (e ≫ G))
    {g : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ hubCells Z 1}
    (hg : SameClass
      (baseClosedUnit Z ≫ familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z))) ≫ g)
      (baseClosedHub Z)) :
    SameClass x (e ≫ familyEdgesMap (modelFamilyMap (levelsBase Z)) ≫ g) :=
  sameClass_baseReading_of_corners hj hZ hZ' hQ hσ' hτ₀' hlabel hρ hρ₀ hQ' hσ hτ₀ hK hj₀ e
    (hG.trans (sameClass_levelsSquare_start hQ hv' hτ' hσ' hτ₀' hZ hZ' hρ hφ hφ' hv hτ hK hj
      (levelsPins_spec hj hlabel)
      (kanComplex_levelsAt hZ hZ' 1 ⦋0⦌) (kanComplex_levelsAt hZ hZ' 0 ⦋0⦌)
      (u ≫ j₀) (sameClass_levelsPointPins hZ hZ' hφ₀' hφ' hφl hj hlabel u) hc hσ hτ₀))
    hx hg

end FusionFieldTheory.CosliceTwo
