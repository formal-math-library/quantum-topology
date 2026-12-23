import Canon.Bridge.Proofs.Export.LinkHom.ThirdMoveRing
import Canon.Export.LinkHom.ThirdMoveMaps.Statements

/-!
# Maps of degree zero of third Reidemeister moves of the first configuration: proof
-/

open CategoryTheory BarNatan

namespace Export

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

/-- A third move of the first configuration has maps of degree zero.

Route: `exists_degreeZero_thirdMoveMaps_ring`.  Over the Gaussian integers the step is read by
`ClarkMorrisonWalker.hasMoveStepReading_r3` as the older move between relabellings, whose maps of
degree zero are those of the older theorem
`Canon.ClarkMorrisonWalker.exists_moveMap_three_of_isColouredAt`, the comparisons and colours it
asks for being those of `exists_isComparisonAt` and the left colourings of the diagrams.
Departure: the maps reach the ring `R` by a change of coefficients from the Gaussian integers
(`Export.isThirdMoveMap_baseChange`), and neither the parity of the heights nor a colouring is
needed. -/
theorem exists_thirdMoveMap_isHomogeneous_proved :
    ∀ (R : Type) [CommRing R] (ω : Rˣ), (ω : R) ^ 2 = -1 →
    ∀ (h : Equiv.Perm (Fin 3)), Equiv.Perm.sign h = 1 →
    ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) (τ : MovieStep Y X),
    IsThirdMove h σ τ →
    let s := (X.toCode.1.disorientedComplex X.toCode.2 R ω).2
    let s' := (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).2
    (∃ φ : (X.toCode.1.disorientedComplex X.toCode.2 R ω).1 ⟶
        (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).1,
      ClarkMorrisonWalker.IsStepMap σ φ ∧ ClarkMorrisonWalker.IsHomogeneous φ s s' 0) ∧
    ∃ ψ : (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).1 ⟶
        (X.toCode.1.disorientedComplex X.toCode.2 R ω).1,
      ClarkMorrisonWalker.IsStepMap τ ψ ∧ ClarkMorrisonWalker.IsHomogeneous ψ s' s 0 := by
  intro R _ ω hω h _ X Y σ τ hm
  cases hm with
  | slide a b c hs D T J ν hJ J' ν' hJ' =>
    exact exists_degreeZero_thirdMoveMaps_ring D T J ν hJ J' ν' hJ' hω
  | slideBack a b c hs D T J ν hJ J' ν' hJ' =>
    exact (exists_degreeZero_thirdMoveMaps_ring D T J ν hJ J' ν' hJ' hω).symm

end Export
