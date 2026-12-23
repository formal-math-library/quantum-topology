import Canon.Bridge.Proofs.Export.LinkHom.ThirdMoveRing
import Canon.Export.LinkHom.ThirdMoveMaps.Statements

/-!
# Maps of degree zero of third Reidemeister moves of the mirrored configuration: proof
-/

open CategoryTheory BarNatan

namespace Export

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

/-- A third move of the mirrored configuration has maps of degree zero.

Route: `exists_degreeZero_thirdMoveMaps_ring`, as for the first configuration; the theorem behind it is here `Canon.ClarkMorrisonWalker.exists_moveMap_mirrorThree_of_isColouredAt`.
Departure: as there, the maps reach `R` by a change of coefficients and the parity of the heights
is not needed. -/
theorem exists_mirrorThirdMoveMap_isHomogeneous_proved :
    ∀ (R : Type) [CommRing R] (ω : Rˣ), (ω : R) ^ 2 = -1 →
    ∀ (h : Equiv.Perm (Fin 3)), Equiv.Perm.sign (h.trans Fin.revPerm) = 1 →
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
