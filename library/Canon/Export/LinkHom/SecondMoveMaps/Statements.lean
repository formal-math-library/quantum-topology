/-
Uniqueness and degree of the maps of second Reidemeister moves: the statement.
-/
import Canon.BarNatan.MovieMap
import Canon.ClarkMorrisonWalker.Homogeneous
import Canon.ClarkMorrisonWalker.StepMap
import Canon.Export.LinkHom.FormalComparison
import Canon.Export.LinkHom.PointColouring
import Canon.Export.LinkHom.ScalarLift
import Canon.Export.LinkHom.SecondMove

/-!
# The maps of second Reidemeister moves

Two diagrams related by a second move have maps of degree zero in both directions.  The map that
makes the bigon is unique, the map that removes it is unique up to homotopy, and under coloured
comparisons both are, the second up to homotopy, unit multiples of the formal maps of the moves.
-/

open CategoryTheory BarNatan

namespace Export

/-- **Second moves have exactly one map.**  Over a commutative ring with a square root `ω` of
`-1`, let the link diagrams `X` and `Y` be related by a second move, the step `σ` from `X` to `Y`
making the bigon and `τ` removing it.  Let colours `k` of the points of `X` and `k'` of those of
`Y` agree outside the move, and let comparisons of the formal with the disoriented complexes of
`X` and of `Y` be coloured by them at every state; such colours and comparisons exist.  Then

* exactly one chain map from the complex of `X` to that of `Y` is a map of `σ`; it is homogeneous
  of degree zero and is, under the two comparisons, a lift up to a unit of Bar-Natan's formal map
  of `σ`;
* some chain map from the complex of `Y` to that of `X` is a map of `τ`, is homogeneous of
  degree zero and is itself a lift up to a unit of Bar-Natan's formal map of `τ`; every map of `τ`
  is homotopic to it.

The disorientation data are the seams that the codes determine, with the colours and the
comparisons.

Catalogue: qt-thm-w-export-exists-movemap-two-of-iscolouredat
See more: clark-morrison-walker-functoriality p.18 ; clark-morrison-walker-functoriality p.19 ; clark-morrison-walker-functoriality p.61
Convention: the move is read both ways; removing the bigon, uniqueness and lift hold up to homotopy, any homotopy inverse being a map of that move; the bigon's crossings come first, other orders by p.18's reordering maps; the data are those of the codes, colours and comparisons; i: a unit of square -1. -/
theorem exists_secondMoveMap_isLiftUpToUnit :
    ∀ (R : Type) [CommRing R] (ω : Rˣ), (ω : R) ^ 2 = -1 →
    ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) (τ : MovieStep Y X),
    IsSecondMove σ τ →
    (∃ (k : (Fin X.toCode.1.numCrossings × ZMod 4) ⊕ Fin X.toCode.1.loops → Bool)
      (k' : (Fin Y.toCode.1.numCrossings × ZMod 4) ⊕ Fin Y.toCode.1.loops → Bool),
      ColoursAgreeOutside σ k k' ∧
      (∃ κ : FormalComparison R ω X, κ.IsColouredBy k) ∧
      ∃ κ' : FormalComparison R ω Y, κ'.IsColouredBy k') ∧
    ∀ (k : (Fin X.toCode.1.numCrossings × ZMod 4) ⊕ Fin X.toCode.1.loops → Bool)
      (k' : (Fin Y.toCode.1.numCrossings × ZMod 4) ⊕ Fin Y.toCode.1.loops → Bool),
    ColoursAgreeOutside σ k k' →
    ∀ (κ : FormalComparison R ω X) (κ' : FormalComparison R ω Y),
    κ.IsColouredBy k → κ'.IsColouredBy k' →
    let s := (X.toCode.1.disorientedComplex X.toCode.2 R ω).2
    let s' := (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).2
    (∃ φ : (X.toCode.1.disorientedComplex X.toCode.2 R ω).1 ⟶
        (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).1,
      (∀ φ' : (X.toCode.1.disorientedComplex X.toCode.2 R ω).1 ⟶
          (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).1,
        ClarkMorrisonWalker.IsStepMap σ φ' ↔ φ' = φ) ∧
        ClarkMorrisonWalker.IsHomogeneous φ s s' 0 ∧
        (∃ u : Rˣ, ∀ so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool),
          IsScalarLift κ κ' (u : R) φ
            (Movie.map so (@Quiver.Hom.toPath _ ⟨MovieStep⟩ _ _ σ)))) ∧
    ∃ ψ : (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).1 ⟶
        (X.toCode.1.disorientedComplex X.toCode.2 R ω).1,
      ClarkMorrisonWalker.IsStepMap τ ψ ∧ ClarkMorrisonWalker.IsHomogeneous ψ s' s 0 ∧
      (∃ u : Rˣ, ∀ so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool),
        IsScalarLift κ' κ (u : R) ψ
          (Movie.map so (@Quiver.Hom.toPath _ ⟨MovieStep⟩ _ _ τ))) ∧
      ∀ ψ' : (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).1 ⟶
          (X.toCode.1.disorientedComplex X.toCode.2 R ω).1,
        ClarkMorrisonWalker.IsStepMap τ ψ' → Nonempty (Homotopy ψ' ψ) :=
  sorry

end Export
