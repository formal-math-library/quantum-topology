/-
The map of a first Reidemeister move between disoriented complexes: the statement.
-/
import Canon.BarNatan.MovieMap
import Canon.ClarkMorrisonWalker.Homogeneous
import Canon.ClarkMorrisonWalker.StepMap
import Canon.Export.LinkHom.FirstMove
import Canon.Export.LinkHom.FormalComparison
import Canon.Export.LinkHom.PointColouring
import Canon.Export.LinkHom.ScalarLift

/-!
# The maps of first moves

When colours of two diagrams that differ by a curl agree outside the move, there is one map of the
move that puts the curl in, and one up to homotopy of the move that takes it out.  Comparisons
coloured by the colourings carry Bar-Natan's maps of the moves to them up to units.
-/

open CategoryTheory BarNatan

namespace Export

/-- **A first move has one map, which lifts Bar-Natan's up to a unit.**  Over a commutative ring
with a square root `ω` of `-1`, let the link diagrams `X` and `Y` differ by one first move, the step
`σ` from `X` to `Y` putting the curl in and `τ` taking it out, let colours `k` and `k'` of the
points of the two diagrams agree outside `σ`, and let `κ` and `κ'` be comparisons of the formal with
the disoriented complexes coloured by them at every state; such colours and comparisons exist.
Then

* exactly one chain map `φ` from the disoriented complex of `X` to that of `Y` is a map of `σ`; it
  is homogeneous of degree zero, and under `κ` and `κ'` it is a lift up to a unit of the formal
  map of `σ`;
* some chain map back is a map of `τ`, is homogeneous of degree zero and is itself a lift up to
  a unit of the formal map of `τ`; every map of `τ` is homotopic to it.

A colour that colours a comparison is one on each circle of the oriented resolution and differs on
the two strands at each crossing.

Catalogue: qt-thm-w-export-exists-movemap-one-of-iscolouredat
See more: clark-morrison-walker-functoriality p.18 ; clark-morrison-walker-functoriality p.19 ; clark-morrison-walker-functoriality p.62
Convention: the move is read both ways; taking the curl out, uniqueness and lift hold up to homotopy, any homotopy inverse being a map of that move; the curl's crossing comes first, other orders by p.18's reordering maps; colours and comparisons are the given ones; the formal map is Bar-Natan's. -/
theorem exists_firstMoveMap_isLiftUpToUnit :
    ∀ (R : Type) [CommRing R] (ω : Rˣ), (ω : R) ^ 2 = -1 →
    ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) (τ : MovieStep Y X),
    IsFirstMove σ τ →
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
    ∃ φ : (X.toCode.1.disorientedComplex X.toCode.2 R ω).1 ⟶
        (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).1,
      (∀ φ' : (X.toCode.1.disorientedComplex X.toCode.2 R ω).1 ⟶
          (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).1,
        ClarkMorrisonWalker.IsStepMap σ φ' ↔ φ' = φ) ∧
      ClarkMorrisonWalker.IsHomogeneous φ s s' 0 ∧
      (∃ u : Rˣ, ∀ so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool),
        IsScalarLift κ κ' (u : R) φ
          (Movie.map so (@Quiver.Hom.toPath _ ⟨MovieStep⟩ _ _ σ))) ∧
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
