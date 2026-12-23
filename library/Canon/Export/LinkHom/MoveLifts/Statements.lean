/-
Maps of Reidemeister moves that keep the winding colours: the statement.
-/
import Canon.BarNatan.MovieEntry
import Canon.ClarkMorrisonWalker.StepMap
import Canon.Export.LinkHom.FirstMove
import Canon.Export.LinkHom.LiftOfValueOne
import Canon.Export.LinkHom.PointColouring
import Canon.Export.LinkHom.RegionColour
import Canon.Export.LinkHom.SecondMove
import Canon.Export.LinkHom.ThirdMove
import Canon.Export.LinkHom.TwistedComparison
import Canon.Export.LinkHom.WindingColour

/-!
# Maps of moves as lifts of value one

Between drawn diagrams with comparisons coloured and twisted by the colours of the regions, every
map of a Reidemeister move that keeps these colours is, as a map up to homotopy, the lift of
Bar-Natan's map of the move multiplied by the unit that makes its value on the canonical generators
one; a map that puts a curl or a bigon in is itself such a multiple.
-/

open CategoryTheory BarNatan

namespace Export

/-- **Maps of moves that keep winding colours are lifts of value one.**  Over the Gaussian
integers let `σ` be a Reidemeister move of one of the three kinds, in either direction, from the
link diagram `X` to `Y`, let the frames `F` and `G` draw the two diagrams, let the colours `k` and
`k'` that their regions put on their points be the winding colours of the drawings and agree
outside the move, and let comparisons be coloured and, at the oriented states, twisted by them.
Then every map `φ` of the move between the disoriented complexes

* is a lift up to a unit of the formal map of the move, entry by entry, if the move puts a curl or
  a bigon in;
* for each of the moves is homotopic to a lift up to a unit of the formal map of the move, and
* is a lift of value one of it: this unit makes the value between the canonical colours one.

Catalogue: qt-thm-w-export-exists-isliftuptounit-and-hasvalueone
See more: clark-morrison-walker-functoriality p.61 ; clark-morrison-walker-functoriality p.62
Convention: complexes of records are complexes for every diagram; maps removing a curl or bigon and of third moves are fixed up to homotopy only, so there the lift holds up to homotopy, and a value is that of the homotopy class; a frame and the regions of a record give one colour, as for one plane diagram. -/
theorem exists_isLiftOfValueOne :
    ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) (τ : MovieStep Y X),
    (IsFirstMove σ τ ∨ IsFirstMove τ σ ∨ IsSecondMove σ τ ∨ IsSecondMove τ σ ∨
      ∃ h, IsThirdMove h σ τ ∨ IsThirdMove h τ σ) →
    ∀ (F : Knot.Frame X.toCode) (G : Knot.Frame Y.toCode)
      (k : (Fin X.toCode.1.numCrossings × ZMod 4) ⊕ Fin X.toCode.1.loops → Bool)
      (k' : (Fin Y.toCode.1.numCrossings × ZMod 4) ⊕ Fin Y.toCode.1.loops → Bool),
    IsRegionColour X k → IsWindingColour F k →
    IsRegionColour Y k' → IsWindingColour G k' →
    ColoursAgreeOutside σ k k' →
    ∀ (κ : FormalComparison GaussianInt ClarkMorrisonWalker.gaussianI X)
      (κ' : FormalComparison GaussianInt ClarkMorrisonWalker.gaussianI Y),
    κ.IsColouredBy k → κ.IsTwistedBy k →
    κ'.IsColouredBy k' → κ'.IsTwistedBy k' →
    ∀ φ : (X.toCode.1.disorientedComplex X.toCode.2 GaussianInt
          ClarkMorrisonWalker.gaussianI).1 ⟶
        (Y.toCode.1.disorientedComplex Y.toCode.2 GaussianInt ClarkMorrisonWalker.gaussianI).1,
      ClarkMorrisonWalker.IsStepMap σ φ →
      ((IsFirstMove σ τ ∨ IsSecondMove σ τ) → IsLiftUpToUnit κ κ' φ σ.entry) ∧
        (∃ φ₁ : (X.toCode.1.disorientedComplex X.toCode.2 GaussianInt
              ClarkMorrisonWalker.gaussianI).1 ⟶
            (Y.toCode.1.disorientedComplex Y.toCode.2 GaussianInt
              ClarkMorrisonWalker.gaussianI).1,
          Nonempty (Homotopy φ φ₁) ∧ IsLiftUpToUnit κ κ' φ₁ σ.entry) ∧
        IsLiftOfValueOne κ κ' φ σ.entry :=
  sorry

end Export
