/-
Disoriented movie maps and Khovanov's: the statement.
-/
import Canon.BarNatan.MovieCode
import Canon.BarNatan.MovieMap
import Canon.ClarkMorrisonWalker.StepMap
import Canon.Export.LinkHom.RegionColour
import Canon.Export.LinkHom.ScalarLift
import Canon.Export.LinkHom.TwistedComparison
import Canon.Export.LinkHom.WindingColour
import Canon.Knot.Movie

/-!
# Movie maps through comparisons

Up to homotopy the disoriented map of a movie is a unit times Bar-Natan's map of the movie,
carried through the comparisons of the diagrams at its two ends.
-/

open CategoryTheory BarNatan

namespace Export

/-- **Disoriented movie maps are phases times Khovanov's.**  Let the movie `m` from `X` to `Y`
present the cobordism `S` between the links of the frames `F` and `G`, and let the colourings
`k` and `k'` of the two end diagrams be at once read from their regions and the winding colours of
the drawings.  Over the Gaussian integers, with comparisons coloured and twisted by these colours,
every disoriented chain map of the movie is homotopic to `c` times the lift of Bar-Natan's chain
map of the movie, for a unit `c` that is an integral multiple of `i` to the power of the sum of
the weights of the two colourings.  Such comparisons exist: every drawn diagram has one coloured
and twisted by its winding colour.  The movie has such a chain map.

Catalogue: qt-thm-w-export-linkhomology-movie-exists-gaussianclass-liftclass
See more: clark-morrison-walker-functoriality p.61 ; bar-natan-tangles-cobordisms p.30
Convention: a part over an interval of time is a cobordism between its ends; a frame draws a code and a record adds regions, so at the ends the two must give one colour, as for one plane diagram; comparisons coloured and twisted by it are the canonical ones, any two choices being allowed. -/
theorem exists_movieMap_isScalarLift :
    (∀ (Z : OrientedTangleDiagram []) (H : Knot.Frame Z.toCode)
      (c : (Fin Z.toCode.1.numCrossings × ZMod 4) ⊕ Fin Z.toCode.1.loops → Bool),
      IsWindingColour H c →
      ∃ κ : FormalComparison GaussianInt ClarkMorrisonWalker.gaussianI Z,
        κ.IsColouredBy c ∧ κ.IsTwistedBy c) ∧
    ∀ (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
      {X Y : OrientedTangleDiagram []} (m : Movie X Y) (F : Knot.Frame X.toCode)
      (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)) (G : Knot.Frame Y.toCode)
      (S : Knot.LinkCobordism F.link G.link), m.toKnot.Represents F J G S →
    ∀ (k : (Fin X.toCode.1.numCrossings × ZMod 4) ⊕ Fin X.toCode.1.loops → Bool)
      (k' : (Fin Y.toCode.1.numCrossings × ZMod 4) ⊕ Fin Y.toCode.1.loops → Bool),
    IsRegionColour X k → IsWindingColour F k →
    IsRegionColour Y k' → IsWindingColour G k' →
    (∃ φ : (X.toCode.1.disorientedComplex X.toCode.2 GaussianInt
          ClarkMorrisonWalker.gaussianI).1 ⟶
        (Y.toCode.1.disorientedComplex Y.toCode.2 GaussianInt ClarkMorrisonWalker.gaussianI).1,
      ClarkMorrisonWalker.IsMovieMap m φ) ∧
    ∀ (κ : FormalComparison GaussianInt ClarkMorrisonWalker.gaussianI X)
      (κ' : FormalComparison GaussianInt ClarkMorrisonWalker.gaussianI Y),
    κ.IsColouredBy k → κ.IsTwistedBy k →
    κ'.IsColouredBy k' → κ'.IsTwistedBy k' →
    ∀ φ : (X.toCode.1.disorientedComplex X.toCode.2 GaussianInt
          ClarkMorrisonWalker.gaussianI).1 ⟶
        (Y.toCode.1.disorientedComplex Y.toCode.2 GaussianInt ClarkMorrisonWalker.gaussianI).1,
      ClarkMorrisonWalker.IsMovieMap m φ →
      ∃ c : GaussianInt, IsUnit c ∧
        (∃ n : ℤ, c = n * (ClarkMorrisonWalker.gaussianI : GaussianInt) ^
          (colourWeight X k + colourWeight Y k')) ∧
        ∃ Φ : (X.toCode.1.disorientedComplex X.toCode.2 GaussianInt
              ClarkMorrisonWalker.gaussianI).1 ⟶
            (Y.toCode.1.disorientedComplex Y.toCode.2 GaussianInt
              ClarkMorrisonWalker.gaussianI).1,
          Nonempty (Homotopy φ Φ) ∧ IsScalarLift κ κ' c Φ (m.map so) :=
  sorry

end Export
