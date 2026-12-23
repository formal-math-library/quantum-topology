/-
Comparisons of drawn link diagrams: the statement.
-/
import Canon.ClarkMorrisonWalker.Category
import Canon.Export.LinkHom.TwistedComparison
import Canon.Export.LinkHom.WindingColour

/-!
# Comparisons of drawn diagrams

Over the Gaussian integers every drawn link diagram has a comparison of its disoriented complex
with the complex without marks that is coloured by the winding colour and twisted by it at the
oriented state.
-/

open BarNatan

namespace Export

/-- **Drawn diagrams have comparisons, all at once.**  Over the Gaussian integers with the unit
`i` one can choose, for every link diagram `X` and every frame `F` that draws its code in the
plane, a comparison: an isomorphism between the disoriented complex of `X`, with its marks, and
the complex of `X` with all marks forgotten, so that for every `X` and `F` the comparison is
coloured by the winding colour of the drawing at every state in both directions, and at the
oriented state it is twisted by it: from the marked circles to the
forgotten ones it is the cylinders with one seam on each circle of colour `true`, and backwards
the same upside down.

Catalogue: qt-thm-w-export-exists-drawncomparison
See more: clark-morrison-walker-functoriality p.61 ; clark-morrison-walker-functoriality p.62
Convention: forgetting the marks gives Bar-Natan's formal complex, oriented alternately, in the disoriented category; the isomorphism is given both ways, each the other upside down at the oriented state: one seam per circle of colour `true`, fringe on the forgotten side, so fixing the powers of `i`. -/
theorem exists_drawnComparison :
    ∃ κ : ∀ (X : OrientedTangleDiagram []), Knot.Frame X.toCode →
        FormalComparison GaussianInt ClarkMorrisonWalker.gaussianI X,
      ∀ (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode),
        ∃ k : (Fin X.toCode.1.numCrossings × ZMod 4) ⊕ Fin X.toCode.1.loops → Bool,
          IsWindingColour F k ∧
          (κ X F).IsColouredBy k ∧ (κ X F).IsTwistedBy k :=
  sorry

end Export
