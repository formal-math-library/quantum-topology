/-
Decompositions of a cobordism into two cobordisms along a cut.
-/
import Canon.Bordism.Gluing

/-!
# Decompositions of a cobordism

A closed submanifold of codimension one which separates the incoming boundary of a cobordism from
its outgoing boundary cuts the cobordism into two cobordisms: one from the incoming boundary to
the cut and one from the cut to the outgoing boundary.  A level set of a function at a regular
value is such a cut.

## Main definitions

* `BordismB.Decomposition X`: the decompositions of the cobordism `X` into two pieces along a cut.
-/

open scoped Manifold ContDiff

namespace BordismB

variable {m : ℕ} {M P : ClosedOrientedManifold m}

/-- A **decomposition** of the oriented cobordism `X` from `M` to `P`: a closed oriented manifold
`cut`, a cobordism `first` from `M` to `cut`, a cobordism `second` from `cut` to `P`, and maps of
the two into `X` which make `X` the gluing of `first` and `second` along `cut`.  The image of
`cut` is a closed submanifold of codimension one of `X`, with a bicollar, and it cuts `X` into the
images of the two pieces, which meet along it; the incoming boundary of `X` lies in the first
piece and the outgoing boundary in the second.  As the incoming end of the second piece, `cut`
has the orientation whose positive normal points into the second piece.

See more: kock-frobenius-algebras-2d-tqft-notes p.8
Convention: the cut is a closed oriented manifold with a collar in each piece, and its place in `X` is the image of the outgoing end of `first`, equal to the image of the incoming end of `second`; that the pieces fit smoothly and with their orientations is `BordismB.IsGluing`. -/
structure Decomposition (X : BordismB M P) where
  /-- The closed oriented manifold along which the cobordism is cut. -/
  cut : ClosedOrientedManifold m
  /-- The first piece, a cobordism from the incoming end to the cut. -/
  first : BordismB M cut
  /-- The second piece, a cobordism from the cut to the outgoing end. -/
  second : BordismB cut P
  /-- The inclusion of the first piece. -/
  inclFirst : first.carrier → X.carrier
  /-- The inclusion of the second piece. -/
  inclSecond : second.carrier → X.carrier
  isGluing : IsGluing first second X inclFirst inclSecond

end BordismB
