import Canon.Bordism.Higher.Structured
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.VectorBundle.Constructions

/-!
# The spaces of framed embedded bordisms

A framing of a family of `n`-dimensional bordisms is a tangential structure for the trivial
bundle with fibre `ℝ^n` over a point: a continuous family of linear isomorphisms from the vertical
tangent spaces of the family onto `ℝ^n`.  This file names the resulting special cases of the
spaces of bordisms with a tangential structure: the `d`-uple simplicial space
`HigherBord.PBordFr n d` of framed `n`-dimensional bordisms embedded in `ℝ^∞ × ℝ^d`, and the
`Γ`-object `HigherBord.PBordFrGamma n d` of tuples of pairwise disjoint framed bordisms, which
encodes their disjoint union.

## Main definitions

* `HigherBord.PBordFr n d`: the `d`-uple simplicial space of framed bordisms.
* `HigherBord.PBordFrGamma n d`: the functor from `Γ` to `d`-uple simplicial spaces.
* `HigherBord.PBordFr.forget n d`, `HigherBord.PBordFrGamma.forget n d`: the forgetful maps to
  the spaces of embedded bordisms.
-/

open CategoryTheory Bundle

noncomputable section

namespace HigherBord

/-- The `d`-uple simplicial space of framed `n`-dimensional bordisms embedded in `ℝ^∞ × ℝ^d`; for
`d = n` this is the `n`-fold simplicial space of `n`-framed bordisms.  It is the space of bordisms
with an `(X, E)`-structure for `X` a point and `E` the trivial bundle with fibre `ℝ^n`: an
`l`-simplex of a level is a family of embedded bordisms over `|Δ^l|_e` with a continuous family of
linear isomorphisms from its vertical tangent spaces onto `ℝ^n`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.69
See more: calaque-scheimbauer-infinity-n-cobordisms p.70
See more: calaque-scheimbauer-infinity-n-cobordisms p.46
See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: the point is PUnit and the fibre ℝ^n is the Euclidean space of dimension n; d simplicial directions as in Definition 6.1 of Calaque and Scheimbauer, the source's n-fold space being the case d = n; a lower-dimensional bordism appears as an n-dimensional one, so that its framing is an n-framing. -/
def PBordFr (n d : ℕ) : (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  PBordStr (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d

/-- The `Γ`-object of framed `n`-dimensional bordisms embedded in `ℝ^∞ × ℝ^d`, which encodes
their disjoint union: the `Γ`-object of bordisms with an `(X, E)`-structure for `X` a point and
`E` the trivial bundle with fibre `ℝ^n`.  Its value at `⟨m⟩` is the `d`-uple simplicial space of
`m`-tuples of pairwise disjoint framed bordisms with common intervals, and a map of pointed sets
acts by unions over its fibres.

See more: calaque-scheimbauer-infinity-n-cobordisms p.70
See more: calaque-scheimbauer-infinity-n-cobordisms p.69
See more: calaque-scheimbauer-infinity-n-cobordisms p.51
Convention: the point is PUnit and the fibre ℝ^n is the Euclidean space of dimension n, as for the space of framed bordisms; the number d of simplicial directions is a parameter of its own, and the source's case is d = n. -/
def PBordFrGamma (n d : ℕ) : HigherCat.SegalGamma ⥤ (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  PBordStrGamma (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d

/-- The forgetful map from the space of framed bordisms to the space of embedded bordisms: a
framed bordism goes to its underlying bordism, with its intervals. -/
def PBordFr.forget (n d : ℕ) : PBordFr n d ⟶ PBord n d :=
  PBordStr.forget _ _ n d

/-- The forgetful map from the `Γ`-object of framed bordisms to the `Γ`-object of embedded
bordisms: every entry of a tuple goes to its underlying bordism. -/
def PBordFrGamma.forget (n d : ℕ) : PBordFrGamma n d ⟶ PBordGamma n d :=
  PBordStrGamma.forget _ _ n d

end HigherBord
