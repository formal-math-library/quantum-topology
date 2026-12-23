/-
Proofs: smoothly slice two-bridge knots are ribbon.
-/
import Canon.Bridge.Proofs.Knot.LiscaEmbedding
import Canon.Bridge.Proofs.Knot.TwoBridgeRibbon.BaseKnots
import Canon.Knot.SliceRibbon.Statements
import Canon.Manifold.Diagonalisation.Proofs

/-!
# Proof of Lisca's theorem

For a slice two-bridge knot of type `p/q`, whichever of the linear lattices of `p/q` and
`p/(p - q)` has negative excess embeds in a standard lattice of the same rank.  This makes `p` and
`q` one of Lisca's pairs, and the knots of those pairs are ribbon.

## Main results

* `Knot.isRibbonKnot_of_isSlice_of_bridgeNumber_le_two_proved`: Lisca's theorem.
-/

open scoped Manifold
open Metric

attribute [local instance 2000] chartedSpaceSelf

namespace Knot

/-- **Lisca's theorem.**

Route: the lattice argument of Lisca, with two changes.  A knot of bridge number at most two has a
type `p/q` with odd `p`, `exists_isTwoBridgeOfType_of_bridgeNumber_eq_two`, and knots of one type
are exchanged by `IsRibbonKnot.of_isTwoBridgeOfType`.  Departure: the plumbing bounded by a lens
space is replaced by the double cover of the ball branched over a pushed spanning surface with the
Gordon–Litherland form of the chain, `SliceRibbon.Lisca.exists_spanningSurface_chainGram` and
`exists_addEquiv_intersectionForm_eq_gordonLitherlandForm_proved`, so no homeomorphism with a lens
space is used.  The cover over a slice disc is a rational ball, and Donaldson's theorem,
`BordismB.ClosedOrientedManifold.exists_basis_intersectionForm_eq_neg_one_proved`, applies to the
union: `SliceRibbon.Lisca.Definite.exists_mul_transpose_eq_of_isSlice`.  One of the two strings of
`p/q` and `p/(p - q)` has negative excess, `SliceRibbon.Lisca.GrowPair.excess_add`, and such
embedded strings are classified by `SliceRibbon.Lisca.exists_isRibbonPair_of_embeds`.  Departure:
the ribbon discs come from symmetric unions in three families of base fractions,
`SliceRibbon.Lisca.isRibbonKnot_of_isRibbonPair`, in place of band moves on diagrams. -/
theorem isRibbonKnot_of_isSlice_of_bridgeNumber_le_two_proved
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hiso : K.IsotopicB K₀.toSphere) (hbridge : bridgeNumber K₀ ≤ 2) (hK : IsSlice K) :
    IsRibbonKnot K :=
  SliceRibbon.Lisca.isRibbonKnot_of_bridgeNumber_le_two
    (fun hp _ hS h a ha h1 h2 => SliceRibbon.Lisca.embeds_of_isSlice
      (fun M =>
        (BordismB.ClosedOrientedManifold.exists_basis_intersectionForm_eq_neg_one_proved M).2)
      hp hS h a ha h1 h2)
    (fun hp ho h hL => SliceRibbon.Lisca.isRibbonKnot_of_isRibbonPair hp ho h hL)
    K K₀ hiso hbridge hK

end Knot
