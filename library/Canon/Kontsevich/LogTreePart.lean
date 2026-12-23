import Canon.Kontsevich.LogTreePart.Logarithm
import Canon.FurtherNotions.TreeReduction

/-!
# The tree part of the logarithm of the Kontsevich integral

The Kontsevich integral `Z(T)` of a framed string link `T` with parentheses on its ends is
group-like: `Z(T) = exp C` for a series `C = log Z(T)` of connected Jacobi diagrams on the strands.
The inverse of the symmetrization map carries `C` to a series of connected diagrams with coloured
legs. The tree part is the class of this series modulo the diagrams that have a cycle.

## Main definitions

* `Kontsevich.IsLogTreePart hΦ hG T n b`: the element `b` represents the tree part of degree `n` of
  `log Z(T)`.
-/

open Jacobi StrandChord

namespace Kontsevich

/-- The element `b` of the space of Jacobi diagrams with legs of `m` colours represents the **tree
part** of degree `n` of `log Z(T)`, for a framed string link `T` on `m` strands with parentheses on
its ends. The Kontsevich integral `Z(T)` for a group-like associator `Φ` is group-like in the
completed algebra of diagrams on `m` strands, whose product is stacking, so that `Z(T) = exp C` for
a series `C = log Z(T)` of connected diagrams (`Kontsevich.stringLinkIntegralLog`). The
symmetrization map `χ` identifies these with the connected diagrams with coloured legs. The tree
part of degree `n` is the term of degree `n` of `χ⁻¹ C`, taken modulo the diagrams with a cycle. The
series `χ⁻¹ C` is the only series of connected diagrams with coloured legs whose exponential is
`Z(T)` in this sense (`RefinedNotions.LogTreePart.existsUnique_exp_eq`). If the exponential is taken
for disjoint union of diagrams with coloured legs, another series has this property, and its first
tree parts are the same (`RefinedNotions.LogTreePart.isLogTreePart_of_symmetrizeSeries_exp_eq`).

The integral is put together from `Φ` and the elementary pieces of any q-tangle diagram of `T`
(`Kontsevich.parenthesizedIntegral`). The order of the ends and their parentheses matter, their
places do not: deformations keep the tree parts, also when the ends slide along their lines without
passing each other (`FurtherNotions.BracketedIntegral.isDiagramOf_of_freeEndIsotopic`). The integral
over the chords of the curve, `Kontsevich.stringLinkIntegral`, whose logarithm depends on the places
of the ends in degree `2`, is not the one meant here.

See more: Habegger–Masbaum, The Kontsevich integral and Milnor's invariants
See more: standard textbooks
See more: moffatt-aarhus-integral-mu p.9
See more: moffatt-aarhus-integral-mu p.7
Convention: `Z(T) = exp C` in `𝒜(↑_X)`, whose product is stacking, then `χ⁻¹`; log for disjoint union of `χ⁻¹Z` has the same first non-zero tree part but can differ above; `Φ`: any group-like associator in characteristic 0; `T`: any framed parenthesized tangle of intervals; `b`: a class modulo cycles. -/
def IsLogTreePart {K : Type*} [Field K] [CharZero K] {Φ : CompletedChordAlgebra K (Fin 3)} {m : ℕ}
    (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ) (T : FramedParenthesizedTangleB m 0) (n : ℕ)
    (b : TangleSpace K (fun _ : Fin m => SiteKind.asterisk)) : Prop :=
  Submodule.Quotient.mk b = FurtherNotions.treeReduction (stringLinkIntegralLog hΦ hG T) n

end Kontsevich
