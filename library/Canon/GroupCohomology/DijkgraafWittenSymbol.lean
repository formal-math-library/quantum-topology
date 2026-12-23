/-
The Dijkgraaf–Witten 6j-symbols of a group with a 3-cocycle.
-/
import Canon.GroupCohomology.Cocycle3
import Mathlib.Data.Complex.Basic

/-!
# Dijkgraaf–Witten 6j-symbols

Let `α` be a 3-cocycle of a group `G` with values in the nonzero complex numbers.  The labels of
the Dijkgraaf–Witten 6j-symbols are the elements of `G`, with the fusion rule of the group: a
triangle with ordered vertices `i < j < k` whose edges `ij`, `jk`, `ik` are coloured `a`, `b`,
`c` has a multiplicity space of dimension one when `c = a * b` and zero otherwise, so a symbol
depends on the colours of the six edges of an ordered tetrahedron alone.

## Main definitions

* `DijkgraafWitten.fusionMultiplicity`: the dimension of the multiplicity space of a coloured
  triangle, for the fusion rule of the group.
* `DijkgraafWitten.sixJSymbol`: the symbol `W(σ; λ)` of a tetrahedron with coloured edges.
-/

namespace DijkgraafWitten

open groupCohomology

/-- The fusion rule of the group `G`, the label set of the Dijkgraaf–Witten 6j-symbols: the
dimension of the multiplicity space of a triangle with ordered vertices `i < j < k` whose edges
`ij`, `jk`, `ik` are coloured `a`, `b`, `c`.  It is `1` when `c = a * b` and `0` otherwise. -/
def fusionMultiplicity {G : Type*} [Group G] [DecidableEq G] (a b c : G) : ℕ :=
  if c = a * b then 1 else 0

/-- The Dijkgraaf–Witten 6j-symbol `W(σ; λ)` attached to a group `G` and a 3-cocycle `α` of `G`
with values in the nonzero complex numbers (multiplicative, trivial action).  The labels are the
elements of `G`, with the fusion rule of the group: the multiplicity space of a coloured triangle
has the dimension `fusionMultiplicity`, one or zero, so a triangle has at most one face
colouring and a symbol depends on the colours of the edges alone.  Here `σ` is a tetrahedron
with ordered vertices `0 < 1 < 2 < 3` and `λ` colours its edges `01`, `12`, `23`, `02`, `13`,
`03` by the elements `g₁`, `g₂`, `g₃`, `g₁₂`, `g₂₃`, `g₁₂₃` of `G`.  The symbol is `α g₁ g₂ g₃`
when the faces `012`, `123` and `023` have multiplicity spaces of dimension one, that is, when
`g₁₂ = g₁ * g₂`, `g₂₃ = g₂ * g₃` and `g₁₂₃ = g₁₂ * g₃`, which says `g₁₂₃ = g₁ * g₂ * g₃`; the
fourth face `013` then has such a space as well.  Otherwise the symbol is `0`.

See more: ohtsuki-problems-invariants p.136
See more: ohtsuki-problems-invariants p.136
Convention: the label set is `G`, and `fusionMultiplicity a b c` is the dimension, `1` or `0`, of the multiplicity space of a triangle with edges `a`, `b`, `c`, so no face colouring is chosen; where a multiplicity space vanishes the symbol is `0`, the source prints `1`.  `G` need not be finite. -/
def sixJSymbol {G : Type*} [Group G] [DecidableEq G] (α : mulCocycles₃ G ℂˣ)
    (g₁ g₂ g₃ g₁₂ g₂₃ g₁₂₃ : G) : ℂ :=
  if fusionMultiplicity g₁ g₂ g₁₂ = 1 ∧ fusionMultiplicity g₂ g₃ g₂₃ = 1 ∧
      fusionMultiplicity g₁₂ g₃ g₁₂₃ = 1 then (α.1 g₁ g₂ g₃ : ℂˣ) else 0

end DijkgraafWitten
