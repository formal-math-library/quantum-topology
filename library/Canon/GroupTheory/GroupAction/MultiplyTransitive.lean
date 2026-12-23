import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

namespace MulAction

variable (G α : Type*) [Group G] [MulAction G α]

/-- Webb's `G\Ω`: the set of orbits of the left `G`-set `Ω`, Mathlib's
`MulAction.orbitRel.Quotient G Ω`.
See more: Webb, *A Course in Finite Group Representation Theory*, §5.1, unnumbered, p. 74.
Catalogue: rt-not-notation-orbit-sets-orbit-representatives. -/
scoped notation:35 G:36 " ⧹ " Ω:36 => MulAction.orbitRel.Quotient G Ω

/-- Webb's `Ω/G`: the set of orbits of the right `G`-set `Ω`, where a right action is Mathlib's
left action of the opposite group `Gᵐᵒᵖ`.
See more: Webb, *A Course in Finite Group Representation Theory*, §5.1, unnumbered, p. 74.
Catalogue: rt-not-notation-orbit-sets-orbit-representatives. -/
scoped notation:35 Ω:36 " ⧸ᵒᵖ " G:36 => MulAction.orbitRel.Quotient (MulOpposite G) Ω

variable {α} in
/-- A set `S ⊆ Ω` is a set of representatives of the `G`-orbits on `Ω` (Webb's `[G\Ω]`) when
every orbit contains exactly one point of `S`: the quotient map `Ω → G\Ω` restricts to a bijection
`S → G\Ω`. For a right `G`-set take `Gᵐᵒᵖ` for `G` (Webb's `[Ω/G]`).
See more: Webb, *A Course in Finite Group Representation Theory*, §5.1, unnumbered, p. 74.
Catalogue: rt-not-notation-orbit-sets-orbit-representatives. -/
def IsOrbitTransversal (S : Set α) : Prop :=
  Function.Bijective fun s : S => (Quotient.mk (orbitRel G α) s.1 : orbitRel.Quotient G α)

/-- The library's chosen set of orbit representatives `[G\Ω]`: one point `Quotient.out` of each
`G`-orbit on `Ω`. Any other transversal serves equally; results quantified over the choice use
`MulAction.IsOrbitTransversal`.
See more: Webb, *A Course in Finite Group Representation Theory*, §5.1, unnumbered, p. 74.
Catalogue: rt-not-notation-orbit-sets-orbit-representatives. -/
noncomputable def orbitReps : Set α :=
  Set.range (Quotient.out : orbitRel.Quotient G α → α)

/-- The action of `G` on `Ω` is `n`-transitive (Webb): `Ω` has at least `n` elements, and for any
two `n`-tuples `(a₁, …, aₙ)`, `(b₁, …, bₙ)` of distinct points of `Ω` some `g ∈ G` has
`g • aᵢ = bᵢ` for every `i`. The tuples of distinct points are the embeddings `Fin n ↪ Ω`, so the
second clause is Mathlib's `MulAction.IsMultiplyPretransitive G Ω n`; the first is
`n ≤ ENat.card Ω`, which Mathlib's notion omits.
See more: Webb, *A Course in Finite Group Representation Theory*, §5.2, unnumbered, p. 77.
Catalogue: rt-def-multiply-transitive-action. -/
structure IsMultiplyTransitive (n : ℕ) : Prop where
  /-- `Ω` has at least `n` elements. -/
  le_card : (n : ℕ∞) ≤ ENat.card α
  /-- Any `n`-tuple of distinct points can be carried to any other. -/
  isMultiplyPretransitive : IsMultiplyPretransitive G α n

end MulAction
