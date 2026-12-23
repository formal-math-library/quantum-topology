import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Reduced sequences in a group with chosen generators

For a Weyl group `W` with its simple reflections `s_1, …, s_ℓ`, a finite sequence of indices is
reduced when no sequence with the same product in `W` is shorter. The definition uses only the
group and the family of its chosen elements, so it is stated for any group `W` and any family
`s : ι → W`; the tests treat the Weyl group of type `A₂` and compare with Mathlib's Coxeter systems.
-/

namespace Group

variable {W ι : Type*} [Group W]

/-- The product `w(i) = s_{i_1} s_{i_2} ⋯ s_{i_k}` in `W` of the members of the family `s` named by
the sequence `i = (i_1, …, i_k)`; the empty sequence gives `1`. -/
def sequenceProduct (s : ι → W) (i : List ι) : W :=
  (i.map s).prod

/-- A finite sequence `i = (i_1, …, i_k)` of indices is reduced, for a family `s` of elements of a
group `W`, when every sequence `j` with the same product `w(j) = w(i)` is at least as long as `i`.
Then `k` is the length of the element `w(i)`. In the source `W` is the Weyl group of a semisimple
Lie algebra and `s_1, …, s_ℓ` are its simple reflections; the definition is stated for every group
and every family of its elements.

See more: habiro-le-unified-simple-lie p.41
See more: garoufalidis-le-q-holonomic p.25 -/
def IsReducedSequence (s : ι → W) (i : List ι) : Prop :=
  ∀ j : List ι, sequenceProduct s j = sequenceProduct s i → i.length ≤ j.length

end Group
