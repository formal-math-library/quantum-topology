/-
Positive permutation braids, after Aiston and Morton, Idempotents of Hecke algebras of type A,
section 2.
-/
import Canon.Lemmas.Braid.CoxeterBraidGroup
import Canon.Topology.Knot.Braid.Permutation

/-!
# Positive permutation braids

For each permutation of the end points there is one braid in which all crossings are positive and
no two strings cross twice.

## Main definition

* `ComparisonTheorems.AnnulusClosure.positivePermutationBraid π`: the positive permutation braid of `π`.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

/-- The positive permutation braid `ω_π` of the permutation `π` of `n` points, in the braid group
whose elements are closed up in the annulus. Its `n` strings run from the top to the bottom, the
one that starts at the point `i` of the top ends at the point `π i` of the bottom, all crossings
are positive, and any two strings cross at most once. So `ω_π` is a product of as many generators
`σ i` as `π` has inversions.

See more: aiston-morton-idempotents-hecke p.4
Convention: points are numbered from 0; a product of braids is drawn from the top to the bottom. -/
def positivePermutationBraid {n : ℕ} (π : Equiv.Perm (Fin n)) : Braid.BraidGroup n :=
  BraidGroup.artinEquiv n (BraidGroup.permBraid π)

end ComparisonTheorems.AnnulusClosure
