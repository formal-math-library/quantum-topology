import Canon.GroupTheory.MagnusOrder
import Canon.Lemmas.Braid.Combing.CombProd

/-!
# The ordering of Kim and Rolfsen of the pure braid group

Artin combing writes a pure braid as a product of elements of free groups, one for each strand.
Comparing these coordinates lexicographically, in each free group by the Magnus ordering, gives an
ordering of the pure braid group.

## Main definitions

* `Braid.PureBraidGroup.combedProduct n b`: the pure braid with the Artin coordinates `b`.
* `Braid.PureBraidGroup.KimRolfsenLT β β'`: `β` precedes `β'` in the ordering of Kim and Rolfsen.
-/

namespace Braid

namespace PureBraidGroup

/-- The pure braid on `n` strands with the Artin coordinates `b`: the product `β_0 β_1 ⋯ β_(n-1)`
in this order, where `β_j` is the image of `b j` under the homomorphism from the free group on
the strands `i < j` that sends the generator of `i` to `A i j`.  So forgetting the last strand
keeps the left factors, and the factor of the last strand comes last.

See more: rolfsen-tutorial-braid-groups p.5
Convention: as in β ↦ (f(β), f(β)⁻¹β) of the source, earlier strands stand further left (`Braid.PureBraidGroup.combing` has the other order); strands are numbered from 0, so the factor of the strand 0 is trivial; the free group of a strand j has the generators A i j, i < j. -/
def combedProduct (n : ℕ) (b : (j : Fin n) → FreeGroup (Fin j)) : ↥(PureBraidGroup n) :=
  ((List.finRange n).map fun j => strandHom n j (b j)).prod

/-- The ordering of Kim and Rolfsen of the pure braid group: `β < β'` when at the first strand
`m` at which the Artin coordinates of `β` and `β'` differ, that of `β` is the smaller one in the
Magnus ordering of the free group on the generators `A i m`, `i < m`, ordered by `i`.

See more: rolfsen-tutorial-braid-groups p.18
Convention: the source leaves the generators of the free groups to Kim–Rolfsen; here they are the A i j, i < j, ordered by i, and the coordinates are those of `combedProduct`, compared from the first strand on. -/
def KimRolfsenLT {n : ℕ} (β β' : ↥(PureBraidGroup n)) : Prop :=
  ∃ b b' : (j : Fin n) → FreeGroup (Fin j),
    combedProduct n b = β ∧ combedProduct n b' = β' ∧
      ∃ m : Fin n, (∀ i < m, b i = b' i) ∧ FreeGroup.MagnusLT (b m) (b' m)

end PureBraidGroup

end Braid
