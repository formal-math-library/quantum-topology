/-
Braids that fix the last position split into a braid on the other strands and a loop.
-/
import Canon.Braid.Perm
import Canon.Braid.Pure
import Canon.Export.FiniteType.StrandInclusion
import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# The stabiliser of the last point in a braid group

A braid whose permutation fixes the last position is the image of a braid on the other strands
times a loop of the last strand around them.
-/

namespace Export

open Braid

/-- Let `φ` be the homomorphism on the free group on `n` letters that sends the letter `i` to
the loop `A_{i,n+1}` of the last of `n + 1` strands around the strand `i`. A braid `g` whose
permutation fixes the last position is `ι b * φ u` for some braid `b` on `n` strands and some
word `u`. So the images of the standard inclusion `ι` and of `φ` generate exactly the subgroup
of the braids whose permutation fixes the last position.

Catalogue: qt-thm-w-export-exists-eq-inclusion-mul-loop -/
theorem exists_eq_strandInclusion_mul_loop (n : ℕ) :
    (∀ g : BraidGroup (n + 1), BraidGroup.toPerm (n + 1) g (Fin.last n) = Fin.last n →
      ∃ (b : BraidGroup n) (u : FreeGroup (Fin n)), g = strandInclusion n b *
        FreeGroup.lift (fun i : Fin n => PureBraidGroup.A i.castSucc (Fin.last n)) u) ∧
      (strandInclusion n).range ⊔
          (FreeGroup.lift fun i : Fin n => PureBraidGroup.A i.castSucc (Fin.last n)).range =
        (MulAction.stabilizer (Equiv.Perm (Fin (n + 1))) (Fin.last n)).comap
          (BraidGroup.toPerm (n + 1)) :=
  sorry

end Export
