/-
Artin's action moves the last free generator to every free generator.
-/
import Canon.Braid.ArtinRepresentation

/-!
# Transitivity of Artin's action on the generators

Artin's action of a braid group on a free group moves the last of the free generators to each of
the others, exactly and not only up to conjugation.
-/

namespace Export

open Braid

/-- Under Artin's representation of the braid group on `n + 1` strands by automorphisms of the
free group on `n + 1` letters, some braid sends the last letter to any given letter, with
equality in the free group.

Catalogue: qt-thm-w-export-exists-loopaction
Convention: the text's `n ≥ 1` is written `n + 1`, and letters are numbered from 0. -/
theorem exists_artinAction_apply_last (n : ℕ) (i : Fin (n + 1)) :
    ∃ β : BraidGroup (n + 1),
      artinRepresentation (n + 1) β (FreeGroup.of (Fin.last n)) = FreeGroup.of i :=
  sorry

end Export
