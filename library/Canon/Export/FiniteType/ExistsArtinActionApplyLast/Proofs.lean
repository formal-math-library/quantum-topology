import Canon.Braid.ArtinEndomorphism
import Canon.Export.FiniteType.ExistsArtinActionApplyLast.Statements
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Export.FiniteType.ArtinTransitive

/-!
# Transitivity of Artin's action on the generators: proof

Proof of the statement in `Statements`.
-/

namespace Export

open Braid

/-- Artin's representation moves the last letter to every letter.

Route: descending induction over Artin's
formulas in `Export.exists_artin_apply_of_last`. -/
theorem exists_artinAction_apply_last_proved (n : ℕ) (i : Fin (n + 1)) :
    ∃ β : BraidGroup (n + 1),
      artinRepresentation (n + 1) β (FreeGroup.of (Fin.last n)) = FreeGroup.of i :=
  exists_artin_apply_of_last (ρ := artinRepresentation (n + 1))
    (fun j x => by rw [artinRepresentation, BraidGroup.lift_σ]; rfl) rfl i

end Export
