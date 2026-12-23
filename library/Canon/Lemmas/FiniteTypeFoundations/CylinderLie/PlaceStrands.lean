/-
Pure braids on chosen strands.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ForgetStrands

/-!
# Placing strands

An increasing map of strands gives an embedding of pure braid groups sending the twist of two
strands to the twist of their images. It adds straight strands one at a time: a strand is added at
the last place and then carried to its place by `PureBraid.exists_conj_last`.

## Main results

* `FiniteTypeFoundations.CylinderLie.exists_place`: the embedding.
-/

open Braid Braid.PureBraidGroup

namespace FiniteTypeFoundations.CylinderLie

/-- Pure braids placed on chosen strands. -/
theorem exists_place {a b : ℕ} (e : Fin a → Fin b) (he : StrictMono e) :
    ∃ φ : ↥(PureBraidGroup a) →* ↥(PureBraidGroup b),
      Function.Injective φ ∧ ∀ (s t : Fin a) (x : ↥(PureBraidGroup a)),
        (x : BraidGroup a) = A s t → (φ x : BraidGroup b) = A (e s) (e t) := by
  induction b generalizing a with
  | zero =>
    cases a with
    | zero => exact ⟨MonoidHom.id _, Function.injective_id, fun s => s.elim0⟩
    | succ a => exact (e 0).elim0
  | succ n ih =>
    by_cases hs : Function.Surjective e
    · obtain rfl : a = n + 1 := by
        simpa using Fintype.card_congr (Equiv.ofBijective e ⟨he.injective, hs⟩)
      obtain rfl : e = id := (he.range_inj strictMono_id).1 (by
        rw [hs.range_eq, Set.range_id])
      exact ⟨MonoidHom.id _, Function.injective_id, fun _ _ _ h => h⟩
    · obtain ⟨u, hu⟩ := not_forall.1 hs
      choose f hf using fun s => Fin.exists_succAbove_eq fun h : e s = u => hu ⟨s, h⟩
      obtain ⟨φ, hinj, hφ⟩ := ih f fun s t h => (Fin.strictMono_succAbove u).lt_iff_lt.1 (by
        rw [hf, hf]
        exact he h)
      obtain ⟨β, hβ, -⟩ := PureBraid.exists_conj_last u
      refine ⟨(MulAut.conjNormal β).toMonoidHom.comp ((inclSucc n).comp φ),
        (MulAut.conjNormal β).injective.comp ((inclSucc_injective n).comp hinj), fun s t x hx => ?_⟩
      rw [← hf s, ← hf t, ← hβ, ← Combing.inclSucc_A, ← hφ s t x hx]
      rfl

end FiniteTypeFoundations.CylinderLie
