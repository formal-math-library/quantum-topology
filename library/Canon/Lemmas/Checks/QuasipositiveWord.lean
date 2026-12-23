/-
Quasipositive braids as the braids of quasipositive words.
-/
import Canon.Braid.Quasipositive

/-!
# Quasipositive words

Rudolph defines quasipositivity with words: for arbitrary words `w₁, …, w_m` in the Artin
generators and their inverses the word `w₁ σ_{k(1)} w₁⁻¹ ⋯ w_m σ_{k(m)} w_m⁻¹` is quasipositive,
and a braid is quasipositive when such a word represents it. The braids are those of
`Braid.IsQuasipositive`.

## Main results

* `Checks.isQuasipositive_iff_exists_quasipositiveWord`.
-/

open Braid

namespace Checks

variable {n : ℕ}

/-- The quasipositive word `w₁ σ_{k(1)} w₁⁻¹ ⋯ w_m σ_{k(m)} w_m⁻¹` of a list of pairs
`(w_j, k(j))`. A letter is a generator with a flag, `true` for the generator and `false` for its
inverse. -/
def quasipositiveWord (l : List (List (Fin (n - 1) × Bool) × Fin (n - 1))) :
    List (Fin (n - 1) × Bool) :=
  l.flatMap fun p => p.1 ++ (p.2, true) :: FreeGroup.invRev p.1

/-- The braid of a quasipositive word is the product of the conjugates of generators. -/
theorem mk_quasipositiveWord (l : List (List (Fin (n - 1) × Bool) × Fin (n - 1))) :
    BraidGroup.mk n (FreeGroup.mk (quasipositiveWord l)) = (l.map fun p =>
      BraidGroup.mk n (FreeGroup.mk p.1) * BraidGroup.σ p.2 *
        (BraidGroup.mk n (FreeGroup.mk p.1))⁻¹).prod := by
  induction l with
  | nil => exact map_one _
  | cons p l ih =>
    have hσ : BraidGroup.σ p.2 = BraidGroup.mk n (FreeGroup.mk [(p.2, true)]) := rfl
    rw [List.map_cons, List.prod_cons, ← ih, hσ, ← map_inv, ← map_mul, ← map_mul, ← map_mul,
      FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk, FreeGroup.mul_mk]
    simp [quasipositiveWord]

/-- **A braid is quasipositive exactly when a quasipositive word represents it.** -/
theorem isQuasipositive_iff_exists_quasipositiveWord (β : BraidGroup n) :
    IsQuasipositive β ↔ ∃ l : List (List (Fin (n - 1) × Bool) × Fin (n - 1)),
      BraidGroup.mk n (FreeGroup.mk (quasipositiveWord l)) = β := by
  constructor
  · rintro ⟨l, rfl⟩
    have hw : ∀ b : BraidGroup n, ∃ w, BraidGroup.mk n (FreeGroup.mk w) = b := fun b => by
      obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective _ b
      obtain ⟨w, rfl⟩ := Quot.exists_rep x
      exact ⟨w, rfl⟩
    choose w hw using hw
    refine ⟨l.map fun p => (w p.1, p.2), ?_⟩
    simp only [mk_quasipositiveWord, List.map_map, Function.comp_def, hw]
  · rintro ⟨l, rfl⟩
    exact ⟨l.map fun p => (BraidGroup.mk n (FreeGroup.mk p.1), p.2), by
      rw [mk_quasipositiveWord, List.map_map]; rfl⟩

end Checks
