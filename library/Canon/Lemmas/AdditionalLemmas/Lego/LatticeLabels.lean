/-
Labels of the edges of a cubic lattice which agree around the squares.
-/
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Labels of a lattice

If the edges of the lattice of integer triples carry labels in a group which agree along the two
ways around each square, then the labels are the differences of a function.

## Main results

* `AdditionalLemmas.Lego.exists_latticePotential`: the function.
-/

namespace AdditionalLemmas.Lego

variable {Γ : Type*} [Group Γ]

/-- **Labels of a lattice.** -/
theorem exists_latticePotential (b : Fin 3 → (Fin 3 → ℤ) → Γ)
    (hb : ∀ i j v, b i v * b j (v + Pi.single i 1) = b j v * b i (v + Pi.single j 1)) :
    ∃ f : (Fin 3 → ℤ) → Γ, ∀ i v, f (v + Pi.single i 1) = f v * b i v := by
  let β (i : Fin 3) : Equiv.Perm ((Fin 3 → ℤ) × Γ) :=
    { toFun := fun p => (p.1 + Pi.single i 1, p.2 * b i p.1)
      invFun := fun p => (p.1 - Pi.single i 1, p.2 * (b i (p.1 - Pi.single i 1))⁻¹)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hβ : ∀ i j, Commute (β i) (β j) := fun i j => Equiv.ext fun p => by
    refine Prod.ext ?_ ?_
    · exact add_right_comm p.1 (Pi.single j 1) (Pi.single i 1)
    · change p.2 * b j p.1 * b i _ = p.2 * b i p.1 * b j _
      rw [mul_assoc, mul_assoc]
      exact congrArg _ (hb j i p.1)
  have hfst : ∀ i (n : ℤ) p, ((β i ^ n) p).1 = p.1 + Pi.single i n := fun i n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro p
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih, Pi.single_add]
      change p.1 + Pi.single i 1 + _ = _
      abel
    | pred n ih =>
      intro p
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, Pi.single_sub]
      change p.1 - Pi.single i 1 + _ = _
      abel
  let F (v : Fin 3 → ℤ) : (Fin 3 → ℤ) × Γ := (β 0 ^ v 0 * β 1 ^ v 1 * β 2 ^ v 2) (0, 1)
  have hF : ∀ v, (F v).1 = v := fun v => by
    simp only [F, Equiv.Perm.mul_apply, hfst]
    funext k
    fin_cases k <;> simp
  have hstep : ∀ i v, F (v + Pi.single i 1) = β i (F v) := fun i v => by
    change _ = (β i * (β 0 ^ v 0 * β 1 ^ v 1 * β 2 ^ v 2)) (0, 1)
    refine congrArg (fun g : Equiv.Perm _ => g (0, 1)) ?_
    have h1 := ((hβ 1 0).zpow_right (v 0)).eq
    have h2 := (((hβ 2 0).zpow_right (v 0)).mul_right ((hβ 2 1).zpow_right (v 1))).eq
    fin_cases i
    · simp [add_comm (v 0), zpow_one_add, mul_assoc]
    · simp [add_comm (v 1), zpow_one_add, ← mul_assoc, h1]
    · simp [add_comm (v 2), zpow_one_add, ← mul_assoc] at h2 ⊢
      rw [h2]
  refine ⟨fun v => (F v).2, fun i v => ?_⟩
  beta_reduce
  rw [hstep]
  change _ * b i (F v).1 = _
  rw [hF]

end AdditionalLemmas.Lego
