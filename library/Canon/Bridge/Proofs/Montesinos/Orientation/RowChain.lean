/-
The chain of reflections below a representation of a row group.
-/
import Canon.Bridge.Proofs.Montesinos.Orientation.RowLifts

/-!
# The chain of reflections below a representation

The permutations of the fibred boundary act on the line.  A representation of a row group that
carries the tops into reversing involutions and the twist to a translation lies over a chain of
reflections, and when the twist goes to the unit translation it has infinite order.

## Main definitions

* `FibredBoundary.baseAction`

## Main results

* `FibredBoundary.exists_chain_of_hom`
* `FibredBoundary.twist_zpow_injective`
-/

noncomputable section

open Diagram.RowGroup (top twist)

namespace FibredBoundary

variable (κ : ℝ) (ξ : Line)

/-- The action of the group on the line below. -/
def baseAction : group κ ξ →* Equiv.Perm Line where
  toFun g :=
    { toFun := fun x => ((g : Equiv.Perm (Line × ℝ)) (x, 0)).1
      invFun := fun x => ((g⁻¹ : group κ ξ) : Equiv.Perm (Line × ℝ)) (x, 0) |>.1
      left_inv := fun x => by
        obtain ⟨L, hL⟩ := g.2
        simp only [Subgroup.coe_inv, (hL.inv κ ξ).1, hL.1, inv_smul_smul]
      right_inv := fun x => by
        obtain ⟨L, hL⟩ := g.2
        simp only [Subgroup.coe_inv, (hL.inv κ ξ).1, hL.1, smul_inv_smul] }
  map_one' := Equiv.ext fun x => rfl
  map_mul' g g' := Equiv.ext fun x => by
    obtain ⟨L, hL⟩ := g.2
    simp only [Equiv.coe_fn_mk, Equiv.Perm.mul_apply, Subgroup.coe_mul, hL.1]

/-- The action on the line of a permutation over `L` is that of `L`. -/
theorem baseAction_apply {g : group κ ξ} {L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} (hg : IsOver κ ξ g L)
    (x : Line) : baseAction κ ξ g x = L • x :=
  hg.1 (x, 0)

/-- Translations of the fibres act trivially on the line. -/
theorem baseAction_shift (s : ℝ) : baseAction κ ξ (shift κ ξ s) = 1 :=
  Equiv.ext fun _ => rfl

/-- The translations by different numbers differ. -/
theorem shift_injective : Function.Injective (shift κ ξ) := fun s t h => by
  have e := congrArg (fun g : group κ ξ => ((g : Equiv.Perm (Line × ℝ)) (ξ, 0)).2) h
  simpa [shift, translation_apply] using e

variable {κ ξ} {c : List (ℤ × ℤ)}

/-- **The chain below a representation.** -/
theorem exists_chain_of_hom (hc : 0 < c.length) (hq : ∀ j : Fin c.length, 1 ≤ c[j].2)
    (ρ : Diagram.RowGroup c →* group κ ξ)
    (hρ : ∀ j : Fin c.length, ρ (top j) ∈ (involutions κ ξ).carrier) {η : ℝ}
    (hη : ρ (twist c) = shift κ ξ η) :
    ∃ (L : ℕ → (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ) (P : ℕ → Line × Line) (q : ℕ → ℕ),
      IsReflectionChain c.length L P q ∧ (∀ j : Fin c.length, (q j : ℤ) = c[j].2) ∧
        ∀ j : Fin c.length, IsOver κ ξ (ρ (top j)) (L j) := by
  choose L₀ hL₀ hd₀ using fun j : Fin c.length => (hρ j).2
  have hinv : ∀ (j : Fin c.length) (x : Line), L₀ j • L₀ j • x = x := fun j x => by
    have e := ((hL₀ j).mul κ ξ (hL₀ j)).1 (x, 0)
    rw [← Subgroup.coe_mul, (hρ j).1, mul_smul] at e
    exact e.symm
  choose x₀ y₀ hne₀ hfix₀ using fun j => exists_fixed_line_pair (L₀ j) (hd₀ j)
  set idx : ℕ → Fin c.length := fun j => ⟨j % c.length, Nat.mod_lt _ hc⟩ with hidx
  have hidx' : ∀ j : Fin c.length, idx j = j := fun j => Fin.ext (Nat.mod_eq_of_lt j.2)
  have hper : ∀ j, idx (j + c.length) = idx j := fun j => Fin.ext (Nat.add_mod_right j _)
  have hsucc : ∀ j, Diagram.rowSucc c (idx j) = idx (j + 1) := fun j =>
    Fin.ext (Nat.mod_add_mod j c.length 1)
  set q : ℕ → ℕ := fun j => (c[idx j].2).toNat with hqdef
  have hq' : ∀ j, ((q j : ℕ) : ℤ) = c[idx j].2 := fun j =>
    Int.toNat_of_nonneg (by linarith [hq (idx j)])
  refine ⟨fun j => L₀ (idx j), fun j => (x₀ (idx j), y₀ (idx j)), q,
    ⟨fun j => ⟨hd₀ _, hinv _, ((hfix₀ _ _).2 (Or.inl rfl)), ((hfix₀ _ _).2 (Or.inr rfl))⟩,
      fun j => hne₀ _, fun j => by have := hq' j; have := hq (idx j); omega,
      fun j x => ?_, fun j => by simp only [hqdef, hper, and_self]⟩,
    fun j => by rw [hq' j, hidx' j], fun j => by dsimp only; rw [hidx' j]; exact hL₀ j⟩
  have e : (ρ (top (idx j)) * ρ (top (idx (j + 1)))) ^ q j = shift κ ξ (c[idx j].1 * η) := by
    rw [← map_mul, ← zpow_natCast, hq', ← map_zpow, ← hsucc,
      Diagram.RowGroup.top_mul_top_zpow, map_zpow, hη, shift_zpow]
  have h1 := (((hL₀ (idx j)).mul κ ξ (hL₀ (idx (j + 1)))).pow (q j)).1 (x, 0)
  rw [← Subgroup.coe_mul, ← SubmonoidClass.coe_pow, e] at h1
  rw [rotate_iterate]
  exact h1.symm

/-- When the twist goes to the unit translation it has infinite order. -/
theorem twist_zpow_injective (ρ : Diagram.RowGroup c →* group κ ξ)
    (hη : ρ (twist c) = fibre κ ξ) : Function.Injective fun n : ℤ => twist c ^ n := fun a b h => by
  have e := congrArg ρ h
  simp only [map_zpow, hη, fibre, shift_zpow, mul_one] at e
  exact_mod_cast shift_injective κ ξ e

end FibredBoundary

end
