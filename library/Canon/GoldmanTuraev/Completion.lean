/-
The completion of a module for a decreasing family of submodules.
-/
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Completion for a filtration

## Main definitions

* `GoldmanTuraev.filtrationCompletion F`: the inverse limit `lim M ⧸ F m`.
* `GoldmanTuraev.filtrationCompletion.filtration F`: its filtration by the kernels of the
  projections.
-/

namespace GoldmanTuraev

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The **completion** `lim M ⧸ F m` of a module for a family of submodules `F m`, decreasing in
`m`: the families of residues such that any two levels have a common representative.

See more: akkn-goldman-turaev-lie p.26
Convention: the completion as a module, its filtration being `filtrationCompletion.filtration F`; a generalisation to any `M` and family `F`: for a decreasing one, as the powers of the augmentation ideal, common representatives mean that the higher residue maps to the lower, so this is `lim M/F m`. -/
def filtrationCompletion (F : ℕ → Submodule R M) : Submodule R ((m : ℕ) → M ⧸ F m) where
  carrier := {s | ∀ m m', ∃ a, (F m).mkQ a = s m ∧ (F m').mkQ a = s m'}
  zero_mem' m m' := ⟨0, map_zero _, map_zero _⟩
  add_mem' {s t} hs ht m m' := by
    obtain ⟨a, ha, ha'⟩ := hs m m'
    obtain ⟨b, hb, hb'⟩ := ht m m'
    exact ⟨a + b, by rw [map_add, ha, hb]; rfl, by rw [map_add, ha', hb']; rfl⟩
  smul_mem' r s hs m m' := by
    obtain ⟨a, ha, ha'⟩ := hs m m'
    exact ⟨r • a, by rw [map_smul, ha]; rfl, by rw [map_smul, ha']; rfl⟩

/-- The **filtration** of the completion: its `p`-th submodule is the kernel of the projection
onto `M ⧸ F p`.

See more: akkn-goldman-turaev-lie p.26
Convention: any module and family `F` are allowed, as for the completion; for a decreasing family this filtration is decreasing. -/
def filtrationCompletion.filtration (F : ℕ → Submodule R M) (p : ℕ) :
    Submodule R (filtrationCompletion F) :=
  LinearMap.ker ((LinearMap.proj p).comp (filtrationCompletion F).subtype)

/-- The image of an element of the module in the completion. -/
def filtrationCompletion.of (F : ℕ → Submodule R M) : M →ₗ[R] filtrationCompletion F :=
  (LinearMap.pi fun m => (F m).mkQ).codRestrict _ fun a _ _ => ⟨a, rfl, rfl⟩

end GoldmanTuraev
