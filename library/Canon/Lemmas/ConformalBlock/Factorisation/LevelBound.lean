/-
Highest forms exist only for weights of integrable type.
-/
import Canon.Lemmas.ConformalBlock.Factorisation.Extension

/-!
# The level bound

A form of highest weight `lam` at a new point vanishes unless `ℓ - m` is a natural number, where
`m` is the value of `lam` on the coroot of `E`: some power of `E t⁻¹` kills it, and one may descend
from it to the form itself.  So only the finitely many integrable weights of level `ℓ` occur in
the factorisation of conformal blocks.

## Main results

* `CFT.Propagation.IsHighestBlock.eq_zero_of_forall_ne`.
-/

noncomputable section

open scoped TensorProduct
open HahnSeries

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance] LieRing.ofAssociativeRing

namespace CFT.Propagation

open LieAlgebra

universe u uι

variable {g : Type u} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {ι : Type uι} [Fintype ι] [DecidableEq ι]
  {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  {ρ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (H i)}
  {O : Submodule ℂ (Option ι → LaurentSeries ℂ)} {b : LieSubalgebra ℂ g} {lam : g →ₗ[ℂ] ℂ}

/-- **The level bound.** A form of highest weight vanishes if `ℓ - m` is no natural number. -/
theorem IsHighestBlock.eq_zero_of_forall_ne (hO : IsExpansionIdeal O)
    (hlam : ∀ x ∈ b, ∀ y ∈ b, lam ⁅x, y⁆ = 0) {E F : g}
    (hE : ∀ x, ⁅E, ⁅E, x⁆⁆ = (-2 * κ E x) • E) (hEE : κ E E = 0) (hEF : κ E F ≠ 0)
    (hEb : E ∈ b) (hlamE : lam E = 0) {m : ℂ}
    (hFE : ⁅F, E⁆ ∈ b ∧ lam ⁅F, E⁆ = -m * κ E F) (hne : ∀ n : ℕ, ℓ - m ≠ n)
    (hnil : ∀ i (f : LaurentSeries ℂ) (w : H i), ∃ n, ((op (ρ i) f E) ^ n) w = 0)
    (hfin : ∃ T : Submodule ℂ (⨂[ℂ] i, H i), T.FG ∧ T ⊔ Submodule.span ℂ
      {w | ∃ (c : O) (x : g) (v : ⨂[ℂ] i, H i),
        VanishesBelow 2 (newPart O c) ∧ w = tupleAction ρ (oldPart O c) x v} = ⊤)
    (hjet : ∃ c ∈ O, VanishesBelow 2 (c none - HahnSeries.single (1 : ℤ) (1 : ℂ)))
    {φ : Module.Dual ℂ (⨂[ℂ] i, H i)} (hφ : IsHighestBlock ρ O b lam φ) : φ = 0 := by
  obtain ⟨V, _, _, ρV, w₀, Φ, hw₀, hJ, hΦv⟩ := hφ.exists_induced hO hlam
  obtain ⟨⟨N, hN⟩, hdown⟩ := hJ.exists_map_lowering_pow_eq_zero hO hE hEE hEF hnil hfin hjet
    (m := m) hw₀.kill (fun f hf => by rw [hw₀.op_eq hf hEb, hlamE, mul_zero, zero_smul])
    fun f hf => by rw [hw₀.op_eq hf hFE.1, hFE.2]
  induction N with
  | zero => rwa [pow_zero, Module.End.one_apply, hΦv] at hN
  | succ N ih => exact ih (hdown N (hne N) hN)

end CFT.Propagation
