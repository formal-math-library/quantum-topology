/-
The sewing element of a graded module and its contragredient.
-/
import Canon.Lemmas.ConformalBlock.Sewing.Contragredient
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The sewing element

For a graded module with finite-dimensional levels the identity of the level `d` is an element
`γ d` of the tensor product of the module with its contragredient.  The mode `n` on the first
factor of `γ (d + n)` and the mode `-n` on the second factor of `γ d` cancel; for the series
`∑ q ^ d γ d` this is the invariance used in sewing conformal blocks.

## Main definitions

* `LieAlgebra.Currents.Grading.tensorHom`: the tensor product as endomorphisms.

## Main results

* `LieAlgebra.Currents.Grading.tensorHom_injective`.
* `LieAlgebra.Currents.Grading.exists_sewing`: the elements `γ d` and their invariance.
-/

open Module Submodule TensorProduct

noncomputable section

namespace LieAlgebra.Currents.Grading

variable {k g M : Type*} [Field k] [LieRing g] [LieAlgebra k g] [AddCommGroup M] [Module k M]
  {κ : LinearMap.BilinForm k g} {ℓ : k} {J : Currents κ ℓ M} (G : J.Grading)

/-- A tensor of a vector and a bounded form as an endomorphism. -/
def tensorHom : M ⊗[k] G.boundedDual →ₗ[k] Module.End k M :=
  dualTensorHom k M M ∘ₗ (TensorProduct.comm k M (Module.Dual k M)).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id G.boundedDual.subtype

/-- The endomorphism of a pure tensor. -/
theorem tensorHom_tmul (m : M) (φ : G.boundedDual) (w : M) :
    G.tensorHom (m ⊗ₜ φ) w = (φ : Module.Dual k M) w • m := by
  simp [tensorHom]

/-- A tensor is determined by its endomorphism. -/
theorem tensorHom_injective : Function.Injective G.tensorHom := by
  classical
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro z hz
  let c := Module.Free.chooseBasis k M
  set e := TensorProduct.equivFinsuppOfBasisLeft (N := G.boundedDual) c
  suffices e z = 0 by simpa using this
  refine Finsupp.ext fun i => Subtype.ext <| LinearMap.ext fun w => ?_
  have hco : ∀ u : M ⊗[k] G.boundedDual, (e u i : Module.Dual k M) w = c.coord i (G.tensorHom u w) := by
    intro u
    induction u with
    | zero => simp
    | tmul m φ =>
      rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, tensorHom_tmul, map_smul,
        Submodule.coe_smul, LinearMap.smul_apply, Basis.coord_apply, smul_eq_mul, smul_eq_mul,
        mul_comm]
    | add a b ha hb => simp only [map_add, Finsupp.add_apply, Submodule.coe_add,
        LinearMap.add_apply, ha, hb]
  rw [hco, LinearMap.mem_ker.1 hz]
  simp

/-- A mode on the first factor composes on the left. -/
theorem tensorHom_rTensor (f : Module.End k M) (z : M ⊗[k] G.boundedDual) :
    G.tensorHom (f.rTensor G.boundedDual z) = f * G.tensorHom z := by
  induction z with
  | zero => simp
  | tmul m φ => exact LinearMap.ext fun w => by simp [tensorHom_tmul, Module.End.mul_apply]
  | add a b ha hb => simp only [map_add, ha, hb, mul_add]

/-- A contragredient mode on the second factor composes on the right, with a sign. -/
theorem tensorHom_lTensor (n : ℤ) (x : g) (z : M ⊗[k] G.boundedDual) :
    G.tensorHom ((G.dualMode n x).lTensor M z) = -(G.tensorHom z * J.mode (-n) x) := by
  induction z with
  | zero => simp
  | tmul m φ =>
    exact LinearMap.ext fun w => by
      simp [tensorHom_tmul, Module.End.mul_apply, dualMode_apply]
  | add a b ha hb => simp only [map_add, ha, hb, add_mul, neg_add]

/-- The projection on a finite-dimensional level is the endomorphism of a tensor. -/
theorem exists_tensorHom_eq_proj {d : ℤ} (hd : (G.level d).FG) :
    ∃ z, G.tensorHom z = G.proj d := by
  classical
  have : Module.Finite k (G.level d) := Module.Finite.iff_fg.2 hd
  let b := Module.finBasis k (G.level d)
  choose φ hφ hφb using fun i => G.exists_extend d (b.coord i)
  refine ⟨∑ i, (b i : M) ⊗ₜ ⟨φ i, G.dualLevel_le d (hφ i)⟩, G.ext_level fun e w hw => ?_⟩
  simp only [map_sum, LinearMap.sum_apply, tensorHom_tmul]
  rcases eq_or_ne e d with rfl | he
  · simp only [G.proj_of_mem hw, hφb _ ⟨w, hw⟩]
    have h := congrArg (G.level e).subtype (b.sum_repr ⟨w, hw⟩)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at h
    exact h
  · rw [G.proj_of_mem_ne hw he]
    exact Finset.sum_eq_zero fun i _ => by rw [hφ i e he w hw, zero_smul]

/-- **The sewing elements.**  For finite-dimensional levels there are `γ d` with endomorphism the
projection on the level `d`, and the mode `n` on the first factor of `γ (d + n)` plus the mode
`-n` on the second factor of `γ d` is zero. -/
theorem exists_sewing (hfin : ∀ d, (G.level d).FG) :
    ∃ γ : ℤ → M ⊗[k] G.boundedDual, (∀ d, G.tensorHom (γ d) = G.proj d) ∧
      ∀ n d x, (J.mode n x).rTensor G.boundedDual (γ (d + n)) +
        (G.contragredient.mode (-n) x).lTensor M (γ d) = 0 := by
  choose γ hγ using fun d => G.exists_tensorHom_eq_proj (hfin d)
  refine ⟨γ, hγ, fun n d x => G.tensorHom_injective ?_⟩
  rw [map_add, tensorHom_rTensor, hγ, map_zero,
    show G.contragredient.mode (-n) x = G.dualMode (-n) x from rfl, tensorHom_lTensor, hγ, neg_neg,
    G.mode_proj, add_neg_cancel]

end LieAlgebra.Currents.Grading
