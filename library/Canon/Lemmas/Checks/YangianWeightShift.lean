/-
The generators of the Yangian shift the weights of a module by the simple roots.
-/
import Canon.QuantumGroup.Yangian.Poles

/-!
# Weights of Yangian modules

A weight `μ` of a module over the Yangian (`QuantumGroup.Yangian.weightSpace`) is given by its
values on the simple coroots, and `ξ_{i,0}` acts as `d_i α_i^∨`. With this convention the generators
`x^±_{j,r}` take the vectors of weight `μ` to vectors of weight `μ ± α_j`, where the simple root
`α_j` has the values `a_{ij}` on the simple coroots.

## Main results

* `x_smul_mem_weightSpace`: `x^±_{j,r}` shifts the weights by `± α_j`.
-/

namespace Checks.YangianWeightShift

open QuantumGroup QuantumGroup.Yangian

variable {I : Type*} {C : CartanDatum I} {ħ : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V]

/-- The vectors of weight `μ` are those that every `ξ_{i,0}` multiplies by `d_i μ_i`. -/
theorem mem_weightSpace_iff {μ : I → ℂ} {v : V} :
    v ∈ weightSpace C ħ V μ ↔ ∀ i, xi C ħ i 0 • v = ((C.d i : ℂ) * μ i) • v := by
  simp only [weightSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

/-- The commutator of `ξ_{i,0}` and `x^±_{j,r}`: `ξ_{i,0}` acts as `d_i α_i^∨`. -/
theorem xi_zero_mul_x (s : Bool) (i j : I) (r : ℕ) : xi C ħ i 0 * x C ħ s j r =
    x C ħ s j r * xi C ħ i 0 + (sgn s * C.pairing i j) • x C ħ s j r := by
  have h := RingQuot.mkAlgHom_rel ℂ (Rel.xi_zero_x (C := C) (ħ := ħ) s i j r)
  rw [Ring.lie_def, map_sub, map_mul, map_mul, map_smul] at h
  exact sub_eq_iff_eq_add'.mp h

/-- The generators `x^±_{j,r}` take the vectors of weight `μ` to vectors of weight `μ ± α_j`. -/
theorem x_smul_mem_weightSpace {μ : I → ℂ} {v : V} (hv : v ∈ weightSpace C ħ V μ) (s : Bool)
    (j : I) (r : ℕ) :
    x C ħ s j r • v ∈ weightSpace C ħ V fun i => μ i + sgn s * C.cartan i j := by
  rw [mem_weightSpace_iff] at hv ⊢
  intro i
  rw [← mul_smul, xi_zero_mul_x, add_smul, mul_smul, hv i, smul_comm (x C ħ s j r), smul_assoc,
    ← add_smul, CartanDatum.pairing]
  congr 1
  push_cast
  ring

end Checks.YangianWeightShift
