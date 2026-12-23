/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumGroup.GTL.MatrixPoles
import Canon.QuantumGroup.Yangian.EigenvaluePoles
import Canon.QuantumGroup.Yangian.Poles.Sanity

/-!
# Tests for the poles of the eigenvalues of a Yangian module

* The two-dimensional evaluation module at `a` of the Yangian of `𝔰𝔩₂` has the one pole `a`; the
  zeros `a + ħ` and `a - ħ` of its eigenvalues are no poles.
* Poles of eigenvalues are poles of the `ξ_i(u)`, and at the parameter `0` there are none.
* On a finite-dimensional module they are all the poles of the `ξ_i(u)`.
* The poles of a submodule are poles of the module.
* The set is `QuantumGroup.Yangian.eigenvaluePoles`.
-/

noncomputable section

namespace YangianSpectrumTests

open ComparisonTheorems.YangianSpectrum QuantumGroup YangianEvalSlTwo

open QuantumGroup.Yangian hiding eigenvaluePoles

section General

variable {I : Type} {C : CartanDatum I} {ħ : ℂ} {V W : Type} [AddCommGroup V] [Module ℂ V]
  [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V] [AddCommGroup W] [Module ℂ W]
  [Module (Yangian C ħ) W] [IsScalarTower ℂ (Yangian C ħ) W]

/-- Every pole of an eigenvalue of `ξ_i(u)` is a pole of `ξ_i(u)`. -/
theorem eigenvaluePoles_subset_iUnion_xiPoles : eigenvaluePoles C ħ V ⊆ ⋃ i, xiPoles C ħ V i := by
  rintro z ⟨i, γ, v, hv, hγ, hz⟩
  refine Set.mem_iUnion.2 ⟨i, fun g hg => hz g fun n => ?_⟩
  have h := LinearMap.congr_fun (hg n) v
  refine (smul_eq_zero.1 (Eq.trans ?_ h)).resolve_right hv
  simp only [LinearRecurrence.starProd, Polynomial.sum, Finset.sum_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, hγ, smul_smul, smul_eq_mul, mul_assoc]

/-- **The source's set**: on a finite-dimensional module the poles of the eigenvalues are all the
poles of the operator-valued functions `ξ_i(u)`. -/
theorem eigenvaluePoles_eq_iUnion_xiPoles [Fintype I] [FiniteDimensional ℂ V] :
    eigenvaluePoles C ħ V = ⋃ i, xiPoles C ħ V i :=
  QuantumGroup.Yangian.eigenvaluePoles_eq_iUnion_xiPoles C ħ V

/-- At the parameter `0` the eigenvalues are `1` and have no poles. -/
theorem eigenvaluePoles_zero [Module (Yangian C 0) V] [IsScalarTower ℂ (Yangian C 0) V] :
    eigenvaluePoles C 0 V = ∅ := by
  simp [eigenvaluePoles, RationalSeries.poles_zero]

/-- An injective map of modules carries eigenvectors to eigenvectors. -/
theorem eigenvaluePoles_mono (f : V →ₗ[Yangian C ħ] W) (hf : Function.Injective f) :
    eigenvaluePoles C ħ V ⊆ eigenvaluePoles C ħ W := by
  rintro z ⟨i, γ, v, hv, hγ, hz⟩
  refine ⟨i, γ, f v, fun h => hv (hf (h.trans f.map_zero.symm)), fun r => ?_, hz⟩
  change xi C ħ i r • f v = _
  rw [← f.map_smul, show xi C ħ i r • v = γ r • v from hγ r, f.map_smul_of_tower]

/-- The poles of the eigenvalues are among their zeros and poles. -/
theorem eigenvaluePoles_subset_eigenvalueZerosPoles :
    eigenvaluePoles C ħ V ⊆ eigenvalueZerosPoles C ħ V :=
  fun _ ⟨i, γ, v, hv, hγ, hz⟩ => ⟨i, γ, v, hv, hγ, Or.inl hz⟩

/-- The set is the one of `QuantumGroup.Yangian.eigenvaluePoles`. -/
theorem eigenvaluePoles_eq : eigenvaluePoles C ħ V = QuantumGroup.Yangian.eigenvaluePoles C ħ V :=
  rfl

end General

variable {h a : ℂ}

/-- The evaluation module at `a` of the Yangian of `𝔰𝔩₂`, with the eigenvalues
`(u - a + ħ) / (u - a)` and `(u - a - ħ) / (u - a)`, has the one pole `a`. -/
theorem eigenvaluePoles_eval (hh : h ≠ 0) :
    eigenvaluePoles CartanDatum.slTwo h (Eval h a) = {a} := by
  refine (eigenvaluePoles_subset_iUnion_xiPoles.trans (Set.iUnion_subset fun i => ?_)).antisymm
    (Set.singleton_subset_iff.2 ⟨0, fun r => a ^ r • (1 : ℂ), topVector h a,
      fun e => by simpa using congrFun (show (![1, 0] : Fin 2 → ℂ) = 0 from e) 0, fun r => ?_, ?_⟩)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (YangianPolesTests.xiPoles_eval hh).le
  · refine (xiOp_eval_apply r (topVector h a)).trans ?_
    change _ = (a ^ r • (1 : ℂ)) • (![1, 0] : Fin 2 → ℂ)
    ext j
    fin_cases j <;> simp [topVector]
  · rw [show (fun r : ℕ => h * a ^ r • (1 : ℂ)) = fun r : ℕ => a ^ r • h from
      funext fun r => by simp [mul_comm], RationalSeries.Sanity.poles_geometric a hh]
    rfl

/-- The zero `a - ħ` of an eigenvalue of the evaluation module is no pole. -/
theorem sub_notMem_eigenvaluePoles_eval (hh : h ≠ 0) :
    a - h ∉ eigenvaluePoles CartanDatum.slTwo h (Eval h a) := by
  rw [eigenvaluePoles_eval hh, Set.mem_singleton_iff, sub_eq_self]
  exact hh

end YangianSpectrumTests

end
