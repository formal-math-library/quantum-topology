/-
The operators of a weight representation modulo the variable.
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Canon.Lemmas.DefectTQFT.FockRosly.Reduction
import Canon.Lemmas.QuantumGroup.HadicBraidingSeries
import Canon.Lemmas.QuantumGroup.HadicHighestGeneration

/-!
# The operators of a weight representation modulo the variable

Modulo `ħ` the operators of a weight representation satisfy the relations between a Cartan
subalgebra and Chevalley generators: the commutator of `E i` and `F i` is the quantum integer of
the value of the weight on the coroot, which is that value modulo `ħ`.

## Main results

* `DefectTQFT.FockRosly.constantCoeff_qInt`
* `DefectTQFT.FockRosly.exists_classicalOperators`
-/

open PowerSeries QuantumGroup QuantumGroup.HadicWeightRep

noncomputable section

namespace DefectTQFT.FockRosly

attribute [local instance] LieRing.ofAssociativeRing

/-- A quantum integer at `q ^ c` is the integer modulo `ħ`. -/
theorem constantCoeff_qInt (c : ℂ) (z : ℤ) :
    constantCoeff (qInt (hadicPow c) z) = (z : ℂ) := by
  have h : ∀ m : ℤ, constantCoeff ((hadicPow c ^ m : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) = 1 := fun m => by
    rw [← hadicPow_int_mul, constantCoeff_coe_hadicPow]
  rw [qInt, map_mul, map_sum, Finset.sum_congr rfl fun j _ => h _]
  rw [map_intCast, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ← Int.cast_natCast,
    ← Int.cast_mul, Int.sign_mul_natAbs]

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)] {M : HadicWeightRep Λ B α}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V}

/-- Linear maps on a reduction that agree on the images of the weight vectors are equal. -/
theorem IsReduction.hom_ext_weight (hπ : IsReduction π) {U : Type*} [AddCommGroup U] [Module ℂ U]
    {f g : V →ₗ[ℂ] U} (e : ∀ l, ∀ w ∈ weightSpace M.H l, f (π w) = g (π w)) : f = g := by
  refine hπ.hom_ext fun w => ?_
  have hw : w ∈ ⨆ l, weightSpace M.H l := by
    rw [M.iSup_weightSpace]
    exact Submodule.mem_top
  induction hw using Submodule.iSup_induction' with
  | mem l w hw => exact e l w hw
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]

/-- `K_μ` is one modulo `ħ`. -/
theorem map_K (μ : Module.Dual ℂ 𝔥) (w : M.M) : π (M.K μ w) = π w := by
  have hw : w ∈ ⨆ l, weightSpace M.H l := by
    rw [M.iSup_weightSpace]
    exact Submodule.mem_top
  induction hw using Submodule.iSup_induction' with
  | mem l w hw => rw [M.K_apply μ l w hw, map_smulₛₗ, constantCoeff_coe_hadicPow, one_smul]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]

/-- **The operators of a weight representation modulo `ħ`** and their relations. -/
theorem exists_classicalOperators (hπ : IsReduction π) (h : ι → 𝔥)
    (hh : ∀ i (l : Module.Dual ℂ 𝔥), corootForm B α i l = l (h i)) :
    ∃ (τ : 𝔥 →ₗ[ℂ] Module.End ℂ V) (E F : ι → Module.End ℂ V),
      ((∀ x w, π (M.H x w) = τ x (π w)) ∧ (∀ i w, π (M.E i w) = E i (π w)) ∧
        ∀ i w, π (M.F i w) = F i (π w)) ∧
      ((∀ x y, ⁅τ x, τ y⁆ = 0) ∧ (∀ x i, ⁅τ x, E i⁆ = α i x • E i) ∧
        (∀ x i, ⁅τ x, F i⁆ = -(α i x • F i)) ∧
        ∀ i j, ⁅E i, F j⁆ = if i = j then τ (h i) else 0) ∧
      ⨆ l ∈ Λ, ⨅ x, (τ x).eigenspace (l x) = ⊤ := by
  choose τ hτ using fun x => hπ.exists_end (M.H x)
  choose E hE using fun i => hπ.exists_end (M.E i)
  choose F hF using fun i => hπ.exists_end (M.F i)
  have hweight : ∀ {l w}, w ∈ weightSpace M.H l → ∀ x, τ x (π w) = l x • π w := fun hw x => by
    rw [← hτ, mem_weightSpace.1 hw, map_smulₛₗ, constantCoeff_C]
  refine ⟨{ toFun := τ
            map_add' := fun x y => hπ.hom_ext fun w => by simp [← hτ]
            map_smul' := fun c x => hπ.hom_ext fun w => by simp [← hτ, map_smulₛₗ] },
    E, F, ⟨hτ, hE, hF⟩, ⟨fun x y => ?_, fun x i => ?_, fun x i => ?_, fun i j => ?_⟩, ?_⟩
  · refine hπ.hom_ext_weight fun l w hw => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Ring.lie_def, LinearMap.sub_apply,
      Module.End.mul_apply, hweight hw, map_smul, LinearMap.zero_apply, smul_smul]
    rw [mul_comm, sub_self]
  · refine hπ.hom_ext fun w => ?_
    have e := congrArg π (LinearMap.congr_fun (M.lie_H_E x i) w)
    simpa [Ring.lie_def, hτ, hE] using e
  · refine hπ.hom_ext fun w => ?_
    have e := congrArg π (LinearMap.congr_fun (M.lie_H_F x i) w)
    simpa [Ring.lie_def, hτ, hF] using e
  · rcases eq_or_ne i j with rfl | hij
    · refine hπ.hom_ext_weight fun l w hw => ?_
      by_cases hw0 : w = 0
      · simp [hw0]
      obtain ⟨z, hz, -⟩ :=
        exists_int_reflect M i ((Submodule.ne_bot_iff _).2 ⟨w, hw, hw0⟩)
      have e := congrArg π (E_F_sub_F_E_apply M i hw hz)
      rw [map_smulₛₗ, constantCoeff_qInt, ← hz, hh, map_sub, hE, hF, hF, hE] at e
      simpa [Ring.lie_def, hweight hw] using e
    · refine hπ.hom_ext fun w => ?_
      have e := congrArg π (E_F_comm_apply M hij w)
      rw [hE, hF, hF, hE] at e
      simp [Ring.lie_def, hij, e]
  · refine eq_top_iff.2 fun v hv => ?_
    clear hv
    obtain ⟨w, rfl⟩ := hπ.surjective v
    have hw : w ∈ ⨆ l, weightSpace M.H l := by
      rw [M.iSup_weightSpace]
      exact Submodule.mem_top
    induction hw using Submodule.iSup_induction' with
    | mem l w hw =>
      by_cases hw0 : w = 0
      · simp [hw0]
      refine Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem
        (M.mem_of_weightSpace_ne_bot l ((Submodule.ne_bot_iff _).2 ⟨w, hw, hw0⟩)) ?_)
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.mem_iInf,
        Module.End.mem_eigenspace_iff]
      exact hweight hw
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb

end DefectTQFT.FockRosly
