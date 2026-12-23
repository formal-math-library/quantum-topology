/-
The action of the restricted quantum group on the weight representations of the h-adic quantum
group of a reductive group.
-/
import Canon.Lemmas.Checks.QuantumGroupReps.Generators
import Canon.Lemmas.Checks.QuantumGroupReps.ReductiveForm
import Canon.Lemmas.QuantumGroup.HadicComparison
import Canon.Lemmas.QuantumGroup.HadicHighestGeneration
import Canon.QuantumGroup.FormalLusztigRep
import Canon.QuantumGroup.HadicComparison

/-!
# The action of the integral form on h-adic weight representations

Let `G` be a connected reductive group, given by its root datum.  On a weight representation of the
h-adic quantum group, given by the Drinfeld–Jimbo generators, Lusztig's integral form at
`q = exp ħ` acts in exactly one way with `E_i^(1) = E i`, `F_i^(1) = F i` and with `K_μ` acting as
`exp (ħ μ)`.

* `Checks.QuantumGroupReps.torus M h`: the action of `exp (ħ h)`, for `h` in the Lie algebra of the
  torus.
* `Checks.QuantumGroupReps.satisfiesRelations_hadic`: the Drinfeld–Jimbo relations.
* `Checks.QuantumGroupReps.existsUnique_action`: the action of the integral form.
-/

open PowerSeries TensorProduct QuantumGroup QuantumGroup.HadicWeightRep

noncomputable section

namespace Checks.QuantumGroupReps

/-- The series `q ^ n = exp (n ħ)` is the power of the parameter `exp ħ`. -/
theorem hadicPow_intCast (n : ℤ) : hadicPow n = formalParameter ^ n := by
  have h1 : hadicPow 1 = formalParameter := Units.ext (by
    change rescale (1 : ℂ) (exp ℂ) = exp ℂ
    rw [rescale_one, RingHom.id_apply])
  rw [← mul_one (n : ℂ), hadicPow_int_mul, h1]

section Torus

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)] (M : HadicWeightRep Λ B α)

/-- The action of `exp (ħ h)` on a weight representation, for `h` in the Cartan subalgebra: it
multiplies a vector of weight `l` by `q ^ l h`. -/
def torus (h : 𝔥) : Module.End ℂ⟦X⟧ M.M :=
  weightExtend M fun l => (hadicPow (l h) : ℂ⟦X⟧) • (weightSpace M.H l).subtype

variable {M} in
/-- The action of `exp (ħ h)` multiplies a vector of weight `l` by `q ^ l h`. -/
theorem torus_apply (h : 𝔥) {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l) :
    torus M h v = (hadicPow (l h) : ℂ⟦X⟧) • v := by
  rw [torus, weightExtend_apply M _ hv]
  rfl

/-- The action of `exp 0` is the identity. -/
theorem torus_zero : torus M 0 = 1 :=
  ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => by
    rw [torus_apply 0 hv, map_zero, hadicPow_zero, Units.val_one, one_smul, Module.End.one_apply]

/-- The actions of `exp (ħ h)` and `exp (ħ h')` compose to that of `exp (ħ (h + h'))`. -/
theorem torus_mul (h h' : 𝔥) : torus M h * torus M h' = torus M (h + h') :=
  ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => by
    rw [Module.End.mul_apply, torus_apply h' hv, map_smul, torus_apply h hv, torus_apply _ hv,
      smul_smul, map_add, hadicPow_add, Units.val_mul, mul_comm]

/-- Moving `exp (ħ h)` past `E i` gives the factor `q ^ α_i h`. -/
theorem torus_mul_E (h : 𝔥) (i : ι) :
    torus M h * M.E i = (hadicPow (α i h) : ℂ⟦X⟧) • (M.E i * torus M h) :=
  ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => by
    rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, torus_apply h hv,
      torus_apply h (E_mem_weightSpace M i hv), map_smul, smul_smul, LinearMap.add_apply,
      hadicPow_add, Units.val_mul, mul_comm]

/-- Moving `exp (ħ h)` past `F i` gives the factor `q ^ (-α_i h)`. -/
theorem torus_mul_F (h : 𝔥) (i : ι) :
    torus M h * M.F i = (hadicPow (-α i h) : ℂ⟦X⟧) • (M.F i * torus M h) :=
  ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => by
    rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, torus_apply h hv,
      torus_apply h (F_mem_weightSpace M i hv), map_smul, smul_smul, LinearMap.sub_apply,
      sub_eq_add_neg, hadicPow_add, Units.val_mul, mul_comm]

end Torus

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ))} [IsRootForm G B]

/-- The parameter `q_i = q ^ ((α_i, α_i) / 2)` is `q ^ d_i`. -/
theorem hadicPow_half_simpleRoot (i : I) :
    hadicPow (B (simpleRoot G i) (simpleRoot G i) / 2) = formalParameter ^ G.cartan.d i := by
  have h : B (simpleRoot G i) (simpleRoot G i) / 2 = ((G.cartan.d i : ℤ) : ℂ) := by
    rw [apply_simpleRoot_self, Int.cast_natCast, mul_div_cancel_left₀ _ two_ne_zero]
  rw [h, hadicPow_intCast, zpow_natCast]

/-- The pairing of a weight `x` with the simple root `α_i` for the form `B` is the pairing of the
root datum. -/
theorem pairing_simpleRoot (x : Λ) (i : I) :
    pairing B (weightForm x) (simpleRoot G i) = (G.rootPairing i x : ℂ) := by
  have hB : B (weightForm x) (simpleRoot G i) = B (simpleRoot G i) (weightForm x) :=
    (IsRootForm.isSymm (G := G) (B := B)).eq _ _
  rw [pairing, hB, IsRootForm.root_apply, add_self_div_two]

/-- The exponent of the quantum Serre relation is `1 - 2 (α_i, α_j) / (α_i, α_i)`. -/
theorem natCast_serreExp {i j : I} (hij : i ≠ j) : (G.cartan.serreExp i j : ℂ) =
    1 - 2 * pairing B (simpleRoot G i) (simpleRoot G j) /
      B (simpleRoot G i) (simpleRoot G i) := by
  have hd : (G.cartan.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (G.cartan.d_pos i).ne'
  have h1 : ((G.cartan.serreExp i j : ℤ) : ℂ) = ((1 - G.cartan.cartan i j : ℤ) : ℂ) :=
    congrArg _ (Int.toNat_of_nonneg (by linarith [G.cartan.cartan_nonpos i j hij]))
  rw [Int.cast_natCast] at h1
  rw [h1, pairing_simpleRoot, G.rootPairing_root, apply_simpleRoot_self, ← G.cartan.symm]
  push_cast
  field_simp

variable [DecidableEq I] (M : HadicWeightRep (weightForm (Λ := Λ)).range B (simpleRoot G))

/-- Linear maps that agree on the vectors whose weight is in the weight lattice are equal. -/
theorem ext_weightForm {P : Type*} [AddCommGroup P] [Module ℂ⟦X⟧ P] {f g : M.M →ₗ[ℂ⟦X⟧] P}
    (h : ∀ (x : Λ) (v : M.M), v ∈ weightSpace M.H (weightForm x) → f v = g v) : f = g :=
  ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => by
    by_cases hl : weightSpace M.H l = ⊥
    · rw [hl, Submodule.mem_bot] at hv
      rw [hv, map_zero, map_zero]
    · obtain ⟨x, rfl⟩ := M.mem_of_weightSpace_ne_bot l hl
      exact h x v hv

/-- `K (α_i)` is the action of `K_(d_i α_i^∨)`. -/
theorem K_simpleRoot (i : I) :
    M.K (simpleRoot G i) = torus M ((Int.castAddHom ℂ).comp (G.latticeDatum.root i)) :=
  ext_weightForm M fun x v hv => by
    rw [M.K_apply _ _ v hv, torus_apply _ hv, pairing_simpleRoot]
    rfl

/-- `K (-α_i)` is the action of `K_(-d_i α_i^∨)`. -/
theorem K_neg_simpleRoot (i : I) :
    M.K (-simpleRoot G i) = torus M ((Int.castAddHom ℂ).comp (-G.latticeDatum.root i)) :=
  ext_weightForm M fun x v hv => by
    rw [M.K_apply _ _ v hv, torus_apply _ hv, pairing_neg_right, pairing_simpleRoot,
      ← Int.cast_neg]
    rfl

/-- **The Drinfeld–Jimbo relations.**  The generators of the h-adic quantum group of a reductive
group satisfy the relations of Lusztig's integral form at `q = exp ħ`. -/
theorem satisfiesRelations_hadic :
    SatisfiesRelations G.latticeDatum formalParameter M.E M.F
      fun μ => torus M ((Int.castAddHom ℂ).comp μ) where
  K_zero := by rw [AddMonoidHom.comp_zero, torus_zero]
  K_mul μ ν := by rw [torus_mul, AddMonoidHom.comp_add]
  K_E μ i := by
    rw [torus_mul_E, ← hadicPow_intCast]
    rfl
  K_F μ i := by
    rw [torus_mul_F, ← hadicPow_intCast, Int.cast_neg]
    rfl
  E_F i := by
    have h := M.lie_E_F i i
    rwa [if_pos rfl, hadicPow_neg, hadicPow_half_simpleRoot, K_simpleRoot, K_neg_simpleRoot] at h
  E_F_of_ne i j hij := LinearMap.ext fun v => E_F_comm_apply M hij v
  serre_E i j hij := by
    rw [← hadicPow_half_simpleRoot (B := B)]
    exact M.serre_E i j hij _ (natCast_serreExp hij)
  serre_F i j hij := by
    rw [← hadicPow_half_simpleRoot (B := B)]
    exact M.serre_F i j hij _ (natCast_serreExp hij)

/-- **The action of Lusztig's integral form.**  On a weight representation of the h-adic quantum
group of a reductive group, Lusztig's integral form at `q = exp ħ` acts in exactly one way with
`E_i^(1)`, `F_i^(1)` acting as `E i`, `F i` and `K_μ` acting as `exp (ħ μ)`. -/
theorem existsUnique_action :
    ∃! ρ : RestrictedUq G.latticeDatum ℂ⟦X⟧ formalParameter →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ M.M,
      (∀ i, ρ (RestrictedUq.E _ _ _ i 1) = M.E i) ∧
      (∀ i, ρ (RestrictedUq.F _ _ _ i 1) = M.F i) ∧
      ∀ μ, ρ (RestrictedUq.K _ _ _ μ) = torus M ((Int.castAddHom ℂ).comp μ) := by
  refine existsUnique_algHom
    (A' := Module.End (FractionRing ℂ⟦X⟧) (FractionRing ℂ⟦X⟧ ⊗[ℂ⟦X⟧] M.M))
    (Uq.IsHadicEmbedding.fieldHom ℂ) ?_ (satisfiesRelations_hadic M) (fun i n => ?_)
    (Module.End.baseChangeHom ℂ⟦X⟧ (FractionRing ℂ⟦X⟧) M.M)
    (LinearMap.baseChangeHom_injective ℂ⟦X⟧ M.M (FractionRing ℂ⟦X⟧))
  · rw [Uq.IsHadicEmbedding.map_fieldHom_genericParameter]
    exact Units.ext (UhB.qFrac_one_val ℂ)
  · rw [isUnit_iff_constantCoeff, ← hadicPow_half_simpleRoot (B := B)]
    exact (constantCoeff_qFactorial_hadicPow_ne_zero _ n).isUnit

end Checks.QuantumGroupReps

end
