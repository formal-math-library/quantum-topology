/-
Conjugation by the generators of the quantum Weyl group.
-/
import Canon.Lemmas.QuantumGroup.PBW.BraidCompat
import Canon.Lemmas.QuantumGroup.QuantumWeyl.QuantumWeylT

/-!
# Conjugation by the generators of the quantum Weyl group

Conjugation by the operator `T_i = T''_{i,-1}` of the quantum Weyl group preserves the quantum
group: there is one automorphism `σ` of `U_q(𝔤)` such that `T_i (x v) = σ(x) T_i (v)` on every
finite-dimensional module that is the sum of its weight spaces, with the values on the generators
that Lusztig gives (37.1.3, with `e = -1`).

## Main statements

* `Checks.QuantumWeyl.exists_algEquiv_quantumWeylT`
-/

open Finsupp QuantumGroup QuantumGroup.Uq

namespace Checks.QuantumWeyl

universe w

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k]

/-- The quantum groups at `q` and at `q⁻¹` are isomorphic, with `K_μ` sent to `K_(-μ)`. -/
theorem exists_algEquiv_inv (q : kˣ) :
    ∃ φ : Uq k q⁻¹ (RootDatum.rootLattice C) ≃ₐ[k] Uq k q (RootDatum.rootLattice C),
      ∀ x, φ x = ofRootLatticeInv q (RootDatum.rootLattice C) x := by
  have h (p r : kˣ) (hp : r = p⁻¹) :
      ∃ ψ : Uq k r (RootDatum.rootLattice C) →ₐ[k] Uq k p (RootDatum.rootLattice C),
        (∀ i, ψ (E k r _ i) = E k p _ i) ∧ (∀ i, ψ (F k r _ i) = F k p _ i) ∧
          ∀ μ, ψ (K k r _ μ) = K k p _ (-μ) := by
    subst hp
    exact ⟨ofRootLatticeInv p _, ofRootLatticeInv_E p _, ofRootLatticeInv_F p _, fun μ => by
      rw [ofRootLatticeInv_K, rootSum_rootLattice_apply]⟩
  obtain ⟨ψ, hE, hF, hK⟩ := h q⁻¹ q (inv_inv q).symm
  have h1 : (ofRootLatticeInv q (RootDatum.rootLattice C)).comp ψ = AlgHom.id k _ := by
    ext x
    induction x using induction_on with
    | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes]
    | E i => rw [AlgHom.comp_apply, hE, ofRootLatticeInv_E, AlgHom.id_apply]
    | F i => rw [AlgHom.comp_apply, hF, ofRootLatticeInv_F, AlgHom.id_apply]
    | K μ =>
      rw [AlgHom.comp_apply, hK, ofRootLatticeInv_K, rootSum_rootLattice_apply, neg_neg,
        AlgHom.id_apply]
    | add a b ha hb => rw [map_add, ha, hb, map_add]
    | mul a b ha hb => rw [map_mul, ha, hb, map_mul]
  have h2 : ψ.comp (ofRootLatticeInv q (RootDatum.rootLattice C)) = AlgHom.id k _ := by
    ext x
    induction x using induction_on with
    | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes]
    | E i => rw [AlgHom.comp_apply, ofRootLatticeInv_E, hE, AlgHom.id_apply]
    | F i => rw [AlgHom.comp_apply, ofRootLatticeInv_F, hF, AlgHom.id_apply]
    | K μ =>
      rw [AlgHom.comp_apply, ofRootLatticeInv_K, rootSum_rootLattice_apply, hK, neg_neg,
        AlgHom.id_apply]
    | add a b ha hb => rw [map_add, ha, hb, map_add]
    | mul a b ha hb => rw [map_mul, ha, hb, map_mul]
  exact ⟨AlgEquiv.ofAlgHom _ ψ h1 h2, fun _ => rfl⟩

variable [Fintype I] [DecidableEq I]

/-- **Conjugation by `T_i` preserves the quantum group.** There is an automorphism `σ` of
`U_q(𝔤)` with `T_i (x v) = σ(x) T_i (v)` on every finite-dimensional weight module. It sends `E_i`
to `-F_i K_i⁻¹`, `F_i` to `-K_i E_i`, `K_μ` to `K_(s_i μ)` and, for `j ≠ i` and `r = -a_ij`, `E_j`
to `∑_s (-1)^s q_i^s E_i^(r-s) E_j E_i^(s)` and `F_j` to
`∑_s (-1)^s q_i^(-s) F_i^(s) F_j F_i^(r-s)`. -/
theorem exists_algEquiv_quantumWeylT (hC : C.IsFiniteType) {q : kˣ}
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    ∃ σ : Uq k q (RootDatum.rootLattice C) ≃ₐ[k] Uq k q (RootDatum.rootLattice C),
      (∀ (M : Type w) [AddCommGroup M] [Module k M] [Module (Uq k q (RootDatum.rootLattice C)) M]
        [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M] [FiniteDimensional k M],
        ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤ → ∀ x (v : M),
          quantumWeylT q (RootDatum.rootLattice C) M i (x • v) =
            σ x • quantumWeylT q (RootDatum.rootLattice C) M i v) ∧
      σ (E k q _ i) = -(F k q _ i * K k q _ (single i (-1))) ∧
      σ (F k q _ i) = -(K k q _ (single i 1) * E k q _ i) ∧
      (∀ μ, σ (K k q _ μ) = K k q _ (C.rootLatticeReflection i μ)) ∧
      ∀ j, j ≠ i →
        σ (E k q _ j) = ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
          ((-1 : k) ^ s * (((q ^ C.d i) ^ s : kˣ) : k)) •
            (dividedPowerB (q ^ C.d i) (E k q _ i) ((-C.cartan i j).toNat - s) * E k q _ j *
              dividedPowerB (q ^ C.d i) (E k q _ i) s) ∧
        σ (F k q _ j) = ∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
          ((-1 : k) ^ s * (((q ^ C.d i) ^ (-(s : ℤ)) : kˣ) : k)) •
            (dividedPowerB (q ^ C.d i) (F k q _ i) s * F k q _ j *
              dividedPowerB (q ^ C.d i) (F k q _ i) ((-C.cartan i j).toNat - s)) := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_inv (C := C) q
  have hq' : ∀ n : ℕ, n ≠ 0 → q⁻¹ ^ n ≠ 1 := fun n hn h =>
    hq n hn (by rwa [inv_pow, inv_eq_one] at h)
  have hE (j : I) : φ.symm (E k q _ j) = E k q⁻¹ _ j := by
    rw [AlgEquiv.symm_apply_eq, hφ, ofRootLatticeInv_E]
  have hF (j : I) : φ.symm (F k q _ j) = F k q⁻¹ _ j := by
    rw [AlgEquiv.symm_apply_eq, hφ, ofRootLatticeInv_F]
  have hK (μ : I →₀ ℤ) : φ.symm (K k q _ μ) = K k q⁻¹ _ (-μ) := by
    rw [AlgEquiv.symm_apply_eq, hφ, ofRootLatticeInv_K, rootSum_rootLattice_apply, neg_neg]
  refine ⟨(φ.symm.trans (braid k q⁻¹ hC hq' i)).trans φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro M _ _ _ _ _ hsup x v
    obtain ⟨P, hP⟩ := exists_isSl2WeightModule (C := C) (M := M) hq hsup i
    let ρ : Uq k q⁻¹ (RootDatum.rootLattice C) →ₐ[k] Module.End k M :=
      (Algebra.lsmul k k M).comp (ofRootLatticeInv q (RootDatum.rootLattice C))
    have hρ (y : Uq k q⁻¹ (RootDatum.rootLattice C)) (m : M) : ρ y m = φ y • m := by
      rw [hφ]; rfl
    have hρE : ρ (E k q⁻¹ _ i) = Algebra.lsmul k k M (E k q (RootDatum.rootLattice C) i) := by
      rw [AlgHom.comp_apply, ofRootLatticeInv_E]
    have hρF : ρ (F k q⁻¹ _ i) = Algebra.lsmul k k M (F k q (RootDatum.rootLattice C) i) := by
      rw [AlgHom.comp_apply, ofRootLatticeInv_F]
    have hρK (ν : I →₀ ℤ) :
        ρ (K k q⁻¹ _ ν) = Algebra.lsmul k k M (K k q (RootDatum.rootLattice C) (-ν)) := by
      rw [AlgHom.comp_apply, ofRootLatticeInv_K, rootSum_rootLattice_apply]
    have h := LinearMap.congr_fun (braidElt_mul_map_eq_map_braid (ρ := ρ) hC hq' i
      (P := fun _ => P) (by
        rw [hρE, hρF, hρK, hρK, inv_pow, ← single_neg, ← single_neg, neg_neg]
        exact hP.inv) (φ.symm x)) v
    have hT : braidElt (q⁻¹ ^ C.d i) (dividedPowerB (q⁻¹ ^ C.d i) (ρ (E k q⁻¹ _ i)))
        (dividedPowerB (q⁻¹ ^ C.d i) (ρ (F k q⁻¹ _ i))) P =
        quantumWeylT q (RootDatum.rootLattice C) M i := by
      rw [quantumWeylT_eq_braidElt hq hsup i hP, hρE, hρF, inv_pow]
      congr 1 <;> exact funext fun n => dividedPower_inv _ _ n
    rw [hT, Module.End.mul_apply, Module.End.mul_apply, hρ, hρ, AlgEquiv.apply_symm_apply] at h
    exact h
  · rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hE, braid_E, braidE, if_pos rfl, map_neg,
      map_mul, hφ, hφ, ofRootLatticeInv_F, ofRootLatticeInv_K, rootSum_rootLattice_apply,
      single_neg]
  · rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hF, braid_F, braidF, if_pos rfl, map_neg,
      map_mul, hφ, hφ, ofRootLatticeInv_E, ofRootLatticeInv_K, rootSum_rootLattice_apply,
      ← single_neg, neg_neg]
  · intro μ
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hK, braid_K, hφ, ofRootLatticeInv_K,
      rootSum_rootLattice_apply, map_neg, neg_neg]
  · intro j hj
    have hd (p : Uq k q⁻¹ (RootDatum.rootLattice C)) (n : ℕ) :
        φ (dividedPowerB (q⁻¹ ^ C.d i) p n) = dividedPowerB (q ^ C.d i) (φ p) n := by
      rw [inv_pow, dividedPower_inv]
      exact map_dividedPower _ p φ.toAlgHom n
    constructor
    · rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hE, braid_E, braidE_eq_sum hq' hj, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, map_mul, map_mul, hd, hd, hφ, hφ, ofRootLatticeInv_E, ofRootLatticeInv_E,
        inv_pow, inv_zpow', neg_neg, zpow_natCast]
    · rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hF, braid_F, braidF_eq_sum hq' hj, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, map_mul, map_mul, hd, hd, hφ, hφ, ofRootLatticeInv_F, ofRootLatticeInv_F,
        inv_pow, inv_zpow']

end Checks.QuantumWeyl
