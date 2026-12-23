/-
Integrable highest weight modules in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.Halves
import Canon.Lemmas.QuantumGroup.IntegrableForm
import Canon.Lemmas.QuantumGroup.Shapovalov
import Canon.Lemmas.QuantumGroup.ShapovalovNondegenerate
import Canon.Other.Proofs.QuantumGroup.ShapovalovForm
import Canon.Other.Proofs.QuantumGroup.HighestWeightTensor
import Canon.Other.Proofs.Lemmas.QuantumGroup.HighestWeightModule

/-!
# Integrable highest weight modules in the two parts of the library

The space of `V(λ)` of this library, a quotient of Lusztig's algebra `f`, is the module `V(λ)` of
the other part of the library, a quotient of the quantum group: both are quotients of `f` by the left ideal
of the powers `θ_i ^ (n i + 1)`. The isomorphism takes the generators to the operators `opE`,
`opF`, `opK`, `opKInv`, the integral forms to one another and the q-Shapovalov form to the
q-Shapovalov form.

## Main definitions

* `QuantumGroup.IntegrableModule.RootForm.ofOther`: the isomorphism.

## Main statements

* `QuantumGroup.IntegrableModule.RootForm.ofOther_E_smul`, `ofOther_F_smul`, `ofOther_K_smul`,
  `ofOther_K_neg_smul`: the generators.
* `QuantumGroup.IntegrableModule.RootForm.ofOther_mem_integralForm_iff`: the integral forms.
-/

noncomputable section

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The map `x ↦ x • v_λ` from `f` of the other part of the library. -/
def otherProj : Canon.NegativeHalf C.toOther →ₗ[RatFunc ℚ] IntegrableModule.RootForm C n :=
  (LinearMap.toSpanSingleton (LusztigAlgebraB C) (IntegrableModule.RootForm C n) (vector C n)).restrictScalars
      (RatFunc ℚ) ∘ₗ (LusztigAlgebraB.ofOther C).toLinearMap

/-- The value of `otherProj`. -/
theorem otherProj_apply (x : Canon.NegativeHalf C.toOther) :
    otherProj C n x = LusztigAlgebraB.ofOther C x • vector C n :=
  rfl

/-- Every vector is in the image of `otherProj`. -/
theorem otherProj_surjective : Function.Surjective (otherProj C n) := fun v => by
  obtain ⟨P, rfl⟩ := exists_smul_vector C n v
  exact ⟨(LusztigAlgebraB.ofOther C).symm P, by rw [otherProj_apply, AlgEquiv.apply_symm_apply]⟩

/-- The left ideals of the powers `θ_i ^ (n i + 1)` of the two parts of the library correspond. -/
theorem otherProj_eq_zero_iff (x : Canon.NegativeHalf C.toOther) :
    otherProj C n x = 0 ↔ x ∈ Canon.QuantumGroup.dominantKernel C.toOther n := by
  rw [otherProj_apply, smul_vector_eq_zero_iff]
  constructor
  · intro h
    obtain ⟨y, hy⟩ : ∃ y, LusztigAlgebraB.ofOther C x = y := ⟨_, rfl⟩
    rw [hy] at h
    obtain rfl : x = (LusztigAlgebraB.ofOther C).symm y := by
      rw [← hy, AlgEquiv.symm_apply_apply]
    clear hy
    induction h using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      refine Submodule.mem_iSup_of_mem i ?_
      rw [show (LusztigAlgebraB.ofOther C).symm (LusztigAlgebraB.theta C i ^ (n i + 1)) =
          Canon.NegativeHalf.theta i ^ (n i + 1) from
        (LusztigAlgebraB.ofOther C).injective (by simp)]
      exact Canon.VermaModule.pow_mem_powerIdeal i _
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha =>
      rw [smul_eq_mul, map_mul]
      refine Submodule.iSup_induction
        (motive := fun y => (LusztigAlgebraB.ofOther C).symm c * y ∈
          Canon.QuantumGroup.dominantKernel C.toOther n) _ ha (fun i y hy => ?_) (by simp)
        fun a b ha hb => by rw [mul_add]; exact add_mem ha hb
      obtain ⟨z, rfl⟩ := hy
      refine Submodule.mem_iSup_of_mem i ⟨(LusztigAlgebraB.ofOther C).symm c * z, ?_⟩
      simp [mul_assoc]
  · intro h
    refine Submodule.iSup_induction
      (motive := fun y => LusztigAlgebraB.ofOther C y ∈ relations C n) _ h (fun i y hy => ?_)
      (by simp) fun a b ha hb => by rw [map_add]; exact add_mem ha hb
    obtain ⟨z, rfl⟩ := hy
    rw [LinearMap.mulRight_apply, map_mul, map_pow, LusztigAlgebraB.ofOther_theta]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The module `V(λ)` of the other part of the library is the space of `V(λ)` of this library. -/
def ofOther : Canon.QuantumGroup.HighestWeightModule C.toOther n ≃ₗ[RatFunc ℚ]
    IntegrableModule.RootForm C n :=
  (LinearMap.quotKerEquivOfSurjective _
      Canon.QuantumGroup.projHighestWeight_surjective).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (Submodule.ext fun x => by
      rw [LinearMap.mem_ker, LinearMap.mem_ker, Canon.QuantumGroup.projHighestWeight_eq_zero_iff,
        otherProj_eq_zero_iff]) ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective _ (otherProj_surjective C n)

/-- The isomorphism on the image of `f`. -/
theorem ofOther_proj (x : Canon.NegativeHalf C.toOther) :
    ofOther C n (Canon.QuantumGroup.projHighestWeight C.toOther n x) =
      LusztigAlgebraB.ofOther C x • vector C n := by
  rw [ofOther, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    show (LinearMap.quotKerEquivOfSurjective _
        Canon.QuantumGroup.projHighestWeight_surjective).symm
        (Canon.QuantumGroup.projHighestWeight C.toOther n x) = Submodule.Quotient.mk x from
      (LinearEquiv.symm_apply_eq _).2 (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ x).symm,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

/-- The highest weight vectors correspond. -/
@[simp]
theorem ofOther_vector :
    ofOther C n (Canon.QuantumGroup.highestWeightVector C.toOther n) = vector C n := by
  rw [← Canon.QuantumGroup.projHighestWeight_one, ofOther_proj, map_one, one_smul]

/-- The generators `F_i` correspond. -/
theorem ofOther_F_smul (i : I) (v : Canon.QuantumGroup.HighestWeightModule C.toOther n) :
    ofOther C n ((Canon.QuantumGroup.F i :
        Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v) =
      opF C n i (ofOther C n v) := by
  obtain ⟨x, rfl⟩ := Canon.QuantumGroup.projHighestWeight_surjective v
  rw [← Canon.QuantumGroup.projHighestWeight_theta_mul, ofOther_proj, ofOther_proj, map_mul,
    LusztigAlgebraB.ofOther_theta, opF_smul_vector]

/-- The torus elements of the simple roots correspond. -/
theorem ofOther_K_smul (i : I) (v : Canon.QuantumGroup.HighestWeightModule C.toOther n) :
    ofOther C n ((Canon.QuantumGroup.Ki i :
        Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v) =
      opK C n i (ofOther C n v) := by
  obtain ⟨x, rfl⟩ := Canon.QuantumGroup.projHighestWeight_surjective v
  induction x using Canon.NegativeHalf.induction_left with
  | one =>
    rw [Canon.QuantumGroup.projHighestWeight_one,
      Canon.QuantumGroup.Ki_smul_highestWeightVector, map_smul, ofOther_vector, opK_vector]
    congr 1
    simp [pow_mul]
  | theta l x ih =>
    rw [Canon.QuantumGroup.projHighestWeight_theta_mul, Canon.QuantumGroup.Ki_eq, ← mul_smul,
      Canon.QuantumGroup.K_mul_F, smul_assoc, mul_smul, map_smul, ofOther_F_smul,
      ← Canon.QuantumGroup.Ki_eq, ih, ofOther_F_smul, opK_opF_general]
    congr 1
    have hc : C.toOther.rootLattice.coroot l (C.toOther.rootLattice.root i) = C.cartan l i :=
      C.toOther.rootLattice.coroot_root l i
    rw [hc, Units.val_zpow_eq_zpow_val, Canon.coe_qVar, CartanDatum.toOther_d]
    congr 2
    rw [CartanDatum.pairing, C.symm i l]
  | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  | smul c a ha => simp only [map_smul, smul_comm _ c, ha]

/-- The inverses of the torus elements of the simple roots correspond. -/
theorem ofOther_K_neg_smul (i : I) (v : Canon.QuantumGroup.HighestWeightModule C.toOther n) :
    ofOther C n ((Canon.QuantumGroup.K (-C.toOther.rootLattice.root i) :
        Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v) =
      opKInv C n i (ofOther C n v) := by
  have h := ofOther_K_smul C n i ((Canon.QuantumGroup.K (-C.toOther.rootLattice.root i) :
    Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v)
  rw [← mul_smul, Canon.QuantumGroup.Ki_eq, Canon.QuantumGroup.K_mul_K_neg, one_smul] at h
  rw [h, opKInv_opK]

/-- The generators `E_i` correspond. -/
theorem ofOther_E_smul (i : I) (v : Canon.QuantumGroup.HighestWeightModule C.toOther n) :
    ofOther C n ((Canon.QuantumGroup.E i :
        Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v) =
      opE C n i (ofOther C n v) := by
  obtain ⟨x, rfl⟩ := Canon.QuantumGroup.projHighestWeight_surjective v
  induction x using Canon.NegativeHalf.induction_left with
  | one => simp [opE_vector]
  | theta l x ih =>
    rw [Canon.QuantumGroup.projHighestWeight_theta_mul, ofOther_F_smul, ← mul_smul]
    by_cases h : i = l
    · subst h
      have h2 : (Canon.QuantumGroup.E i :
            Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) * Canon.QuantumGroup.F i =
          Canon.QuantumGroup.F i * Canon.QuantumGroup.E i + _ :=
        sub_eq_iff_eq_add'.1
          (Canon.QuantumGroup.E_mul_F_self (R := C.toOther.rootLattice) (q := Canon.qVar) i)
      rw [h2, add_smul, mul_smul, map_add, ofOther_F_smul, ih, smul_assoc, map_smul, sub_smul,
        map_sub, ofOther_K_smul, ofOther_K_neg_smul]
      rw [← eq_sub_iff_add_eq', eq_comm, opE_opF_sub_eq]
      simp
    · rw [Canon.QuantumGroup.E_mul_F_of_ne h, mul_smul, ofOther_F_smul, ih,
        opE_opF_of_ne C n (Ne.symm h)]
  | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  | smul c a ha => simp only [map_smul, smul_comm _ c, ha]

/-- The integral forms correspond. -/
theorem ofOther_mem_integralForm_iff (v : Canon.QuantumGroup.HighestWeightModule C.toOther n) :
    ofOther C n v ∈ integralForm C n ↔
      v ∈ Canon.QuantumGroup.integralHighestWeight C.toOther n := by
  constructor
  · intro hv
    obtain ⟨P, hP, hPv⟩ := exists_smul_vector_of_mem_dividedPowerSpan C n _ hv
    obtain ⟨x, rfl⟩ := (LusztigAlgebraB.ofOther C).surjective P
    refine ⟨x, (LusztigAlgebraB.ofOther_mem_integralForm_iff C x).1 hP, ?_⟩
    apply (ofOther C n).injective
    simpa [ofOther_proj] using hPv
  · rintro ⟨x, hx, rfl⟩
    rw [LinearMap.toAddMonoidHom_coe, ofOther_proj]
    exact smul_vector_mem_dividedPowerSpan C n _
      ((LusztigAlgebraB.ofOther_mem_integralForm_iff C x).2 hx)

end IntegrableModule.RootForm

end QuantumGroup

end
