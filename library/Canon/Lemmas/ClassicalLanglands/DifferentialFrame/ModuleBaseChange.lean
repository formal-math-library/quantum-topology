/-
Localisation of modules over a ring with a differential frame.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CharacteristicLocalization
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Lift
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Localisations of modules over differential frames exist

For compatible frames along a localisation `R → R'` and a module `M` over `D`, the module
`R' ⊗[R] M` with `∂(b ⊗ m) = ∂b ⊗ m + b ⊗ ∂m` is a module over `D'` localising `M`.

## Main results

* `DifferentialFrame.IsFrameLocalization.exists_isModuleLocalization`.
-/

noncomputable section

open TensorProduct

universe u v

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)

theorem coeff_der_eq_commutator (i : Fin n) (f : R) :
    Φ.coeff (Φ.der i f) = Φ.op i * Φ.coeff f - Φ.coeff f * Φ.op i := by
  rw [Φ.op_coeff, add_sub_cancel_left]

/-- The derivations of a frame commute. -/
theorem der_comm (i j : Fin n) (f : R) : Φ.der i (Φ.der j f) = Φ.der j (Φ.der i f) := by
  refine Φ.coeff_injective ?_
  simp only [coeff_der_eq_commutator, mul_sub, sub_mul, ← mul_assoc, (Φ.op_commute i j).eq]
  rw [mul_assoc (Φ.coeff f) (Φ.op j) (Φ.op i), ← (Φ.op_commute i j).eq,
    mul_assoc (Φ.coeff f) (Φ.op i) (Φ.op j)]
  abel

namespace IsFrameLocalization

variable {Φ} {R' : Type u} {D' : Type v} [CommRing R'] [Ring D'] [Algebra R R'] {S : Submonoid R}
  {Ψ : DifferentialFrame R' D' n} {ψ : D →+* D'} (h : IsFrameLocalization S Φ Ψ ψ)

include h in
/-- The derivations of the frame of the localisation extend those of the frame. -/
theorem der_algebraMap (i : Fin n) (f : R) :
    Ψ.der i (algebraMap R R' f) = algebraMap R R' (Φ.der i f) := by
  refine Ψ.coeff_injective ?_
  rw [coeff_der_eq_commutator, ← h.map_op, ← h.map_coeff, ← h.map_coeff, ← map_mul, ← map_mul,
    ← map_sub, coeff_der_eq_commutator]

section Module

variable {M : Type u} [AddCommGroup M] [Module D M] [Module R M]
  (hsmul : ∀ (r : R) (m : M), r • m = Φ.coeff r • m)

/-- The lifts of the derivations on `R' ⊗ M`. -/
def baseChangeOp (i : Fin n) : AddMonoid.End (R' ⊗[R] M) :=
  liftAddHom
    (AddMonoidHom.mk' (fun b => AddMonoidHom.mk'
        (fun m => Ψ.der i b ⊗ₜ[R] m + b ⊗ₜ[R] (Φ.op i • m))
        fun m m' => by rw [tmul_add, smul_add, tmul_add]; abel)
      fun b b' => AddMonoidHom.ext fun m => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, add_tmul]
        abel)
    fun r b m => by
      simp only [AddMonoidHom.mk'_apply]
      rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h.der_algebraMap,
        hsmul r m, ← mul_smul, Φ.op_coeff, add_smul, mul_smul, ← hsmul r m, ← hsmul r (Φ.op i • m),
        ← hsmul (Φ.der i r) m, tmul_add,
        ← smul_tmul r, ← smul_tmul (Φ.der i r), add_tmul, mul_comm b, ← Algebra.smul_def,
        ← Algebra.smul_def, ← Algebra.smul_def, ← smul_tmul r b]
      abel

theorem baseChangeOp_tmul (i : Fin n) (b : R') (m : M) :
    h.baseChangeOp hsmul i (b ⊗ₜ[R] m) = Ψ.der i b ⊗ₜ[R] m + b ⊗ₜ[R] (Φ.op i • m) :=
  rfl

theorem baseChangeOp_commute (i j : Fin n) :
    Commute (h.baseChangeOp hsmul i) (h.baseChangeOp hsmul j) := by
  refine AddMonoidHom.ext fun x => ?_
  show h.baseChangeOp hsmul i (h.baseChangeOp hsmul j x) =
    h.baseChangeOp hsmul j (h.baseChangeOp hsmul i x)
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b m =>
    simp only [baseChangeOp_tmul, map_add, Ψ.der_comm i j, ← mul_smul, (Φ.op_commute i j).eq]
    abel

theorem baseChangeOp_rule (i : Fin n) (c : R') :
    h.baseChangeOp hsmul i * Module.toAddMonoidEnd R' (R' ⊗[R] M) c =
      Module.toAddMonoidEnd R' (R' ⊗[R] M) c * h.baseChangeOp hsmul i +
        Module.toAddMonoidEnd R' (R' ⊗[R] M) (Ψ.der i c) :=
  AddMonoidHom.ext fun x => by
    show h.baseChangeOp hsmul i (c • x) = c • h.baseChangeOp hsmul i x + Ψ.der i c • x
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero, add_zero]
    | add x y hx hy =>
      simp only [smul_add, map_add, hx, hy]
      abel
    | tmul b m =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, baseChangeOp_tmul, smul_add,
        Derivation.leibniz, add_tmul, mul_comm b]
      abel

/-- The action of `D'` on `R' ⊗ M`. -/
def baseChangeAction : D' →+* AddMonoid.End (R' ⊗[R] M) :=
  Ψ.lift (Module.toAddMonoidEnd R' (R' ⊗[R] M)) (h.baseChangeOp hsmul)
    (h.baseChangeOp_commute hsmul) (h.baseChangeOp_rule hsmul)

theorem baseChangeAction_coeff (c : R') (x : R' ⊗[R] M) :
    h.baseChangeAction hsmul (Ψ.coeff c) x = c • x := by
  rw [baseChangeAction, lift_coeff]
  rfl

theorem baseChangeAction_op (i : Fin n) (x : R' ⊗[R] M) :
    h.baseChangeAction hsmul (Ψ.op i) x = h.baseChangeOp hsmul i x := by
  rw [baseChangeAction, lift_op]

end Module

include h in
/-- Every module over `D` has a localisation over the frame of the localisation. -/
theorem exists_isModuleLocalization (M : Type u) [AddCommGroup M] [Module D M] :
    ∃ (M' : Type u) (_ : AddCommGroup M') (_ : Module D' M') (ℓ : M →+ M'),
      IsModuleLocalization S Φ Ψ ψ ℓ := by
  let _ : Module R M := Module.compHom M Φ.coeff
  have hsmul : ∀ (r : R) (m : M), r • m = Φ.coeff r • m := fun _ _ => rfl
  have := h.isLocalization
  let _ : Module D' (R' ⊗[R] M) := Module.compHom _ (h.baseChangeAction hsmul)
  have hcoeff : ∀ (c : R') (x : R' ⊗[R] M), Ψ.coeff c • x = c • x :=
    h.baseChangeAction_coeff hsmul
  have hop : ∀ i (x : R' ⊗[R] M), Ψ.op i • x = h.baseChangeOp hsmul i x :=
    h.baseChangeAction_op hsmul
  let ℓ : M →ₗ[R] R' ⊗[R] M := TensorProduct.mk R R' M 1
  have hℓ : IsLocalizedModule S ℓ :=
    (isLocalizedModule_iff_isBaseChange S R' ℓ).2 (TensorProduct.isBaseChange R M R')
  refine ⟨R' ⊗[R] M, inferInstance, inferInstance, ℓ.toAddMonoidHom,
    { toIsFrameLocalization := h, map_smul := fun P m => ?_, surj := fun y => ?_,
      exists_of_eq_zero := fun m hm => ?_ }⟩
  · show ℓ (P • m) = ψ P • ℓ m
    induction P using Φ.operator_induction with
    | add P Q hP hQ => rw [add_smul, map_add, hP, hQ, map_add, add_smul]
    | mono c α =>
      rw [map_mul, mul_smul, mul_smul, h.map_coeff, hcoeff, ← hsmul c, map_smul,
        algebraMap_smul]
      congr 1
      induction hd : α.degree generalizing α m with
      | zero =>
        rw [(Finsupp.degree_eq_zero_iff α).1 hd, opMonomial_zero, map_one, one_smul, one_smul]
      | succ d ih =>
        obtain ⟨β, i, rfl⟩ := exists_eq_add_single (α := α) (by rintro rfl; simp at hd)
        rw [map_add, Finsupp.degree_single] at hd
        rw [opMonomial_add, opMonomial_single, map_mul, mul_smul, mul_smul, ih _ β (by omega),
          h.map_op, hop]
        congr 1
        show ℓ (Φ.op i • m) = h.baseChangeOp hsmul i ((1 : R') ⊗ₜ[R] m)
        rw [baseChangeOp_tmul, Derivation.map_one_eq_zero, zero_tmul, zero_add]
        rfl
  · obtain ⟨⟨m, t⟩, ht⟩ := IsLocalizedModule.surj S ℓ y
    refine ⟨t, t.2, m, ?_⟩
    rw [hcoeff, algebraMap_smul]
    exact ht
  · obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff S ℓ).1 hm
    exact ⟨t, t.2, by rw [← hsmul]; exact ht⟩

end IsFrameLocalization

end DifferentialFrame
