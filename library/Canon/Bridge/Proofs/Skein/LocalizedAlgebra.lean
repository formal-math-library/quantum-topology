/-
The finiteness of the localized skein module of the other part of the library as a condition on an operator.
-/
import Canon.Other.Proofs.Lemmas.Skein.MeridianAction
import Canon.Skein.LocalizedModule
import Mathlib.Algebra.Polynomial.Module.AEval

/-!
# Finite generation of the localized skein module in the two parts of the library

The other part of the library divides `D̄ ⊗ S` by the relations of a meridian; we tensor the module over
`ℂ[t^{±1}][x]` given by an operator `X` with `D̄`.  When `X` adds a meridian the two are finitely
generated together.

## Main results

* `Skein.OtherBridge.coefficientRingEquiv`: the two local rings `D̄` are the same.
* `Skein.OtherBridge.module_finite_localizedSkeinModule_iff`: the two finiteness conditions agree.
-/

noncomputable section

open LaurentPolynomial
open scoped Manifold ContDiff TensorProduct

-- Needed to find the ring structure of a localisation below a tensor product.
set_option maxSynthPendingDepth 3

namespace Skein.OtherBridge

/-- The prime ideals `(1 + t)` of the two parts of the library agree. -/
theorem onePlusTIdeal_eq_specializationIdeal : Canon.onePlusTIdeal = specializationIdeal := rfl

instance : IsLocalization.AtPrime Canon.LocalizedMeridianRing specializationIdeal :=
  inferInstanceAs (IsLocalization.AtPrime Canon.LocalizedMeridianRing Canon.onePlusTIdeal)

/-- The isomorphism of the local rings `D̄` over `ℂ[t^{±1}][M^{±1}]`. -/
def coefficientRingEquiv : Canon.LocalizedMeridianRing ≃ₐ[(ℂ[T;T⁻¹])[T;T⁻¹]] LocalCoefficientRing :=
  IsLocalization.algEquiv specializationIdeal.primeCompl _ _

/-- It carries the evaluation at `-(M + M⁻¹)` to `meridianHom`. -/
theorem coefficientRingEquiv_aeval (q : Polynomial ℂ[T;T⁻¹]) :
    coefficientRingEquiv (Polynomial.aeval Canon.meridianValue q) = meridianHom q := by
  have h : (coefficientRingEquiv.toAlgHom.toRingHom).comp
      (Polynomial.aeval Canon.meridianValue : Polynomial ℂ[T;T⁻¹] →ₐ[ℂ[T;T⁻¹]]
        Canon.LocalizedMeridianRing).toRingHom = meridianHom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C,
        meridianHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rw [IsScalarTower.algebraMap_apply ℂ[T;T⁻¹] (ℂ[T;T⁻¹])[T;T⁻¹] Canon.LocalizedMeridianRing,
        AlgHom.commutes]
      rfl
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X,
        meridianHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Canon.meridianValue]
      exact AlgHom.commutes _ _
  exact RingHom.congr_fun h q

variable {K : Canon.Knot}
  (X : Module.End ℂ[T;T⁻¹]
    (Canon.SkeinModule K.complementOrientation ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit))
  (hX : ∀ L U, K.IsMeridianExtension L U →
    X (Canon.SkeinModule.mk _ _ _ L) = Canon.SkeinModule.mk _ _ _ U)

/-- The ring of polynomials in the meridian acts on `D̄` by `meridianHom`. -/
local instance (priority := high) : Algebra (Polynomial ℂ[T;T⁻¹]) LocalCoefficientRing :=
  meridianHom.toAlgebra

/-- The module structure of that algebra. -/
local instance (priority := high) : Module (Polynomial ℂ[T;T⁻¹]) LocalCoefficientRing :=
  meridianHom.toAlgebra.toModule

/-- A polynomial moved across the tensor product. -/
theorem tmul_smul_eq_mul_tmul {N : Type*} [AddCommGroup N] [Module (Polynomial ℂ[T;T⁻¹]) N]
    (a : LocalCoefficientRing) (q : Polynomial ℂ[T;T⁻¹]) (m : N) :
    a ⊗ₜ[Polynomial ℂ[T;T⁻¹]] (q • m) = (meridianHom q * a) ⊗ₜ m :=
  (Quotient.sound' (AddConGen.Rel.of _ _ (TensorProduct.Eqv.of_smul q a m))).symm

/-- A scalar of `D̄` moved into the tensor product. -/
theorem smul_tmul_eq_mul_tmul {N : Type*} [AddCommGroup N] [Module (Polynomial ℂ[T;T⁻¹]) N]
    (c a : LocalCoefficientRing) (m : N) :
    c • (a ⊗ₜ[Polynomial ℂ[T;T⁻¹]] m) = (c * a) ⊗ₜ m :=
  TensorProduct.smul_tmul' c a m

/-- A scalar of the module moved across the tensor product with the module of an operator. -/
theorem tmul_of_smul {N : Type*} [AddCommGroup N] [Module ℂ[T;T⁻¹] N]
    (Y : Module.End ℂ[T;T⁻¹] N) (b : LocalCoefficientRing) (r : ℂ[T;T⁻¹]) (s : N) :
    b ⊗ₜ[Polynomial ℂ[T;T⁻¹]] Module.AEval'.of Y (r • s) =
      (meridianHom (Polynomial.C r) * b) ⊗ₜ Module.AEval'.of Y s := by
  have h0 : r • s = Polynomial.aeval Y (Polynomial.C r) s := by
    rw [Polynomial.aeval_C, Module.algebraMap_end_apply]
  have hC : Module.AEval'.of Y (r • s) = Polynomial.C r • Module.AEval'.of Y s :=
    (congrArg (Module.AEval'.of Y) h0).trans (Module.AEval.of_aeval_smul Y (Polynomial.C r) s)
  exact (congrArg (b ⊗ₜ[Polynomial ℂ[T;T⁻¹]] ·) hC).trans (tmul_smul_eq_mul_tmul b _ _)

/-- The identification of the local rings as a ring homomorphism. -/
def coefficientRingHom : Canon.LocalizedMeridianRing →+* LocalCoefficientRing :=
  coefficientRingEquiv.toRingEquiv.toRingHom

instance : RingHomSurjective coefficientRingHom := ⟨coefficientRingEquiv.surjective⟩

section Map

variable {N : Type*} [AddCommGroup N] [Module ℂ[T;T⁻¹] N] (Y : Module.End ℂ[T;T⁻¹] N)

/-- A scalar and a vector go to their tensor product over the polynomials in the operator. -/
def pairing : Canon.LocalizedMeridianRing →+ N →+
    LocalCoefficientRing ⊗[Polynomial ℂ[T;T⁻¹]] Module.AEval' Y :=
  AddMonoidHom.mk'
    (fun a => AddMonoidHom.mk' (fun s => coefficientRingHom a ⊗ₜ Module.AEval'.of Y s)
      fun s s' => by rw [map_add, TensorProduct.tmul_add])
    fun a a' => AddMonoidHom.ext fun s => by simp [TensorProduct.add_tmul]

/-- The pairing is balanced over `ℂ[t^{±1}]`. -/
theorem pairing_smul (r : ℂ[T;T⁻¹]) (a : Canon.LocalizedMeridianRing) (s : N) :
    pairing Y (r • a) s = pairing Y a (r • s) := by
  have hr : coefficientRingHom (r • a) = meridianHom (Polynomial.C r) * coefficientRingHom a := by
    rw [Algebra.smul_def, map_mul, ← coefficientRingEquiv_aeval, Polynomial.aeval_C]
    rfl
  exact (congrArg (· ⊗ₜ[Polynomial ℂ[T;T⁻¹]] Module.AEval'.of Y s) hr).trans
    (tmul_of_smul Y (coefficientRingHom a) r s).symm

/-- The base change to `D̄` maps onto the module given by the operator tensored with `D̄`. -/
def baseChangeMap : (Canon.LocalizedMeridianRing ⊗[ℂ[T;T⁻¹]] N) →ₛₗ[coefficientRingHom]
    LocalCoefficientRing ⊗[Polynomial ℂ[T;T⁻¹]] Module.AEval' Y where
  toFun := TensorProduct.liftAddHom (pairing Y) (pairing_smul Y)
  map_add' := map_add _
  map_smul' a z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b s =>
      rw [TensorProduct.smul_tmul', TensorProduct.liftAddHom_tmul, TensorProduct.liftAddHom_tmul]
      exact (congrArg (· ⊗ₜ[Polynomial ℂ[T;T⁻¹]] Module.AEval'.of Y s)
        (map_mul coefficientRingHom a b)).trans (smul_tmul_eq_mul_tmul _ _ _).symm
    | add z w hz hw => rw [smul_add, map_add, map_add, hz, hw, smul_add]

/-- Its values on simple tensors. -/
theorem baseChangeMap_tmul (a : Canon.LocalizedMeridianRing) (s : N) :
    baseChangeMap Y (a ⊗ₜ s) = coefficientRingHom a ⊗ₜ Module.AEval'.of Y s := rfl

/-- It is onto. -/
theorem surjective_baseChangeMap : Function.Surjective (baseChangeMap Y) := fun z => by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul a m =>
    refine ⟨coefficientRingEquiv.symm a ⊗ₜ (Module.AEval'.of Y).symm m, ?_⟩
    rw [baseChangeMap_tmul, LinearEquiv.apply_symm_apply]
    exact congrArg (· ⊗ₜ m) (coefficientRingEquiv.apply_symm_apply a)
  | add z w hz hw =>
    obtain ⟨z', rfl⟩ := hz
    obtain ⟨w', rfl⟩ := hw
    exact ⟨z' + w', map_add _ _ _⟩

/-- It turns the operator into multiplication by the value of the meridian. -/
theorem baseChangeMap_tmul_apply (s : N) :
    baseChangeMap Y (1 ⊗ₜ Y s) =
      baseChangeMap Y (Canon.meridianValue • ((1 : Canon.LocalizedMeridianRing) ⊗ₜ s)) := by
  rw [map_smulₛₗ, baseChangeMap_tmul, baseChangeMap_tmul, map_one, smul_tmul_eq_mul_tmul, mul_one,
    ← Module.AEval'.X_smul_of, tmul_smul_eq_mul_tmul, mul_one]
  refine congrArg (· ⊗ₜ[Polynomial ℂ[T;T⁻¹]] Module.AEval'.of Y s) ?_
  rw [← coefficientRingEquiv_aeval, Polynomial.aeval_X]
  rfl

end Map

include hX in
/-- If the localized skein module is finitely generated, so is the localized module given by the
operator. -/
theorem isLocalizedFinite_of_module_finite
    (h : Module.Finite Canon.LocalizedMeridianRing K.LocalizedSkeinModule) :
    IsLocalizedFinite (Module.AEval' X) := by
  have hψ : K.meridianRelations ≤ LinearMap.ker (baseChangeMap X) := by
    rw [Canon.Knot.meridianRelations, Submodule.span_le]
    rintro _ ⟨L, U, hLU, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero, ← hX L U hLU]
    exact baseChangeMap_tmul_apply X _
  refine Module.Finite.of_surjective (R := Canon.LocalizedMeridianRing)
    (M := K.LocalizedSkeinModule) (Submodule.liftQ K.meridianRelations (baseChangeMap X) hψ)
    fun z => ?_
  obtain ⟨w, rfl⟩ := surjective_baseChangeMap X z
  exact ⟨Submodule.Quotient.mk w, rfl⟩

/-- The inverse identification of the local rings as a ring homomorphism. -/
def coefficientRingInvHom : LocalCoefficientRing →+* Canon.LocalizedMeridianRing :=
  coefficientRingEquiv.symm.toRingEquiv.toRingHom

instance : RingHomSurjective coefficientRingInvHom := ⟨coefficientRingEquiv.symm.surjective⟩

section InverseMap

variable {N Q : Type*} [AddCommGroup N] [Module ℂ[T;T⁻¹] N] [AddCommGroup Q]
  [Module Canon.LocalizedMeridianRing Q] (Y : Module.End ℂ[T;T⁻¹] N) (G : N →+ Q)
  (hG : ∀ (q : Polynomial ℂ[T;T⁻¹]) (s : N),
    G (Polynomial.aeval Y q s) = Polynomial.aeval Canon.meridianValue q • G s)

/-- A scalar and a vector go to the multiple of the class of the vector. -/
def copairing : LocalCoefficientRing →+ Module.AEval' Y →+ Q :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
      (fun m => coefficientRingInvHom a • G ((Module.AEval'.of Y).symm m))
      fun m m' => by rw [map_add, map_add, smul_add])
    fun a a' => AddMonoidHom.ext fun m => by simp [add_smul]

include hG in
/-- The copairing is balanced over the polynomials in the operator. -/
theorem copairing_mul (q : Polynomial ℂ[T;T⁻¹]) (a : LocalCoefficientRing) (m : Module.AEval' Y) :
    copairing Y G (meridianHom q * a) m = copairing Y G a (q • m) := by
  have hq : coefficientRingInvHom (meridianHom q) = Polynomial.aeval Canon.meridianValue q := by
    rw [← coefficientRingEquiv_aeval]
    exact coefficientRingEquiv.symm_apply_apply _
  show coefficientRingInvHom (meridianHom q * a) • G ((Module.AEval'.of Y).symm m) =
    coefficientRingInvHom a • G ((Module.AEval'.of Y).symm (q • m))
  have hs : (Module.AEval'.of Y).symm (q • m) =
      Polynomial.aeval Y q ((Module.AEval'.of Y).symm m) := Module.AEval.of_symm_smul Y q m
  rw [hs, hG, map_mul, hq, mul_comm, smul_smul]

include hG in
/-- The module given by the operator, tensored with `D̄`, maps to the target. -/
theorem exists_inverseMap :
    ∃ ψ : LocalCoefficientRing ⊗[Polynomial ℂ[T;T⁻¹]] Module.AEval' Y →ₛₗ[coefficientRingInvHom] Q,
      ∀ s, ψ (1 ⊗ₜ Module.AEval'.of Y s) = G s := by
  let φ : LocalCoefficientRing ⊗[Polynomial ℂ[T;T⁻¹]] Module.AEval' Y →+ Q :=
    TensorProduct.liftAddHom (copairing Y G) fun q a m => copairing_mul Y G hG q a m
  refine ⟨{ toFun := φ, map_add' := map_add φ, map_smul' := fun a z => ?_ }, fun s => ?_⟩
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b m =>
      rw [smul_tmul_eq_mul_tmul]
      show coefficientRingInvHom (a * b) • G ((Module.AEval'.of Y).symm m) =
        coefficientRingInvHom a • (coefficientRingInvHom b • G ((Module.AEval'.of Y).symm m))
      rw [map_mul, smul_smul]
    | add z w hz hw => rw [smul_add, map_add, map_add, hz, hw, smul_add]
  · show coefficientRingInvHom 1 • G ((Module.AEval'.of Y).symm (Module.AEval'.of Y s)) = G s
    rw [map_one, one_smul, LinearEquiv.symm_apply_apply]

end InverseMap

include hX in
/-- If the localized module given by the operator is finitely generated, so is the localized
skein module. -/
theorem module_finite_of_isLocalizedFinite (h : IsLocalizedFinite (Module.AEval' X)) :
    Module.Finite Canon.LocalizedMeridianRing K.LocalizedSkeinModule := by
  obtain ⟨ψ, hψ⟩ := exists_inverseMap X K.toLocalized (Canon.Knot.toLocalized_aeval X hX)
  have : Module.Finite LocalCoefficientRing
      (LocalCoefficientRing ⊗[Polynomial ℂ[T;T⁻¹]] Module.AEval' X) := h
  refine Module.Finite.of_surjective ψ ?_
  rw [← LinearMap.range_eq_top, eq_top_iff, ← K.span_range_localizedClass, Submodule.span_le]
  rintro _ ⟨L, rfl⟩
  exact ⟨1 ⊗ₜ Module.AEval'.of X (Canon.SkeinModule.mk _ _ _ L),
    (hψ _).trans (K.toLocalized_mk L)⟩

include hX in
/-- **The two finiteness conditions agree**: the localized skein module of the other part of the library is
finitely generated if and only if the module given by the operator that adds a meridian is
finitely generated after localization. -/
theorem module_finite_localizedSkeinModule_iff :
    Module.Finite Canon.LocalizedMeridianRing K.LocalizedSkeinModule ↔
      IsLocalizedFinite (Module.AEval' X) :=
  ⟨isLocalizedFinite_of_module_finite X hX, module_finite_of_isLocalizedFinite X hX⟩

end Skein.OtherBridge
