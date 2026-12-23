/-
Vertical derivations of adjoint forms.
-/
import Canon.Lemmas.AffineGroup.TorsorLifting.Thickening

/-!
# Derivations of adjoint forms

An adjoint form on an affine torsor gives a derivation `a ↦ ∑ a₀ δ(a₁)` of its algebra over the
base that commutes with the coaction.  These are the differences of the lifts of a connection:
two equivariant derivations over one derivation of the base that agree modulo a square-zero ideal
differ by exactly one form, and the twist by a form carries the one to the other exactly when the
forms differ by the derivative of that form.

## Main definitions

* `HopfAlgebra.AffineTorsor.formDerivation`: the derivation of a form.
* `HopfAlgebra.AffineTorsor.formDerivative`: the derivative of a form along a derivation.

## Main results

* `HopfAlgebra.AffineTorsor.existsUnique_formDerivation_add`.
* `HopfAlgebra.AffineTorsor.twist_comm_iff`.
-/

noncomputable section

open TensorProduct Coalgebra RightComodule RightComodule.IsAlgebraCoaction

universe u

namespace RightComodule.IsAlgebraCoaction

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  {P : RightComodule k H A} {I : Ideal A}

/-- The pairing with an adjoint form commutes with the coaction. -/
theorem coact_formPairing (hP : P.IsAlgebraCoaction) (δ : adjointForms P I) (a : A) :
    P.coact (formPairing δ.1 (P.coact a)) =
      ((formPairing δ.1).comp P.coact).rTensor H (P.coact a) := by
  let Λ : H ⊗[k] H →ₗ[k] A ⊗[k] H := δ.1.rTensor H ∘ₗ
    (Algebra.TensorProduct.lift (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
      (HopfAlgebra.inverseConjugation (k := k) (H := H)) fun _ _ ↦ Commute.all _ _).toLinearMap
  let Φ : A ⊗[k] (H ⊗[k] H) →ₗ[k] A ⊗[k] H :=
    TensorProduct.lift ((LinearMap.mul k (A ⊗[k] H)).comp
      ((TensorProduct.mk k A H).flip 1) |>.compl₂ Λ)
  have hmul : ∀ (f : H) (w : H ⊗[k] H), ((1 : A) ⊗ₜ[k] f) * δ.1.rTensor H w =
      δ.1.rTensor H (((1 : H) ⊗ₜ[k] f) * w) := fun f w ↦ by
    induction w with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | tmul x y => simp
  have hΛ : ∀ f g, Λ (f ⊗ₜ g) = ((1 : A) ⊗ₜ[k] f) * P.coact (δ.1 g) := fun f g ↦ by
    rw [δ.2.2.2 g, hmul]
    simp [Λ]
  have h₁ : ∀ z : A ⊗[k] H, P.coact (formPairing δ.1 z) =
      Φ (TensorProduct.assoc k A H H (P.coact.rTensor H z)) := fun z ↦ by
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x g =>
      rw [formPairing_tmul, hP.coact_mul, LinearMap.rTensor_tmul]
      induction P.coact x with
      | zero => simp
      | add u v hu hv => simp only [add_mul, add_tmul, map_add, hu, hv]
      | tmul y f => simp [Φ, hΛ, ← mul_assoc]
  have h₂ : ∀ z : A ⊗[k] H, Φ ((comul (R := k) (A := H)).lTensor A z) =
      (formPairing δ.1).rTensor H
        ((TensorProduct.assoc k A H H).symm ((comul (R := k) (A := H)).lTensor A z)) := fun z ↦ by
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x g =>
      have e : Λ (comul g) = δ.1.rTensor H (comul g) := by
        simp [Λ, HopfAlgebra.lift_includeRight_inverseConjugation]
      simp only [LinearMap.lTensor_tmul, Φ, TensorProduct.lift.tmul, LinearMap.compl₂_apply,
        LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
        LinearMap.mul_apply', e]
      induction comul (R := k) g with
      | zero => simp
      | add u v hu hv => simp only [map_add, tmul_add, mul_add, hu, hv]
      | tmul u v => simp
  have h := LinearMap.congr_fun P.coassoc a
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  rw [h₁, h, h₂, ← h, LinearEquiv.symm_apply_apply, ← LinearMap.rTensor_comp_apply]

end RightComodule.IsAlgebraCoaction

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {T : AffineTorsor k H B} {T' : AffineTorsor k H B'}
  {I : Ideal T.A}

/-- The derivation `a ↦ ∑ a₀ δ(a₁)` of an adjoint form. -/
def formDerivation : adjointForms T.coaction I →ₗ[k] Derivation k T.A T.A where
  toFun δ :=
    (T.isAlgebraCoaction.derivationOfForm T.isTorsor.isInvariantOver δ.1 δ.2.1).restrictScalars k
  map_add' δ δ' := Derivation.ext fun a ↦ by
    simp [formPairing, LinearMap.lTensor_add]
  map_smul' c δ := Derivation.ext fun a ↦ by
    simp [formPairing, LinearMap.lTensor_smul]

/-- The values of the derivation of a form. -/
theorem formDerivation_apply (δ : adjointForms T.coaction I) (a : T.A) :
    formDerivation δ a = formPairing δ.1 (T.coaction.coact a) :=
  rfl

/-- The derivation of a form is vertical. -/
@[simp]
theorem formDerivation_algebraMap (δ : adjointForms T.coaction I) (b : B) :
    formDerivation δ (algebraMap B T.A b) = 0 :=
  (T.isAlgebraCoaction.derivationOfForm T.isTorsor.isInvariantOver δ.1 δ.2.1).map_algebraMap b

/-- The derivation of a form commutes with the coaction. -/
theorem isEquivariant_formDerivation (δ : adjointForms T.coaction I) :
    T.coaction.IsEquivariant T.coaction (formDerivation δ).toLinearMap :=
  LinearMap.ext fun a ↦ (T.isAlgebraCoaction.coact_formPairing δ a).symm

/-- The derivation of a form has values in the ideal of the form. -/
theorem formDerivation_apply_mem (δ : adjointForms T.coaction I) (a : T.A) :
    formDerivation δ a ∈ I := by
  rw [formDerivation_apply]
  induction T.coaction.coact a with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact I.add_mem hx hy
  | tmul x f => rw [formPairing_tmul]; exact I.mul_mem_left _ (δ.2.2.1 f)

/-- The derivations of forms are carried along a map of torsors. -/
theorem Hom.apply_formDerivation {ψ : B →ₐ[k] B'} (g : Hom ψ T T') {J : Ideal T'.A}
    (hJ : ∀ i ∈ I, g.toAlgHom i ∈ J) (δ : adjointForms T.coaction I) (a : T.A) :
    g.toAlgHom (formDerivation δ a) = formDerivation (g.mapForms hJ δ) (g.toAlgHom a) := by
  rw [formDerivation_apply, formDerivation_apply,
    show T'.coaction.coact (g.toAlgHom a) = _ from (g.isEquivariant.apply a).symm]
  induction T.coaction.coact a with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x f => simp

variable (hI : I ^ 2 = ⊥)

/-- The twist of the identity by a form is the identity plus the derivation of the form. -/
theorem id_twist_apply_eq (δ : adjointForms T.coaction I) (a : T.A) :
    ((Hom.id T).twist hI δ).toAlgHom a = a + formDerivation δ a := by
  refine (T.isAlgebraCoaction.act_apply _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (· + formDerivation δ a) (T.coaction.rid_lTensor_counit_coact a))
  rw [formDerivation_apply]
  induction T.coaction.coact a with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul x f =>
    rw [Algebra.TensorProduct.lift_tmul, show (Hom.id T).toAlgHom x = x from rfl, formPoint_apply,
      formPairing_tmul]
    simp [Algebra.smul_def, mul_comm x, add_mul]

include hI in
/-- **The lifts of a derivation are a torsor under the forms.** Two equivariant derivations over
one derivation of the base that agree modulo a square-zero ideal differ by exactly one form. -/
theorem existsUnique_formDerivation_add {δ δ' : Derivation k T.A T.A}
    (hδ : T.coaction.IsEquivariant T.coaction δ.toLinearMap)
    (hδ' : T.coaction.IsEquivariant T.coaction δ'.toLinearMap)
    (hb : ∀ b, δ' (algebraMap B T.A b) = δ (algebraMap B T.A b))
    (hmem : ∀ a, δ' a - δ a ∈ I) :
    ∃! ω : adjointForms T.coaction I, δ + formDerivation ω = δ' := by
  let y : T.A →ₐ[k] T.A := AlgHom.ofLinearMap (LinearMap.id + (δ' - δ).toLinearMap)
    (by simp) fun a b ↦ by
      simp only [LinearMap.add_apply, LinearMap.id_coe, id_eq, Derivation.coeFn_coe,
        Derivation.coe_sub, Pi.sub_apply, Derivation.leibniz, smul_eq_mul]
      linear_combination -(mul_eq_zero_of_sq_eq_bot hI (hmem a) (hmem b))
  have hy : ∀ a, y a = a + (δ' a - δ a) := fun a ↦ by simp [y]
  have hye : T.coaction.IsEquivariant T.coaction y.toLinearMap := LinearMap.ext fun a ↦ by
    have h₁ := hδ'.apply a
    have h₂ := hδ.apply a
    simp only [LinearMap.comp_apply] at *
    rw [show y.toLinearMap = LinearMap.id + (δ'.toLinearMap - δ.toLinearMap) from
      LinearMap.ext fun b ↦ by simp [hy]]
    simp [LinearMap.rTensor_add, LinearMap.rTensor_sub]
    exact congrArg₂ (· - ·) h₁ h₂
  let g : Hom (AlgHom.id k B) T T := ⟨y, hye, fun b ↦ by simp [hy, hb]⟩
  obtain ⟨ω, hω, huniq⟩ := Hom.existsUnique_twist hI (Hom.id T) g fun a ↦ by
    simpa [g, hy] using hmem a
  refine ⟨ω, Derivation.ext fun a ↦ ?_, fun ω' hω' ↦ huniq ω' (Hom.ext (AlgHom.ext fun a ↦ ?_))⟩
  · have h := congrArg (fun f : Hom (AlgHom.id k B) T T ↦ f.toAlgHom a) hω
    simp only [id_twist_apply_eq, g, hy, add_right_inj] at h
    simp [h]
  · rw [id_twist_apply_eq]
    simp [g, hy, ← hω']

omit hI
variable {δ : Derivation k T.A T.A} (hδ : T.coaction.IsEquivariant T.coaction δ.toLinearMap)
  (hδI : ∀ i ∈ I, δ i ∈ I)

/-- The derivative of a form along an equivariant derivation that preserves the ideal. -/
def formDerivative : adjointForms T.coaction I →ₗ[k] adjointForms T.coaction I where
  toFun ε := ⟨δ.toLinearMap ∘ₗ ε.1, fun x y ↦ by simp [ε.2.1 x y],
    fun f ↦ hδI _ (ε.2.2.1 f), fun f ↦ by
      rw [LinearMap.comp_apply, ← hδ.apply, ε.2.2.2, ← LinearMap.rTensor_comp_apply]⟩
  map_add' ε ε' := Subtype.ext (LinearMap.comp_add _ _ _)
  map_smul' c ε := Subtype.ext (LinearMap.comp_smul _ _ _)

/-- The values of the derivative of a form. -/
@[simp]
theorem formDerivative_apply (ε : adjointForms T.coaction I) (f : H) :
    (formDerivative hδ hδI ε).1 f = δ (ε.1 f) :=
  rfl

/-- The bracket with a derivation is the derivation of the derivative. -/
theorem apply_formDerivation (ε : adjointForms T.coaction I) (a : T.A) :
    δ (formDerivation ε a) =
      formDerivation ε (δ a) + formDerivation (formDerivative hδ hδI ε) a := by
  rw [formDerivation_apply, formDerivation_apply, formDerivation_apply,
    show T.coaction.coact (δ a) = _ from (hδ.apply a).symm]
  induction T.coaction.coact a with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul x f => simp [formPairing_tmul]; ring

include hI in
/-- The derivations of forms compose to zero. -/
theorem formDerivation_formDerivation (ω ε : adjointForms T.coaction I) (a : T.A) :
    formDerivation ω (formDerivation ε a) = 0 := by
  rw [formDerivation_apply ε]
  have hε : ∀ f, formDerivation ω (ε.1 f) = 0 := fun f ↦ by
    rw [formDerivation_apply, ε.2.2.2]
    induction HopfAlgebra.inverseConjugation (k := k) f with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
    | tmul x y => simp [mul_eq_zero_of_sq_eq_bot hI (ε.2.2.1 x) (ω.2.2.1 y)]
  induction T.coaction.coact a with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | tmul x f =>
    simp [hε, mul_eq_zero_of_sq_eq_bot hI (ε.2.2.1 f) (formDerivation_apply_mem ω x)]

include hI in
/-- **Changing a trivial lift by a form.** The twist by `ε` carries the lift `δ + ω` of a
connection to `δ + ω'` exactly when `ω - ω'` is the derivative of `ε`. -/
theorem twist_comm_iff (ω ω' ε : adjointForms T.coaction I) :
    (∀ a, (δ + formDerivation ω') (((Hom.id T).twist hI ε).toAlgHom a) =
        ((Hom.id T).twist hI ε).toAlgHom ((δ + formDerivation ω) a)) ↔
      ω - ω' = formDerivative hδ hδI ε := by
  simp only [id_twist_apply_eq, Derivation.add_apply, map_add,
    formDerivation_formDerivation hI, apply_formDerivation hδ hδI]
  have hsub : ∀ a, formDerivation (ω - ω') a + formDerivation ω' a = formDerivation ω a :=
    fun a ↦ by
      rw [← Derivation.add_apply, ← map_add,
        show ω - ω' + ω' = ω from Subtype.ext (sub_add_cancel ω.1 ω'.1)]
  constructor
  · intro h
    have hd : formDerivation (ω - ω') = formDerivation (formDerivative hδ hδI ε) :=
      Derivation.ext fun a ↦ by
        linear_combination -(h a) + hsub a
    refine Hom.twist_injective hI (Hom.id T) (Hom.ext (AlgHom.ext fun a ↦ ?_))
    rw [id_twist_apply_eq, id_twist_apply_eq, hd]
  · intro h a
    have e := congrArg (fun ω ↦ formDerivation ω a) h
    linear_combination -e + hsub a

variable {ψ : B →ₐ[k] B'} {δ' : Derivation k T'.A T'.A}
  (hδ' : T'.coaction.IsEquivariant T'.coaction δ'.toLinearMap) {J : Ideal T'.A}
  (hδJ : ∀ i ∈ J, δ' i ∈ J)

/-- The derivatives of forms are carried along a horizontal map of torsors. -/
theorem Hom.mapForms_formDerivative (g : Hom ψ T T') (hJ : ∀ i ∈ I, g.toAlgHom i ∈ J)
    (hg : ∀ a, g.toAlgHom (δ a) = δ' (g.toAlgHom a)) (ε : adjointForms T.coaction I) :
    g.mapForms hJ (formDerivative hδ hδI ε) = formDerivative hδ' hδJ (g.mapForms hJ ε) :=
  Subtype.ext (LinearMap.ext fun f ↦ hg (ε.1 f))

end HopfAlgebra.AffineTorsor

end
