/-
Cancellation of metabolic forms; algebraic concordance is an equivalence relation.
-/
import Canon.Lemmas.AlgebraicConcordance.Integral

/-!
# Metabolic forms cancel

Livingston's survey says that algebraic concordance is an equivalence relation because metabolic
forms cancel.  Both facts are proved here for abstract Seifert forms on any modules.  For integer
bilinear forms in general both fail, so they use that the skew part is unimodular.

* `Checks.AlgebraicConcordance.isMetabolic_right`: if `V` and `V ⊕ W` are metabolic, so is `W`.
* `Checks.AlgebraicConcordance.trans`: algebraic concordance is transitive.
* `Checks.AlgebraicConcordance.exists_not_trans`: this fails for forms that are no Seifert forms.
-/

namespace Checks.AlgebraicConcordance

open LinearMap.BilinForm

variable {L M N : Type*} [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]

/-- An abstract Seifert form is one on some `ℤ ^ n`, up to isometry. -/
theorem exists_coordinates {V : LinearMap.BilinForm ℤ M} (hV : V.IsSeifertForm) :
    ∃ (n : ℕ) (e : M ≃ₗ[ℤ] (Fin n → ℤ)) (V' : LinearMap.BilinForm ℤ (Fin n → ℤ)),
      V'.IsSeifertForm ∧ ∀ x y, V' (e x) (e y) = V x y := by
  obtain ⟨n, b, hb⟩ := hV
  have h : ∀ x y, V.comp b.equivFun.symm.toLinearMap b.equivFun.symm.toLinearMap
      (b.equivFun x) (b.equivFun y) = V x y := fun x y => by
    rw [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]
  exact ⟨n, b.equivFun, _, IsSeifertForm.of_isometry ⟨n, b, hb⟩ b.equivFun h, h⟩

/-- **Algebraic concordance is transitive** on abstract Seifert forms, on any modules. -/
theorem trans {U : LinearMap.BilinForm ℤ L} {V : LinearMap.BilinForm ℤ M}
    {W : LinearMap.BilinForm ℤ N} (hU : U.IsSeifertForm) (hV : V.IsSeifertForm)
    (hW : W.IsSeifertForm) (h₁ : U.IsAlgebraicallyConcordant V)
    (h₂ : V.IsAlgebraicallyConcordant W) : U.IsAlgebraicallyConcordant W := by
  obtain ⟨l, a, U', hU', ha⟩ := exists_coordinates hU
  obtain ⟨m, b, V', hV', hb⟩ := exists_coordinates hV
  obtain ⟨n, c, W', hW', hc⟩ := exists_coordinates hW
  have k₁ : U'.IsAlgebraicallyConcordant V' :=
    IsMetabolic.of_isometry h₁ (a.prodCongr b) fun x y => by simp [ha, hb]
  have k₂ : V'.IsAlgebraicallyConcordant W' :=
    IsMetabolic.of_isometry h₂ (b.prodCongr c) fun x y => by simp [hb, hc]
  exact IsMetabolic.of_isometry (k₁.trans hU' hV' hW' k₂) (a.symm.prodCongr c.symm) fun x y => by
    simp [← ha, ← hc]

/-- **Cancellation**: if the abstract Seifert forms `V` and `V ⊕ W` are metabolic, so is `W`. -/
theorem isMetabolic_right {V : LinearMap.BilinForm ℤ M} {W : LinearMap.BilinForm ℤ N}
    (hV : V.IsSeifertForm) (hW : W.IsSeifertForm) (h : V.IsMetabolic)
    (hs : (orthogonalSum V W).IsMetabolic) : W.IsMetabolic := by
  have h₁ : W.IsAlgebraicallyConcordant (-V) :=
    hs.of_isometry (LinearEquiv.prodComm ℤ M N) fun x y => by simp [add_comm]
  have h₂ : (-V).IsAlgebraicallyConcordant (0 : LinearMap.BilinForm ℤ (Fin 0 → ℤ)) :=
    h.neg.sum (isMetabolic_of_subsingleton _)
  have h₀ : (0 : LinearMap.BilinForm ℤ (Fin 0 → ℤ)).IsSeifertForm :=
    ⟨0, Pi.basisFun ℤ (Fin 0), by simp⟩
  exact IsMetabolic.of_isometry (trans hW hV.neg h₀ h₁ h₂) LinearEquiv.prodUnique fun x y => by simp

/-- The zero form on `M × M` is metabolic. -/
theorem isMetabolic_zero : (0 : LinearMap.BilinForm ℤ (M × M)).IsMetabolic :=
  ⟨_, _, LinearMap.isCompl_range_inl_inr,
    ⟨(LinearEquiv.ofInjective _ LinearMap.inl_injective).symm ≪≫ₗ
      LinearEquiv.ofInjective _ LinearMap.inr_injective⟩, fun _ _ _ _ => rfl⟩

/-- For integer bilinear forms in general algebraic concordance is not transitive: the sum of two
squares is concordant to the zero form on `ℤ ^ 2`, and this one to the form on the zero module, but
the sum of two squares is not. -/
theorem exists_not_trans : ∃ (U V : LinearMap.BilinForm ℤ (ℤ × ℤ)) (W : LinearMap.BilinForm ℤ Unit),
    U.IsAlgebraicallyConcordant V ∧ V.IsAlgebraicallyConcordant W ∧
      ¬ U.IsAlgebraicallyConcordant W := by
  refine ⟨orthogonalSum (LinearMap.mul ℤ ℤ) (LinearMap.mul ℤ ℤ), 0, 0, ⟨_, _,
    LinearMap.isCompl_range_inl_inr.symm, ⟨(LinearEquiv.ofInjective _ LinearMap.inr_injective).symm
      ≪≫ₗ LinearEquiv.ofInjective _ LinearMap.inl_injective⟩, ?_⟩,
    isMetabolic_zero.of_isometry LinearEquiv.prodUnique.symm fun x y => by simp, fun h => ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    simp
  · obtain ⟨M₁, M₂, hc, ⟨f⟩, h0⟩ := h
    have h₁ : ∀ x ∈ M₁, x = 0 := fun x hx => by
      have := h0 x hx x hx
      simp only [orthogonalSum_apply, LinearMap.mul_apply', neg_zero, LinearMap.zero_apply,
        add_zero] at this
      have h := mul_self_add_mul_self_eq_zero.1 this
      exact Prod.ext (Prod.ext h.1 h.2) rfl
    have h₂ : ∀ x ∈ M₂, x = 0 := fun x hx => by
      have := h₁ _ (f.symm ⟨x, hx⟩).2
      simpa using congrArg (fun y => (f y : (ℤ × ℤ) × Unit)) (Subtype.ext this : f.symm ⟨x, hx⟩ = 0)
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
      (hc.2.eq_top ▸ Submodule.mem_top : (((1, 0), ()) : (ℤ × ℤ) × Unit) ∈ M₁ ⊔ M₂)
    rw [h₁ a ha, h₂ b hb] at hab
    exact absurd (congrArg (fun y => y.1.1) hab) (by simp)

end Checks.AlgebraicConcordance
