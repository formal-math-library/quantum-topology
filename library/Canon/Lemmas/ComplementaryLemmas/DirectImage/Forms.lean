import Canon.Lemmas.ComplementaryLemmas.DirectImage.FormalAdjoint

/-!
# The right D-module of volume forms

The differential operators on a smooth affine scheme act on the forms of top degree from the right:
functions multiply a form, and vector fields act by minus the Lie derivative. The formal adjoint of a
volume form turns this right module into the left module of functions
(`IsFormalAdjoint.exists_equiv_forms`).
-/

namespace ComplementaryLemmas.DirectImage

open ClassicalLanglands MulOpposite

attribute [local instance] isFlatConnection_derivation

/-- The forms of top degree: their degree is the rank of the module of derivations. -/
abbrev TopForm (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] : Type _ :=
  Derivation k A A [⋀^Fin (Module.finrank A (Derivation k A A))]→ₗ[A] A

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
  {t : (Algebra.diffOp k A)ᵐᵒᵖ ≃ₐ[k] Algebra.diffOp k A}

/-- An anti-automorphism which fixes functions takes a derivation `θ` to `-θ` and a function. -/
theorem adjoint_derOp_apply (ht : ∀ a, t (op (funOp k a)) = funOp k a) (θ : Derivation k A A)
    (a : A) : (t (op (derOp θ))).1 a + θ a = (t (op (derOp θ))).1 1 * a := by
  have h1 : funOp k a * derOp θ + funOp k (θ a) = derOp θ * funOp k a :=
    Subtype.ext (LinearMap.ext fun b => by
      change a * θ b + θ a * b = θ (a * b)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b])
  have h2 := congrArg (fun Q => (t (op Q)).1 1) h1
  have h3 : t (op (funOp k a * derOp θ + funOp k (θ a))) =
      t (op (derOp θ)) * funOp k a + funOp k (θ a) := by
    rw [op_add, op_mul, map_add, map_mul, ht, ht]
  have h4 : t (op (derOp θ * funOp k a)) = funOp k a * t (op (derOp θ)) := by
    rw [op_mul, map_mul, ht]
  simp only [h3, h4] at h2
  change (t (op (derOp θ))).1 (a * 1) + θ a * 1 = a * (t (op (derOp θ))).1 1 at h2
  rwa [mul_one, mul_one, mul_comm a] at h2

/-- If a volume form has a formal adjoint, then the differential operators act from the right on the
forms of top degree: functions multiply a form, and vector fields act by minus the Lie derivative. -/
theorem IsFormalAdjoint.exists_module_forms (h : IsFormalAdjoint t)
    (ht : ∀ a, t (op (funOp k a)) = funOp k a) :
    ∃ _ : Module (Algebra.diffOp k A)ᵐᵒᵖ (TopForm k A),
      (∀ (a : A) (η : TopForm k A), op (funOp k a) • η = a • η) ∧
        ∀ (θ : Derivation k A A) (η : TopForm k A),
          op (derOp θ) • η = -DeRhamForm.lieDeriv _ θ η := by
  obtain ⟨ω, hω, htω⟩ := h
  let φ := AddEquiv.ofBijective (AddMonoidHom.mk' (fun a : A => a • ω) fun a b => add_smul a b ω) hω
  let _ : Module (Algebra.diffOp k A)ᵐᵒᵖ A := Module.compHom A t.toRingHom
  refine ⟨AddEquiv.module _ φ.symm, fun a η => ?_, fun θ η => ?_⟩
  · obtain ⟨b, rfl⟩ := φ.surjective η
    change ((t (op (funOp k a))).1 (φ.symm (φ b))) • ω = a • b • ω
    rw [ht, φ.symm_apply_apply, smul_smul]
    rfl
  · obtain ⟨b, rfl⟩ := φ.surjective η
    change ((t (op (derOp θ))).1 (φ.symm (φ b))) • ω = -DeRhamForm.lieDeriv _ θ (b • ω)
    rw [φ.symm_apply_apply, eq_sub_iff_add_eq.2 (adjoint_derOp_apply ht θ b)]
    refine AlternatingMap.ext fun v => ?_
    have h1 := (DFunLike.congr_fun (htω θ (derOp θ) fun _ => rfl) v).trans
      (congrArg Neg.neg (lieDeriv_derivation_apply θ ω v))
    rw [AlternatingMap.neg_apply, lieDeriv_derivation_apply]
    change ((t (op (derOp θ))).1 1 * b - θ b) * ω v =
      -(θ (b * ω v) - ∑ i, b * ω (Function.update v i ⁅θ, v i⁆))
    change (t (op (derOp θ))).1 1 * ω v = _ at h1
    rw [Derivation.leibniz, ← Finset.mul_sum, smul_eq_mul, smul_eq_mul]
    linear_combination b * h1

variable [CharZero k] [Algebra.FormallySmooth k A] [Algebra.FiniteType k A]

/-- Let `N` be the right module of forms of top degree, on which vector fields act by minus the Lie
derivative. The formal adjoint of a volume form turns it into the left module of functions. -/
theorem IsFormalAdjoint.exists_equiv_forms (h : IsFormalAdjoint t)
    (ht : ∀ a, t (op (funOp k a)) = funOp k a) (htt : ∀ P, t (op (t (op P))) = P)
    {N : Type*} [AddCommGroup N] [Module (Algebra.diffOp k A)ᵐᵒᵖ N]
    (e : N ≃+ TopForm k A) (he : ∀ (a : A) n, e (op (funOp k a) • n) = a • e n)
    (hθ : ∀ (θ : Derivation k A A) n, e (op (derOp θ) • n) = -DeRhamForm.lieDeriv _ θ (e n)) :
    ∃ φ : A ≃+ N, ∀ (P : Algebra.diffOp k A) (a : A), φ (P.1 a) = t.symm P • φ a := by
  obtain ⟨ω, hω, htω⟩ := h
  let ψ : A →+ N := AddMonoidHom.mk' (fun a => e.symm (a • ω)) fun a b => by
    rw [add_smul, map_add]
  have hψ (a) : e (ψ a) = a • ω := e.apply_symm_apply _
  refine ⟨AddEquiv.ofBijective ψ (e.symm.bijective.comp hω), fun P => ?_⟩
  change ∀ a, ψ (P.1 a) = t.symm P • ψ a
  induction P using diffOp_induction with
  | one => exact fun a => by rw [map_one, one_smul]; rfl
  | add P Q hP hQ =>
    intro a
    rw [map_add, add_smul, ← hP, ← hQ, ← map_add]
    rfl
  | fun_mul b P hP =>
    intro a
    have h1 : t.symm (funOp k b) = op (funOp k b) := t.symm_apply_eq.2 (ht b).symm
    rw [map_mul, mul_smul, ← hP, h1]
    refine e.injective ?_
    rw [he, hψ, hψ, smul_smul]
    rfl
  | der_mul θ P hP =>
    intro a
    have h1 : t.symm (derOp θ) = op (t (op (derOp θ))) := t.symm_apply_eq.2 (htt _).symm
    have h2 : t (op (derOp θ)) + derOp θ = funOp k ((t (op (derOp θ))).1 1) :=
      Subtype.ext (LinearMap.ext (adjoint_derOp_apply ht θ))
    rw [map_mul, mul_smul, ← hP, h1]
    refine e.injective ?_
    have h3 := congrArg (fun Q => e (op Q • ψ (P.1 a))) h2
    simp only [op_add, add_smul, map_add, he, hθ, hψ] at h3
    rw [← sub_eq_iff_eq_add.2 h3.symm, hψ]
    refine AlternatingMap.ext fun v => ?_
    have h4 := (DFunLike.congr_fun (htω θ (derOp θ) fun _ => rfl) v).trans
      (congrArg Neg.neg (lieDeriv_derivation_apply θ ω v))
    rw [sub_neg_eq_add, AlternatingMap.add_apply, lieDeriv_derivation_apply]
    change θ (P.1 a) * ω v = (t (op (derOp θ))).1 1 * (P.1 a * ω v) +
      (θ (P.1 a * ω v) - ∑ i, P.1 a * ω (Function.update v i ⁅θ, v i⁆))
    change (t (op (derOp θ))).1 1 * ω v = _ at h4
    rw [Derivation.leibniz, ← Finset.mul_sum, smul_eq_mul, smul_eq_mul]
    linear_combination -P.1 a * h4

end ComplementaryLemmas.DirectImage
