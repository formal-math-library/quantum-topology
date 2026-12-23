import Canon.Lemmas.ComplementaryLemmas.DirectImage.LineVolume

/-!
# Tests for the formal adjoint of a volume form
-/

namespace ComplementaryLemmas.DirectImage

open ClassicalLanglands MulOpposite Polynomial

attribute [local instance] isFlatConnection_derivation

section unit

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- If `ω` has a formal adjoint `t`, then `u ω` has the formal adjoint `P ↦ u⁻¹ t(P) u`. -/
theorem IsFormalAdjoint.exists_conj {t : (Algebra.diffOp k A)ᵐᵒᵖ ≃ₐ[k] Algebra.diffOp k A}
    (h : IsFormalAdjoint t) (ht : ∀ a, t (op (funOp k a)) = funOp k a) (u : Aˣ) :
    ∃ s : (Algebra.diffOp k A)ᵐᵒᵖ ≃ₐ[k] Algebra.diffOp k A, IsFormalAdjoint s ∧
      ∀ P, funOp k (u : A) * s (op P) = t (op P) * funOp k (u : A) := by
  obtain ⟨ω, hω, htω⟩ := h
  have hu : funOp k (u : A) * funOp k ((u⁻¹ : Aˣ) : A) = 1 :=
    Subtype.ext (LinearMap.ext fun a => u.mul_inv_cancel_left a)
  have hu' : funOp k ((u⁻¹ : Aˣ) : A) * funOp k (u : A) = 1 :=
    Subtype.ext (LinearMap.ext fun a => u.inv_mul_cancel_left a)
  let U : (Algebra.diffOp k A)ˣ := ⟨funOp k (u : A), funOp k ((u⁻¹ : Aˣ) : A), hu, hu'⟩
  let s := t.trans (MulSemiringAction.toAlgEquiv k (Algebra.diffOp k A) (ConjAct.toConjAct U⁻¹))
  have hs (P) : s (op P) = funOp k ((u⁻¹ : Aˣ) : A) * t (op P) * funOp k (u : A) := rfl
  refine ⟨s, ⟨(u : A) • ω, ?_, fun θ P hP => AlternatingMap.ext fun v => ?_⟩, fun P => ?_⟩
  · have h1 : (fun a : A => a • (u : A) • ω) = (fun a : A => a • ω) ∘ (· * (u : A)) :=
      funext fun a => smul_smul a (u : A) ω
    rw [h1]
    exact hω.comp u.mulRight_bijective
  · have h1 : funOp k (u : A) * P + funOp k (θ u) = P * funOp k (u : A) :=
      Subtype.ext (LinearMap.ext fun a => by
        change u * P.1 a + θ u * a = P.1 (u * a)
        rw [hP, hP, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm a])
    have h2 := congrArg (fun Q => (t (op Q)).1 1) h1
    have h3 : t (op (funOp k (u : A) * P + funOp k (θ u))) =
        t (op P) * funOp k (u : A) + funOp k (θ u) := by
      rw [op_add, op_mul, map_add, map_mul, ht, ht]
    have h4 : t (op (P * funOp k (u : A))) = funOp k (u : A) * t (op P) := by
      rw [op_mul, map_mul, ht]
    simp only [h3, h4] at h2
    change (t (op P)).1 (u * 1) + θ u * 1 = u * (t (op P)).1 1 at h2
    have h5 : (t (op P)).1 1 * ω v = -(θ (ω v) - ∑ i, ω (Function.update v i ⁅θ, v i⁆)) := by
      rw [← lieDeriv_derivation_apply]
      exact DFunLike.congr_fun (htω θ P hP) v
    rw [AlternatingMap.neg_apply, lieDeriv_derivation_apply, hs]
    change ((u⁻¹ : Aˣ) : A) * (t (op P)).1 (u * 1) * (u * ω v) =
      -(θ (u * ω v) - ∑ i, (u : A) * ω (Function.update v i ⁅θ, v i⁆))
    rw [Derivation.leibniz, ← Finset.mul_sum, smul_eq_mul, smul_eq_mul]
    linear_combination (exp := 1) (t (op P)).1 (u * 1) * ω v * u.inv_mul + ω v * h2 + u * h5
  · rw [hs, ← mul_assoc, ← mul_assoc, hu, one_mul]

end unit

/-- On affine space the rule `x_i ↦ x_i`, `∂_i ↦ -∂_i` is the formal adjoint of `dx₁ ∧ … ∧ dxₙ`. -/
theorem isFormalAdjoint_affineSpace (k : Type*) [Field k] [CharZero k] (n : ℕ)
    (t : (Algebra.diffOp k (MvPolynomial (Fin n) k))ᵐᵒᵖ ≃ₐ[k]
      Algebra.diffOp k (MvPolynomial (Fin n) k))
    (ht : ∀ a, t (op (funOp k a)) = funOp k a)
    (hd : ∀ i, t (op (derOp (MvPolynomial.pderiv i))) = -derOp (MvPolynomial.pderiv i)) :
    IsFormalAdjoint t :=
  isFormalAdjoint_of_coordinates (x := MvPolynomial.X)
    (fun i j => by rw [MvPolynomial.pderiv_X, Pi.single_apply]; simp only [eq_comm])
    (fun _ h => MvPolynomial.derivation_ext h) t ht hd

/-- On the rational line the rule `∂ ↦ -∂` is the formal adjoint of `dx`. -/
theorem isFormalAdjoint_ratLine : IsFormalAdjoint (LineAdjoint.shiftedAdjoint (0 : ℚ[X])) :=
  (isFormalAdjoint_shiftedAdjoint_iff 0).2 rfl

/-- The rule `∂ ↦ -∂ + 1` fixes functions and is an involution, but it belongs to no volume form. -/
theorem not_isFormalAdjoint_ratLine :
    ¬ IsFormalAdjoint (LineAdjoint.shiftedAdjoint (1 : ℚ[X])) := fun h =>
  one_ne_zero ((isFormalAdjoint_shiftedAdjoint_iff 1).1 h)

end ComplementaryLemmas.DirectImage
