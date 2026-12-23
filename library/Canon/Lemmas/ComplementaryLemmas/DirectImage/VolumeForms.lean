import Canon.Lemmas.ComplementaryLemmas.DirectImage.Identity

/-!
# Transposes which belong to volume forms

Two transposes of the differential operators of a smooth algebra which belong to volume forms are
conjugate by a unit (`exists_unit_funOp_mul_eq`).
-/

noncomputable section

open CategoryTheory MulOpposite

namespace ComplementaryLemmas.DirectImage

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- If `s` reverses products and fixes functions then `s θ` is `-θ` up to a function, for every
derivation `θ`. -/
theorem transpose_derOp_apply {s : (Algebra.diffOp k A)ᵐᵒᵖ →ₐ[k] Algebra.diffOp k A}
    (hs : ∀ a, s (op (funOp k a)) = funOp k a) (θ : Derivation k A A) (a : A) :
    (s (op (derOp θ))).1 a = a * (s (op (derOp θ))).1 1 - θ a := by
  have h1 : derOp θ * funOp k a = funOp k a * derOp θ + funOp k (θ a) :=
    Subtype.ext (derEnd_mul_lmul θ a)
  have h2 : s (op (funOp k a) * op (derOp θ)) =
      s (op (derOp θ) * op (funOp k a) + op (funOp k (θ a))) := congrArg (fun P => s (op P)) h1
  rw [map_mul, map_add, map_mul, hs, hs] at h2
  have h3 := congrArg (fun P => P.1 1) h2
  change a * (s (op (derOp θ))).1 1 = (s (op (derOp θ))).1 (a * 1) + θ a * 1 at h3
  rw [mul_one, mul_one] at h3
  rw [h3, add_sub_cancel_right]

/-- Two transposes of the differential operators of a smooth algebra which belong to volume forms
of the same degree are conjugate by a unit: if the forms are `ω` and `u ω`, the unit is `u`. -/
theorem exists_unit_funOp_mul_eq [CharZero k] [Algebra.FormallySmooth k A]
    [Algebra.FiniteType k A] {s t : (Algebra.diffOp k A)ᵐᵒᵖ →ₐ[k] Algebra.diffOp k A}
    (hs : ∀ a, s (op (funOp k a)) = funOp k a) (ht : ∀ a, t (op (funOp k a)) = funOp k a) {n : ℕ}
    {ω ω' : Derivation k A A [⋀^Fin n]→ₗ[A] A} (hω : Function.Bijective fun a : A => a • ω)
    (hω' : Function.Bijective fun a : A => a • ω')
    (hsω : ∀ (θ : Derivation k A A) (v : Fin n → Derivation k A A),
      (s (op (derOp θ))).1 1 * ω v = -(θ (ω v) - ∑ j, ω (Function.update v j ⁅θ, v j⁆)))
    (htω : ∀ (θ : Derivation k A A) (v : Fin n → Derivation k A A),
      (t (op (derOp θ))).1 1 * ω' v = -(θ (ω' v) - ∑ j, ω' (Function.update v j ⁅θ, v j⁆))) :
    ∃ u : Aˣ, u • ω = ω' ∧ ∀ P, funOp k (u : A) * t (op P) = s (op P) * funOp k (u : A) := by
  obtain ⟨u, hu⟩ := hω.2 ω'
  obtain ⟨u', hu'⟩ := hω'.2 ω
  change u • ω = ω' at hu
  change u' • ω' = ω at hu'
  have h1 : u' * u = 1 := hω.1 (by
    change (u' * u) • ω = (1 : A) • ω
    rw [mul_smul, hu, hu', one_smul])
  refine ⟨⟨u, u', by rw [mul_comm, h1], h1⟩, hu, fun P => funOp_mul_eq_mul_funOp hs ht u
    (fun θ => ?_) P⟩
  have h2 : u * (t (op (derOp θ))).1 1 = u * (s (op (derOp θ))).1 1 - θ u := hω.1 (by
    refine AlternatingMap.ext fun v => ?_
    have h3 := htω θ v
    have h4 := hsω θ v
    simp only [← hu, AlternatingMap.smul_apply, smul_eq_mul, Derivation.leibniz,
      ← Finset.mul_sum] at h3 ⊢
    linear_combination h3 - u * h4)
  refine Subtype.ext (LinearMap.ext fun a => ?_)
  change u * (t (op (derOp θ))).1 a = (s (op (derOp θ))).1 (u * a)
  rw [transpose_derOp_apply ht, transpose_derOp_apply hs, Derivation.leibniz, smul_eq_mul,
    smul_eq_mul]
  linear_combination a * h2

end ComplementaryLemmas.DirectImage
