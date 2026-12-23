import Canon.AlgebraicGeometry.DModule.VolumeForm
import Canon.Lemmas.ComplementaryLemmas.DirectImage.VolumeForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.CartanExact

/-!
# The formal adjoint in coordinates

Let `A` have coordinates `x_i` with dual derivations `∂_i`. An anti-automorphism of the differential
operators which fixes functions and takes `∂_i` to `-∂_i` is the formal adjoint of the volume form
`dx_1 ∧ … ∧ dx_n` (`isFormalAdjoint_of_coordinates`). On a smooth algebra two formal adjoints are
conjugate by a unit (`IsFormalAdjoint.exists_unit`).
-/

namespace ComplementaryLemmas.DirectImage

open ClassicalLanglands MulOpposite

attribute [local instance] isFlatConnection_derivation

/-- The Lie derivative of a form on derivations, on a tuple. -/
theorem lieDeriv_derivation_apply {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {n : ℕ}
    (θ : Derivation k A A) (ω : Derivation k A A [⋀^Fin n]→ₗ[A] A)
    (v : Fin n → Derivation k A A) :
    DeRhamForm.lieDeriv n θ ω v = θ (ω v) - ∑ i, ω (Function.update v i ⁅θ, v i⁆) :=
  SatakeTheory.CoarseFunctor.Point.lieDeriv_apply θ n ω v

variable {k A ι : Type*} [Field k] [CommRing A] [Algebra k A] [Fintype ι]
  {x : ι → A} {d : ι → Derivation k A A}

/-- An anti-automorphism which fixes functions and takes `∂_i` to `-∂_i` takes a derivation `θ`,
applied to one, to `-Σ ∂_i (θ x_i)`. -/
theorem apply_one_eq_neg_divergence [DecidableEq ι]
    (hx : ∀ i j, d i (x j) = if i = j then 1 else 0)
    (hgen : ∀ θ : Derivation k A A, (∀ i, θ (x i) = 0) → θ = 0)
    (t : (Algebra.diffOp k A)ᵐᵒᵖ ≃ₐ[k] Algebra.diffOp k A)
    (ht : ∀ a, t (op (funOp k a)) = funOp k a) (hd : ∀ i, t (op (derOp (d i))) = -derOp (d i))
    (θ : Derivation k A A) : (t (op (derOp θ))).1 1 = -∑ i, d i (θ (x i)) := by
  have h1 : derOp θ = ∑ i, funOp k (θ (x i)) * derOp (d i) := by
    refine Subtype.ext (LinearMap.ext fun a => ?_)
    change θ a = (Subalgebra.val _ (∑ i, funOp k (θ (x i)) * derOp (d i))) a
    rw [map_sum, LinearMap.sum_apply]
    conv_lhs => rw [derivation_eq_sum hx hgen θ]
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  rw [h1, Finset.op_sum, map_sum]
  change (Subalgebra.val _ (∑ i, t (op (funOp k (θ (x i)) * derOp (d i))))) 1 = _
  rw [map_sum, LinearMap.sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [op_mul, map_mul, ht, hd]
  change -(d i (θ (x i) * 1)) = _
  rw [mul_one]

/-- In coordinates the anti-automorphism with `x_i ↦ x_i` and `∂_i ↦ -∂_i` is the formal adjoint of
`dx_1 ∧ … ∧ dx_n`. -/
theorem isFormalAdjoint_of_coordinates [Nontrivial A] [DecidableEq ι]
    (hx : ∀ i j, d i (x j) = if i = j then 1 else 0)
    (hgen : ∀ θ : Derivation k A A, (∀ i, θ (x i) = 0) → θ = 0)
    (t : (Algebra.diffOp k A)ᵐᵒᵖ ≃ₐ[k] Algebra.diffOp k A)
    (ht : ∀ a, t (op (funOp k a)) = funOp k a) (hd : ∀ i, t (op (derOp (d i))) = -derOp (d i)) :
    IsFormalAdjoint t := by
  let e : Fin (Module.finrank A (Derivation k A A)) ≃ ι :=
    (finCongr (Module.finrank_eq_card_basis (derivationBasis hx hgen))).trans
      (Fintype.equivFin ι).symm
  have hx' (i j) : d (e i) (x (e j)) = if i = j then 1 else 0 := by
    simp only [hx, e.apply_eq_iff_eq]
  have hgen' (θ : Derivation k A A) (h : ∀ i, θ (x (e i)) = 0) : θ = 0 :=
    hgen θ fun i => by simpa using h (e.symm i)
  refine ⟨(derivationBasis (x := x ∘ e) (d := d ∘ e) hx' hgen').det,
    bijective_smul_det (x := x ∘ e) (d := d ∘ e) hx' hgen',
    fun θ P hP => AlternatingMap.ext fun v => ?_⟩
  obtain rfl : P = derOp θ := Subtype.ext (LinearMap.ext hP)
  have h1 := lieDerivative_det (x := x ∘ e) (d := d ∘ e) hx' hgen' θ v
  rw [AlternatingMap.neg_apply, lieDeriv_derivation_apply, h1, AlternatingMap.smul_apply,
    smul_eq_mul, apply_one_eq_neg_divergence hx hgen t ht hd, neg_mul]
  congr 2
  exact (Equiv.sum_comp e fun i => d i (θ (x i))).symm

omit [Fintype ι] in
/-- The formal adjoints of two volume forms on a smooth algebra are conjugate by a unit. -/
theorem IsFormalAdjoint.exists_unit [CharZero k] [Algebra.FormallySmooth k A]
    [Algebra.FiniteType k A] {s t : (Algebra.diffOp k A)ᵐᵒᵖ ≃ₐ[k] Algebra.diffOp k A}
    (hs : IsFormalAdjoint s) (ht : IsFormalAdjoint t)
    (hsf : ∀ a, s (op (funOp k a)) = funOp k a) (htf : ∀ a, t (op (funOp k a)) = funOp k a) :
    ∃ u : Aˣ, ∀ P, funOp k (u : A) * t (op P) = s (op P) * funOp k (u : A) := by
  obtain ⟨ω, hω, hsω⟩ := hs
  obtain ⟨ω', hω', htω'⟩ := ht
  obtain ⟨u, -, hu⟩ := exists_unit_funOp_mul_eq (s := s.toAlgHom) (t := t.toAlgHom) hsf htf hω hω'
    (fun θ v => (DFunLike.congr_fun (hsω θ (derOp θ) fun _ => rfl) v).trans
      (congrArg Neg.neg (lieDeriv_derivation_apply θ ω v)))
    fun θ v => (DFunLike.congr_fun (htω' θ (derOp θ) fun _ => rfl) v).trans
      (congrArg Neg.neg (lieDeriv_derivation_apply θ ω' v))
  exact ⟨u, hu⟩

end ComplementaryLemmas.DirectImage
