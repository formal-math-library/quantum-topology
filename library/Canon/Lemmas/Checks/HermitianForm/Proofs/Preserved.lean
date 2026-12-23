/-
The Hermitian form of the theory is non-degenerate and the quantum representation preserves it.
-/
import Canon.Bridge.Proofs.WRT.SO3Form.Transfer
import Canon.Bridge.Proofs.WRT.SO3Implementers.Representation
import Canon.Bridge.Proofs.WRT.SO3Implementers.UnitaryTwist

/-!
# The invariant Hermitian form

At every root of the theory `WRT.IsBHMVHermitianForm` is non-degenerate and every value of the
quantum representation has a representative that preserves it.  At `A = i ^ p e ^ (2 π i / 4 p)`
there is such a form and it is positive definite.

## Main results

* `Checks.HermitianForm.eq_zero_of_forall_apply_eq_zero`: the form is non-degenerate.
* `Checks.HermitianForm.exists_isometry`: the quantum representation preserves it.
* `Checks.HermitianForm.exists_form_pos`: the positive form.
-/

noncomputable section

open Set Function Polynomial WRT Skein
open scoped Manifold ContDiff

namespace Checks.HermitianForm

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S]

/-- **The form is non-degenerate.** -/
theorem eq_zero_of_forall_apply_eq_zero [CompactSpace S] {o : Manifold.Orientation (𝓡 2) S}
    {g p : ℕ} {s : HeegaardSplitting o g} {A : ℂˣ}
    {B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
    (hB : IsBHMVHermitianForm s p A B) {v : BHMVSpace s ℂ A} (hv : ∀ w, B v w = 0) : v = 0 := by
  obtain ⟨⟨-, hp, hA⟩, -⟩ := id hB
  obtain ⟨ρ, hρ, hsurj⟩ :=
    s.exists_surjective_algHom_skeinOperator hp (IsPrimitiveRoot.coe_units_iff.2 hA)
  have hx : ∀ x : Skein.SkeinAlgebra o ℂ A, ∀ w, B (ρ x v) w = 0 := fun x => by
    induction x using SkeinModule.induction_on with
    | hmk L =>
      intro w
      rw [hρ, s.form_adjoint hB L (L.map heightMirror) (SkeinAlgebra.coe_map_heightMirror o L)]
      exact hv _
    | hadd x y hx hy =>
      intro w
      rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hx, hy, add_zero]
    | hsmul r x hx =>
      intro w
      rw [map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hx, smul_zero]
  by_contra hne
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ (BHMVSpace s ℂ A), φ v ≠ 0 :=
    not_forall.1 fun h => hne ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 h)
  obtain ⟨x, hx'⟩ := hsurj ((φ v)⁻¹ • φ.smulRight (BHMVSpace.ofLink s ℂ A ∅))
  have h := hx x (BHMVSpace.ofLink s ℂ A ∅)
  rw [hx', LinearMap.smul_apply, LinearMap.smulRight_apply, inv_smul_smul₀ hφ,
    s.form_norm_empty hB] at h
  exact zpow_ne_zero _ (totalDimension_ne_zero hA hp) (Complex.ofReal_eq_zero.1 h)

/-- A polynomial in a self-adjoint operator is adjoint to the conjugate polynomial. -/
private theorem apply_aeval {V : Type*} [AddCommGroup V] [Module ℂ V]
    {B : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ} {x : Module.End ℂ V}
    (hx : ∀ v w, B (x v) w = B v (x w)) (P : ℂ[X]) (v w : V) :
    B (aeval x P v) w = B v (aeval x (P.map (starRingEnd ℂ)) w) := by
  induction P using Polynomial.induction_on' generalizing v w with
  | add P Q hP hQ => simp [hP, hQ]
  | monomial k a =>
    have hpow : ∀ v w, B ((x ^ k) v) w = B v ((x ^ k) w) := by
      induction k with
      | zero => simp
      | succ k ih =>
        intro v w
        rw [pow_succ, Module.End.mul_apply, ih, hx, ← Module.End.mul_apply, ← pow_succ', pow_succ]
    rw [map_monomial, aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul, LinearMap.smul_apply,
      hpow, map_smulₛₗ, starRingEnd_self_apply]

/-- **The quantum representation preserves the form.** -/
theorem exists_isometry {g p : ℕ} (hg : 1 ≤ g) (Sg : Surface.ClosedOriented S g)
    (s : HeegaardSplitting Sg.orientation g) {A : ℂˣ}
    {B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
    (hB : IsBHMVHermitianForm s p A B)
    {R : Surface.Mod Sg.orientation (∅ : Set S) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
      Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)}
    (hR : IsQuantumRepresentation s p A R) (φ : Surface.Mod Sg.orientation (∅ : Set S)) :
    ∃ T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A, QuotientGroup.mk T = R φ ∧
      ∀ v w, B (T v) (T w) = B v w := by
  have : CompactSpace S := Sg.isOfType.compactSpace
  obtain ⟨⟨⟨m, rfl⟩, hp, hA⟩, -⟩ := id hB
  have hm : 1 ≤ m := by omega
  have hAc : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)) := IsPrimitiveRoot.coe_units_iff.2 hA
  obtain ⟨ρ, hρ, hsurj⟩ := s.exists_surjective_algHom_skeinOperator hp hAc
  obtain ⟨c, hc, htw⟩ := Sg.exists_humphriesSystem hg
  choose! τ hτ using htw
  have hsm : ∀ i ∈ Surface.humphriesIndices g, Surface.IsSmoothLoop (𝓡 2) (c i) := fun i hi => by
    obtain ⟨e, he, -, -, -, hcore, -⟩ :=
      Surface.exists_band_of_isDehnTwist (hτ i hi) isOpen_univ (subset_univ _)
    rw [← hcore]
    exact isSmoothLoop_range_curve (he.parallel 0)
  have htop := adjoin_humphriesSystem_eq_top (R := ℂ) hg Sg
    (HeegaardSplitting.isUnit_sq_sub_inv_sq hm hAc) hc hsm
  let I : Subgroup (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) :=
    { carrier := {T | ∀ v w, B (T v) (T w) = B v w}
      one_mem' := fun _ _ => rfl
      mul_mem' := fun {T T'} h h' v w => (h _ _).trans (h' v w)
      inv_mem' := fun {T} h v w => by
        rw [← h]
        exact congrArg₂ (fun a b => B a b) (T.apply_symm_apply v) (T.apply_symm_apply w) }
  have hle : Subgroup.closure (τ '' (Surface.humphriesIndices g : Set ℕ)) ≤
      (I.map (QuotientGroup.mk' _)).comap R := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (τ i)
    obtain ⟨T, hT, hpol⟩ := s.exists_twist_implementer_eq hρ hm hAc hc hsm htop hi (hτ i hi) hf
    refine ⟨T, fun v w => ?_, ((s.mk_eq_apply_iff hρ hsurj hR f T).2 hT).trans (by rw [hf])⟩
    obtain ⟨a, ha⟩ := (hsm i hi).exists_simpleClosedCurve
    obtain ⟨hS, hC⟩ := s.aeval_skeinOperator_curveClass_eq_zero hm hAc ρ hρ a
    rw [ha] at hS hC
    have hself : ∀ v w, B (ρ (curveClass Sg.orientation ℂ A (c i)) v) w =
        B v (ρ (curveClass Sg.orientation ℂ A (c i)) w) := fun v w => by
      obtain ⟨L, hL⟩ := exists_framedLink_curve a
      rw [← ha, hρ, curveClass_eq_mk_of_coe_eq (o := Sg.orientation) (R := ℂ) (A := A) hL]
      refine s.form_adjoint hB L L ?_ v w
      rw [hL, prodMap_image_prod, image_id, image_neg_Icc, neg_neg]
    have h1 := Canon.Skein.aeval_eq_zero_of_eval_loopEigen_of_odd hA hS hC
      (Q := (Canon.Skein.oddTwistPolynomial A m).map (starRingEnd ℂ) *
        Canon.Skein.oddTwistPolynomial A m - 1) fun j hj => by
      rw [eval_sub, eval_mul, eval_one]
      nth_rw 1 [← HeegaardSplitting.conj_loopEigen hAc j]
      rw [eval_map_apply, Canon.Skein.eval_oddTwistPolynomial hA hj,
        HeegaardSplitting.conj_mul_twistValue hAc, sub_self]
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h1
    show B (T.toLinearMap v) (T.toLinearMap w) = B v w
    rw [hpol, apply_aeval hself, ← Module.End.mul_apply, h1, Module.End.one_apply]
  obtain ⟨T, hT, hTφ⟩ := hle (Surface.DehnLickorish.closure_twists_eq_top Sg hg hc hτ ▸
    Subgroup.mem_top φ)
  exact ⟨T, hTφ, hT⟩

/-- **At `A = i ^ p e ^ (2 π i / 4 p)` the form is positive definite.** -/
theorem exists_form_pos {g p : ℕ} (hp : Odd p) (h5 : 5 ≤ p) (hg : 2 ≤ g)
    (Sg : Surface.ClosedOriented S g) (s : HeegaardSplitting Sg.orientation g) {A : ℂˣ}
    (hA : (A : ℂ) = Complex.I ^ p * Complex.exp (2 * Real.pi * Complex.I / (4 * p))) :
    ∃ B, IsBHMVHermitianForm s p A B ∧ ∀ v, v ≠ 0 → 0 < (B v v).re := by
  obtain ⟨m, rfl⟩ := hp
  have h0 : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine exists_positive_form (by omega) hg ?_ ?_ Sg s
  · have hco : Nat.Coprime (2 * m ^ 2 + 2 * m + 1) (2 * (2 * m + 1)) :=
      Nat.Coprime.mul_right (Nat.coprime_two_right.2 ⟨m ^ 2 + m, by ring⟩)
        (Nat.isCoprime_iff_coprime.1 ⟨2, -(2 * m + 1), by push_cast; ring⟩)
    convert Complex.isPrimitiveRoot_exp_of_coprime _ _ (by omega) hco using 1
    have hI : Complex.I ^ (2 * m + 1) =
        Complex.exp ((2 * m + 1 : ℕ) * (Real.pi / 2 * Complex.I)) := by
      rw [Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
    rw [hA, hI, ← Complex.exp_add]
    congr 1
    push_cast at h0 ⊢
    field_simp
    ring
  · have hA2 : (A : ℂ) ^ 2 = -Complex.exp (Real.pi / (2 * m + 1) * Complex.I) := by
      rw [hA, mul_pow, ← pow_mul, mul_comm (2 * m + 1), pow_mul, Complex.I_sq,
        (odd_two_mul_add_one m).neg_one_pow, neg_one_mul, ← Complex.exp_nat_mul]
      congr 2
      push_cast at h0 ⊢
      field_simp
      ring
    rw [Units.val_inv_eq_inv_val, inv_pow, hA2, inv_neg, ← Complex.exp_neg, ← neg_add, neg_neg]
    push_cast
    rw [Complex.two_cos, neg_mul]

end Checks.HermitianForm

end
