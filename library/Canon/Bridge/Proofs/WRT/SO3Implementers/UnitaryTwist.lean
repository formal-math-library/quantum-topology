/-
The unitary implementer of a twist and its spectral projections.
-/
import Canon.Bridge.Proofs.WRT.SO3Implementers.Unitary

/-!
# Unitary twists

At a primitive `2r`-th root of unity with `r = 2m + 1` the values of a curve round `j < m` strands
are real and the twists of the colours have absolute value one.  So in an orthonormal basis a curve
has Hermitian spectral projections, and its twist polynomial is a unitary implementer of the twist.

## Main results

* `Canon.Skein.aeval_eq_sum_spectral`: a polynomial in a curve through its spectral projections.
* `WRT.HeegaardSplitting.spectral_curve`: the spectral projections in an orthonormal basis.
* `WRT.HeegaardSplitting.exists_unitary_twist`: the twist as a combination of the projections.
-/

noncomputable section

open Set Function Polynomial Finset Matrix
open scoped Manifold ContDiff

namespace Canon.Skein

open Encircling (loopEigen)

variable {A : ℂˣ} {m : ℕ} (hA : IsPrimitiveRoot A (2 * (2 * m + 1))) {B : Type*} [Ring B]
  [Algebra ℂ B] {x : B} (hS : aeval x (Chebyshev.S ℂ ((2 * m : ℕ) : ℤ)) = 0)
  (hC : aeval x (Chebyshev.C ℂ ((2 * m + 1 : ℕ) : ℤ) + 2) = 0)
include hA hS hC

/-- A polynomial in `x` is the combination of the spectral projections by its values. -/
theorem aeval_eq_sum_spectral (Q : ℂ[X]) :
    aeval x Q = ∑ j ∈ range m,
      Q.eval (loopEigen A j) • aeval x (Lagrange.basis (range m) (loopEigen A) j) := by
  have h := aeval_eq_zero_of_eval_loopEigen_of_odd hA hS hC
    (Q := Q - ∑ j ∈ range m, C (Q.eval (loopEigen A j)) * Lagrange.basis (range m) (loopEigen A) j)
    fun j hj => by
      rw [eval_sub, eval_finsetSum, sum_eq_single j, eval_mul, eval_C,
        Lagrange.eval_basis_self (injOn_loopEigen_of_odd hA) (mem_range.2 hj), mul_one, sub_self]
      · exact fun i _ hne => by
          rw [eval_mul, Lagrange.eval_basis_of_ne hne (mem_range.2 hj), mul_zero]
      · exact fun h => absurd (mem_range.2 hj) h
  rw [map_sub, sub_eq_zero] at h
  rw [h, map_sum]
  exact sum_congr rfl fun j _ => by rw [map_mul, aeval_C, Algebra.smul_def]

end Canon.Skein

namespace WRT.HeegaardSplitting

open Skein
open Canon.Skein.Encircling (loopEigen)
open Canon.Skein.Slide (twistValue)

/-- A polynomial in a Hermitian matrix has as adjoint the conjugate polynomial. -/
theorem conjTranspose_aeval {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ}
    (hX : X.IsHermitian) (Q : ℂ[X]) :
    (aeval X Q)ᴴ = aeval X (Q.map (starRingEnd ℂ)) := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => simp [conjTranspose_add, hP, hQ]
  | monomial k a =>
    rw [map_monomial, aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, conjTranspose_smul,
      conjTranspose_pow, hX.eq]
    rfl

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
  {o : Manifold.Orientation (𝓡 2) S} {g : ℕ} {s : HeegaardSplitting o g} {A : ℂˣ} {n m : ℕ}
  {B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
  (hB : IsMirrorForm s A B) {b : Module.Basis (Fin n) ℂ (BHMVSpace s ℂ A)}
  (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
  (hm : 1 ≤ m) (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))

omit [T2Space S] [CompactSpace S] in
include hA in
/-- The inverse of the parameter is its conjugate. -/
theorem conj_parameter : starRingEnd ℂ (A : ℂ) = (A : ℂ)⁻¹ :=
  (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hA.pow_eq_one (by omega))).symm

omit [T2Space S] [CompactSpace S] in
include hA in
/-- The values of the loops are real. -/
theorem conj_loopEigen (j : ℕ) : starRingEnd ℂ (loopEigen A j) = loopEigen A j := by
  simp only [Canon.Skein.loopEigen_eq, map_neg, map_add, map_inv₀, map_pow, conj_parameter hA,
    inv_pow, inv_inv]
  ring

omit [T2Space S] [CompactSpace S] in
include hA in
/-- The twists of the colours have absolute value one. -/
theorem conj_mul_twistValue (j : ℕ) :
    starRingEnd ℂ (twistValue A j) * twistValue A j = 1 := by
  rw [twistValue, map_mul, map_pow, map_pow, map_neg, map_one, conj_parameter hA,
    mul_mul_mul_comm, ← mul_pow, ← mul_pow, inv_mul_cancel₀ A.ne_zero]
  norm_num

include hB hb hm hA in
/-- **The spectral projections of a curve** in an orthonormal basis: they are Hermitian, orthogonal
and complete, and the curve acts by the value of the loop on each. -/
theorem spectral_curve (a : Canon.SimpleClosedCurve (𝓡 2) S)
    {ρ : Skein.SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ (BHMVSpace s ℂ A)}
    (hρ : ∀ x, ρ x = skeinOperator s ℂ A x) :
    let X := LinearMap.toMatrixAlgEquiv b (ρ (curveClass o ℂ A a.range))
    let P := fun j => aeval X (Lagrange.basis (range m) (loopEigen A) j)
    (∀ j ∈ range m, (P j).IsHermitian) ∧
      (∀ i ∈ range m, ∀ j ∈ range m, P i * P j = if i = j then P i else 0) ∧
      (∑ j ∈ range m, P j = 1) ∧ (∑ j ∈ range m, loopEigen A j • P j = X) ∧
      (∀ Q : ℂ[X], aeval X Q = ∑ j ∈ range m, Q.eval (loopEigen A j) • P j) := by
  intro X P
  have hA' : IsPrimitiveRoot A (2 * (2 * m + 1)) := IsPrimitiveRoot.coe_units_iff.1 hA
  have hX : X.IsHermitian := by
    show (LinearMap.toMatrix b b (ρ (curveClass o ℂ A a.range))).IsHermitian
    rw [hρ]
    exact isHermitian_toMatrix_curveClass hB hb a
  obtain ⟨hS, hC⟩ := s.aeval_skeinOperator_curveClass_eq_zero hm hA ρ hρ a
  have hS' : aeval X (Chebyshev.S ℂ ((2 * m : ℕ) : ℤ)) = 0 := by
    simp only [X, aeval_algEquiv, AlgHom.comp_apply, hS, map_zero]
  have hC' : aeval X (Chebyshev.C ℂ ((2 * m + 1 : ℕ) : ℤ) + 2) = 0 := by
    simp only [X, aeval_algEquiv, AlgHom.comp_apply, hC, map_zero]
  have hspec := Canon.Skein.aeval_eq_sum_spectral hA' hS' hC'
  have hinj := Canon.Skein.injOn_loopEigen_of_odd hA'
  have hδ : ∀ i ∈ range m, ∀ j ∈ range m,
      (Lagrange.basis (range m) (loopEigen A) i).eval (loopEigen A j) = if i = j then 1 else 0 :=
    fun i hi j hj => by
      split_ifs with h
      · subst h; exact Lagrange.eval_basis_self hinj hi
      · exact Lagrange.eval_basis_of_ne h hj
  refine ⟨fun i hi => ?_, fun i hi j hj => ?_, ?_, ?_, hspec⟩
  · show (aeval X _)ᴴ = P i
    rw [conjTranspose_aeval hX, hspec, sum_eq_single i]
    · nth_rw 1 [← conj_loopEigen hA i]
      rw [eval_map_apply, hδ i hi i hi, if_pos rfl, map_one, one_smul]
    · intro j hj hji
      nth_rw 1 [← conj_loopEigen hA j]
      rw [eval_map_apply, hδ i hi j hj, if_neg (Ne.symm hji), map_zero, zero_smul]
    · exact fun h => absurd hi h
  · show aeval X _ * aeval X _ = _
    rw [← map_mul, hspec, sum_eq_single i]
    · rw [eval_mul, hδ i hi i hi, hδ j hj i hi, if_pos rfl, one_mul]
      by_cases h : i = j
      · rw [if_pos h.symm, if_pos h, one_smul]
      · rw [if_neg (Ne.symm h), if_neg h, zero_smul]
    · intro k hk hki
      rw [eval_mul, hδ i hi k hk, if_neg (Ne.symm hki), zero_mul, zero_smul]
    · exact fun h => absurd hi h
  · have h := hspec 1
    simp only [eval_one, one_smul, map_one] at h
    exact h.symm
  · have h := hspec Polynomial.X
    simp only [eval_X, aeval_X] at h
    exact h.symm

variable {ρ : Skein.SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ (BHMVSpace s ℂ A)}
  (hρ : ∀ x, ρ x = skeinOperator s ℂ A x) {c : ℕ → Set S}

include hB hb hm hA hρ in
/-- **The unitary implementer of a twist** gives the colour `j` its twist on the `j`-th spectral
projection of the curve. -/
theorem exists_unitary_twist (hc : Surface.IsHumphriesSystem g c)
    (hsm : ∀ i ∈ Surface.humphriesIndices g, Surface.IsSmoothLoop (𝓡 2) (c i))
    (htop : Algebra.adjoin ℂ ((fun i => curveClass o ℂ A (c i)) ''
      (Surface.humphriesIndices g : Set ℕ)) = ⊤)
    {i : ℕ} (hi : i ∈ Surface.humphriesIndices g) {φ : Surface.Mod o (∅ : Set S)}
    (hφ : Surface.IsDehnTwist o ∅ (c i) φ) {f : Surface.diffeoGroup o (∅ : Set S)}
    (hf : (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = φ) :
    ∃ (U : unitaryGroup (Fin n) ℂ) (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A),
      Intertwines s A f T ∧ LinearMap.toMatrix b b T.toLinearMap = U ∧
      (U : Matrix (Fin n) (Fin n) ℂ) = ∑ j ∈ range m, twistValue A j •
        aeval (LinearMap.toMatrixAlgEquiv b (ρ (curveClass o ℂ A (c i))))
          (Lagrange.basis (range m) (loopEigen A) j) := by
  have hA' : IsPrimitiveRoot A (2 * (2 * m + 1)) := IsPrimitiveRoot.coe_units_iff.1 hA
  obtain ⟨a, ha⟩ := (hsm i hi).exists_simpleClosedCurve
  obtain ⟨T, hT, hpol⟩ := s.exists_twist_implementer_eq hρ hm hA hc hsm htop hi hφ hf
  obtain ⟨hher, hmul, hsum, -, hspec⟩ := spectral_curve hB hb hm hA a hρ
  rw [ha] at hher hmul hsum hspec
  set X := LinearMap.toMatrixAlgEquiv b (ρ (curveClass o ℂ A (c i)))
  set P := fun j => aeval X (Lagrange.basis (range m) (loopEigen A) j)
  have hM : LinearMap.toMatrix b b T.toLinearMap = ∑ j ∈ range m, twistValue A j • P j := by
    show LinearMap.toMatrixAlgEquiv b T.toLinearMap = _
    rw [hpol, ← AlgEquiv.coe_toAlgHom, ← aeval_algHom_apply, AlgEquiv.coe_toAlgHom, hspec]
    exact sum_congr rfl fun j hj => by
      rw [Canon.Skein.eval_oddTwistPolynomial hA' (mem_range.1 hj)]
  refine ⟨⟨∑ j ∈ range m, twistValue A j • P j, ?_⟩, T, hT, hM, rfl⟩
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_sum, sum_mul, ← hsum]
  refine sum_congr rfl fun j hj => ?_
  rw [conjTranspose_smul, (hher j hj).eq, mul_sum, sum_eq_single j]
  · rw [smul_mul_smul_comm, hmul j hj j hj, if_pos rfl]
    exact (congrArg (· • P j) (conj_mul_twistValue hA j)).trans (one_smul _ _)
  · intro k hk hkj
    rw [smul_mul_smul_comm, hmul j hj k hk, if_neg (Ne.symm hkj), smul_zero]
  · exact fun h => absurd hj h

end WRT.HeegaardSplitting

end
