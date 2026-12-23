import Canon.RepresentationTheory.GeometricLanglands.Oper.Local
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Laurent

/-! Sturm–Liouville operators with given coefficients on a chart with a coordinate, for instance the
affine line and the punctured line. -/

open scoped TensorProduct LaurentPolynomial Polynomial
open LaurentPolynomial

namespace ComplementaryLemmas.SturmLiouville

/-- On a chart with a coordinate `x`, on which every differential is `dr = δ(r) dx`, and for a
unit `p`, the operator `f ↦ (p f'' + p' f' + c f) dx` is a Sturm–Liouville operator. -/
theorem exists_operator {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
    (δ : Derivation k R R) (x : R) (hx : δ x = 1)
    (hδ : ∀ r, KaehlerDifferential.D k R r = δ r • KaehlerDifferential.D k R x)
    (p : Rˣ) (c : R) :
    ∃ D : AlgebraicGeometry.SturmLiouvilleOperator k R R, ∀ f, D.toLinearMap f =
      (p * δ (δ f) + δ p * δ f + c * f) •
        ((LinearMap.id : Module.Dual R R) ⊗ₜ[R] KaehlerDifferential.D k R x) := by
  set e : Module.Dual R R ⊗[R] Ω[R⁄k] :=
    (LinearMap.id : Module.Dual R R) ⊗ₜ[R] KaehlerDifferential.D k R x with he
  let P : R →ₗ[k] Module.Dual R R ⊗[R] Ω[R⁄k] :=
    { toFun := fun f => ((p : R) * δ (δ f) + δ p * δ f + c * f) • e
      map_add' := fun f g => by
        rw [← add_smul]; congr 1; simp only [map_add]; ring
      map_smul' := fun t f => by
        simp only [δ.map_smul, RingHom.id_apply]
        rw [← smul_assoc]
        congr 1
        simp only [mul_smul_comm, smul_add] }
  have hP (f : R) : P f = ((p : R) * δ (δ f) + δ p * δ f + c * f) • e := rfl
  have h1 (r f : R) : P.smulCommutator r f =
      ((p : R) * (2 * δ r * δ f + δ (δ r) * f) + δ p * δ r * f) • e := by
    change P (r • f) + (-r) • P f = _
    rw [hP, hP, smul_smul, ← add_smul]
    congr 1
    simp only [smul_eq_mul, Derivation.leibniz, map_add]
    ring
  have h2 (r s f : R) : (P.smulCommutator r).smulCommutator s f =
      (2 * p * δ r * δ s * f) • e := by
    change P.smulCommutator r (s • f) + (-s) • P.smulCommutator r f = _
    rw [h1, h1, smul_smul, ← add_smul]
    congr 1
    simp only [smul_eq_mul, Derivation.leibniz]
    ring
  have hpair (f g : R) : dualTensorHom R R Ω[R⁄k] (P f) g =
      (((p : R) * δ (δ f) + δ p * δ f + c * f) * g) • KaehlerDifferential.D k R x := by
    rw [hP, he, map_smul, LinearMap.smul_apply, dualTensorHom_apply, LinearMap.id_apply, smul_smul]
  let B : R →ₗ[k] R →ₗ[k] R := LinearMap.mk₂ k (fun f g => (p : R) * (δ f * g - f * δ g))
    (fun f f' g => by simp only [map_add]; ring)
    (fun t f g => by simp only [δ.map_smul, smul_mul_assoc, ← smul_sub, mul_smul_comm])
    (fun f g g' => by simp only [map_add]; ring)
    (fun t f g => by simp only [δ.map_smul, mul_smul_comm, ← smul_sub])
  have hB (f g : R) : B f g = (p : R) * (δ f * g - f * δ g) := rfl
  refine ⟨⟨P, fun r s t => LinearMap.ext fun f => ?_, ⟨B, fun b r s => LinearMap.ext fun f => ?_,
    fun a r s => LinearMap.ext fun f => ?_, fun a b => ?_⟩, ?_⟩, fun f => hP f⟩
  · change (P.smulCommutator r).smulCommutator s (t • f) +
      (-t) • (P.smulCommutator r).smulCommutator s f = 0
    rw [h2, h2, smul_smul, ← add_smul, smul_eq_mul]
    exact (congrArg (· • e) (by ring)).trans (zero_smul R e)
  · change (B (r • s • f) b + (-r) • B (s • f) b) + (-s) • (B (r • f) b + (-r) • B f b) = 0
    simp only [hB, smul_eq_mul, Derivation.leibniz]
    ring
  · change (B a (r • s • f) + (-r) • B a (s • f)) + (-s) • (B a (r • f) + (-r) • B a f) = 0
    simp only [hB, smul_eq_mul, Derivation.leibniz]
    ring
  · rw [hpair, hpair, ← sub_smul, hδ (B a b), hB]
    congr 1
    simp only [Derivation.leibniz, map_sub, smul_eq_mul]
    ring
  · refine Submodule.eq_top_iff'.2 fun n => ?_
    have he' : e ∈ Submodule.span R
        {n | ∃ (r s : R) (a : R), (P.smulCommutator r).smulCommutator s a = n} := by
      refine Submodule.subset_span ⟨x, x, ⅟2 * ↑p⁻¹, ?_⟩
      rw [h2, hx]
      refine (congrArg (· • e) ?_).trans (one_smul R e)
      calc 2 * (p : R) * 1 * 1 * (⅟2 * ↑p⁻¹) = (2 * ⅟2) * (p * ↑p⁻¹) := by ring
        _ = 1 := by rw [mul_invOf_self, Units.mul_inv, one_mul]
    induction n using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add n n' hn hn' => exact add_mem hn hn'
    | tmul f w =>
      have hw : w ∈ Submodule.span R (Set.range (KaehlerDifferential.D k R)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      have hf : f = f 1 • (LinearMap.id : Module.Dual R R) := LinearMap.ext_ring (by simp)
      induction hw using Submodule.span_induction with
      | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
      | add w w' _ _ hw hw' => rw [TensorProduct.tmul_add]; exact add_mem hw hw'
      | smul r w _ hw => rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ r hw
      | mem w hw =>
        obtain ⟨r, rfl⟩ := hw
        rw [hδ, hf, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ he')

/-- The derivation `d/dT` of the Laurent polynomials: `dr = (dr/dT) dT`. -/
theorem exists_derivation_laurent : ∃ δ : Derivation ℚ ℚ[T;T⁻¹] ℚ[T;T⁻¹], δ (T 1) = 1 ∧
    ∀ r, KaehlerDifferential.D ℚ ℚ[T;T⁻¹] r = δ r • KaehlerDifferential.D ℚ ℚ[T;T⁻¹] (T 1) := by
  let L : ℚ[T;T⁻¹] →ₗ[ℚ] ℚ[T;T⁻¹] :=
    (Finsupp.linearCombination ℚ fun n : ℤ => (n : ℚ) • (T (n - 1) : ℚ[T;T⁻¹])) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap
  have hL (a : ℚ) (n : ℤ) : L (C a * T n) = (a * n) • T (n - 1) := by
    rw [← single_eq_C_mul_T]
    simp only [L, LinearMap.comp_apply]
    erw [Finsupp.linearCombination_single]
    rw [smul_smul]
  let δ : Derivation ℚ ℚ[T;T⁻¹] ℚ[T;T⁻¹] := Derivation.mk' L fun f g => by
    induction f using LaurentPolynomial.induction_on' with
    | add f f' hf hf' => simp only [add_mul, map_add, hf, hf', smul_eq_mul]; ring
    | C_mul_T n a =>
      induction g using LaurentPolynomial.induction_on' with
      | add g g' hg hg' => simp only [mul_add, map_add, hg, hg', smul_eq_mul]; ring
      | C_mul_T m b =>
        have e : C a * T n * (C b * T m) = C (a * b) * T (n + m) := by
          rw [map_mul, T_add]; ring
        rw [e, hL, hL, hL]
        simp only [smul_eq_mul, LaurentPolynomial.smul_eq_C_mul, map_mul]
        have e1 : (T (n + m - 1) : ℚ[T;T⁻¹]) = T n * T (m - 1) := by rw [← T_add]; congr 1; ring
        have e2 : (T m * T (n - 1) : ℚ[T;T⁻¹]) = T n * T (m - 1) := by
          rw [← T_add, ← T_add]; congr 1; ring
        rw [e1]
        push_cast
        rw [map_add]
        linear_combination (-(C a * C b * C (n : ℚ)) : ℚ[T;T⁻¹]) * e2
  have hT : δ (T 1) = 1 := by
    change L (T 1) = 1
    have := hL 1 1
    simpa using this
  refine ⟨δ, hT, fun r => ?_⟩
  let d : Derivation ℚ ℚ[T;T⁻¹] Ω[ℚ[T;T⁻¹]⁄ℚ] :=
    (LinearMap.toSpanSingleton ℚ[T;T⁻¹] _ (KaehlerDifferential.D ℚ ℚ[T;T⁻¹] (T 1))).compDer δ
  have hd (r : ℚ[T;T⁻¹]) : d r = δ r • KaehlerDifferential.D ℚ ℚ[T;T⁻¹] (T 1) := rfl
  have hd1 : d (T 1) = KaehlerDifferential.D ℚ ℚ[T;T⁻¹] (T 1) := by rw [hd, hT, one_smul]
  have hinv : (T (-1) * T 1 : ℚ[T;T⁻¹]) = 1 := by rw [← T_add]; rfl
  have hd2 : d (T (-1)) = KaehlerDifferential.D ℚ ℚ[T;T⁻¹] (T (-1)) := by
    rw [d.leibniz_of_mul_eq_one hinv, Derivation.leibniz_of_mul_eq_one _ hinv, hd1]
  rw [← hd]
  induction r using LaurentPolynomial.induction_on with
  | h_C a => rw [C_eq_algebraMap, Derivation.map_algebraMap, Derivation.map_algebraMap]
  | h_add hp hq => rw [map_add, map_add, hp, hq]
  | h_C_mul_T n a h => rw [T_add, ← mul_assoc, Derivation.leibniz, d.leibniz, h, hd1]
  | h_C_mul_T_Z n a h =>
    rw [sub_eq_add_neg, T_add, ← mul_assoc, Derivation.leibniz, d.leibniz, h, hd2]

/-- If `M ⊗ M` and `R ⊗ M` are trivial, the section `e` of `M` with `φ(1 ⊗ e) = 1` generates `M`,
and its square is a unit. -/
theorem exists_generator {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (q : M ⊗[R] M ≃ₗ[R] R) (φ : R ⊗[R] M ≃ₗ[R] R) :
    ∃ e : M, φ (1 ⊗ₜ e) = 1 ∧ IsUnit (q (e ⊗ₜ e)) := by
  set e : M := TensorProduct.lid R M (φ.symm 1) with he
  have hφ : φ (1 ⊗ₜ e) = 1 := by
    rw [← TensorProduct.lid_symm_apply, he, LinearEquiv.symm_apply_apply, φ.apply_symm_apply]
  have hm (m : M) : m = φ (1 ⊗ₜ m) • e := by
    refine (TensorProduct.lid R M).symm.injective (φ.injective ?_)
    rw [TensorProduct.lid_symm_apply, TensorProduct.lid_symm_apply, TensorProduct.tmul_smul,
      map_smul, hφ, smul_eq_mul, mul_one]
  have hq (z : M ⊗[R] M) : q (e ⊗ₜ e) ∣ q z := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact dvd_zero _
    | add z z' h h' => rw [map_add]; exact dvd_add h h'
    | tmul m n =>
      rw [hm m, hm n, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul, map_smul]
      exact ((dvd_refl _).mul_left _).mul_left _
  exact ⟨e, hφ, isUnit_of_dvd_one (by simpa using hq (q.symm 1))⟩

/-- On the affine line `dp = p' dX`. -/
theorem kaehlerD_polynomial (p : ℚ[X]) : KaehlerDifferential.D ℚ ℚ[X] p =
    Polynomial.derivative' p • KaehlerDifferential.D ℚ ℚ[X] Polynomial.X := by
  simpa only [Polynomial.aeval_X_left, AlgHom.coe_id, id_eq, Polynomial.derivative'_apply] using
    (KaehlerDifferential.D ℚ ℚ[X]).map_aeval p Polynomial.X

end ComplementaryLemmas.SturmLiouville
