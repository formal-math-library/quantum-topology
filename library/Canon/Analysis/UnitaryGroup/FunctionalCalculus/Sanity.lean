/-
Tests for the functional calculus of a unitary group.
-/
import Canon.Analysis.UnitaryGroup.FunctionalCalculus
import Canon.Analysis.UnitaryGroup.Schrodinger
import Canon.Lemmas.Analysis.UnitaryGroup.Schrodinger
import Canon.Lemmas.Supplements.BoundedGenerator

/-!
# Tests for the functional calculus

* the function `x ↦ exp (i t x)` is taken to the member `U t`;
* `⟪v, f(A) v⟫` is the integral of `f` against a finite measure with Fourier transform
  `t ↦ ⟪v, U t v⟫`, and bounded pointwise convergence of functions gives strong convergence, so
  no homomorphism that only has the right values on the exponentials will do;
* these two properties determine the homomorphism;
* for the group `exp (i a t)` the operator `f(A)` is multiplication by `f a`;
* for the group `exp (i t A)` of a bounded self-adjoint operator `A` the operator `f(A)` is that of
  the continuous functional calculus `cfc`;
* for the multiplications by `exp (i t x_i)` on `L²(ℝ^I)` it is multiplication by `f (x_i)`.
-/

noncomputable section

open MeasureTheory Filter
open scoped BoundedContinuousFunction InnerProductSpace Topology

namespace UnitaryGroup.CalculusSanity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : ℝ → H →L[ℂ] H}

/-- A function with the values `exp (i t x)` goes to `U t`. -/
theorem functionalCalculus_exp (hU : UnitaryGroup U) (t : ℝ) (f : ℝ →ᵇ ℂ)
    (hf : ∀ x : ℝ, f x = Complex.exp ((t * x : ℝ) * Complex.I)) :
    hU.functionalCalculus f = U t := by
  rw [show f = TrigPoly.char t from DFunLike.ext _ _ fun x => by rw [hf, TrigPoly.char_apply]]
  rw [hU.functionalCalculus_eq_calculus]
  exact hU.calculus_char t

/-- The diagonal matrix coefficients are the integrals against a finite measure whose Fourier
transform is that of the group. -/
theorem exists_measure (hU : UnitaryGroup U) (v : H) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ t, charFun μ t = ⟪v, U t v⟫_ℂ) ∧
      ∀ f : ℝ →ᵇ ℂ, ⟪v, hU.functionalCalculus f v⟫_ℂ = ∫ x, f x ∂μ :=
  ⟨hU.spectralMeasure v, inferInstance, fun t => (hU.exists_spectralMeasure v).choose_spec.2 t,
    fun f => by rw [hU.functionalCalculus_eq_calculus]; exact hU.inner_calculus f v⟩

/-- Bounded pointwise convergence of functions gives strong convergence of the operators. -/
theorem tendsto_functionalCalculus (hU : UnitaryGroup U) {F : ℕ → ℝ →ᵇ ℂ} {f : ℝ →ᵇ ℂ} {C : ℝ}
    (hC : ∀ n, ‖F n‖ ≤ C) (hF : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) (v : H) :
    Tendsto (fun n => hU.functionalCalculus (F n) v) atTop (𝓝 (hU.functionalCalculus f v)) :=
  hU.functionalCalculus_eq_calculus ▸ hU.tendsto_calculus hC hF v

/-- A `*`-homomorphism which takes `x ↦ exp (i t x)` to `U t` and is strongly continuous along
bounded pointwise convergence is the functional calculus. -/
theorem functionalCalculus_unique (hU : UnitaryGroup U) (φ : (ℝ →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hexp : ∀ t, φ (TrigPoly.char t) = U t)
    (hcont : ∀ (F : ℕ → ℝ →ᵇ ℂ) (f : ℝ →ᵇ ℂ) (C : ℝ), (∀ n, ‖F n‖ ≤ C) →
      (∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) →
        ∀ v, Tendsto (fun n => φ (F n) v) atTop (𝓝 (φ f v))) :
    φ = hU.functionalCalculus := by
  rw [hU.functionalCalculus_eq_calculus]
  ext f v
  obtain ⟨P, ⟨C, hC⟩, hf⟩ := TrigPoly.exists_tendsto f
  have key : ∀ R : AddMonoidAlgebra ℂ ℝ, φ (TrigPoly.eval R) = hU.trigOp R := fun R => by
    induction R using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add R S hR hS => simp [hR, hS]
    | single t w => simp [trigOp_single, TrigPoly.eval_single, hexp]
  refine tendsto_nhds_unique (hcont _ f C hC hf v) ?_
  simp only [key]
  exact hU.tendsto_trigOp hC hf v

/-- For a group of scalars `exp (i a t)` the operator `f(A)` is `f a`. -/
theorem functionalCalculus_scalar (hU : UnitaryGroup U) (a : ℝ)
    (h : ∀ t, U t = Complex.exp ((t * a : ℝ) * Complex.I) • 1) (f : ℝ →ᵇ ℂ) :
    hU.functionalCalculus f = f a • 1 := by
  rw [hU.functionalCalculus_eq_calculus]
  ext v
  obtain ⟨⟨C, hC⟩, hf⟩ := (TrigPoly.exists_tendsto f).choose_spec
  have key : ∀ P : AddMonoidAlgebra ℂ ℝ, hU.trigOp P v = TrigPoly.eval P a • v := fun P => by
    induction P using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add P Q hP hQ => simp [hP, hQ, add_smul]
    | single t w => simp [trigOp_single, TrigPoly.eval_single, h, smul_smul]
  refine tendsto_nhds_unique (hU.tendsto_trigOp hC hf v) ?_
  simp only [key, smul_apply, one_apply_eq_self]
  exact (hf a).smul_const v

/-- For the group `exp (i t A)` of a bounded self-adjoint operator `A` the operator `f(A)` is that
of the continuous functional calculus. -/
theorem functionalCalculus_eq_cfc (hU : UnitaryGroup U) {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (h : ∀ t : ℝ, U t = NormedSpace.exp ((t * Complex.I : ℂ) • A)) (f : ℝ →ᵇ ℂ) :
    hU.functionalCalculus f = cfc (fun z : ℂ => f z.re) A := by
  rw [hU.functionalCalculus_eq_calculus, Supplements.calculus_eq_cfc hU hA h]

/-- For the group of multiplications by `exp (i t x_i)` the operator `f(A)` multiplies by
`f (x_i)`. -/
theorem functionalCalculus_positionGroup {I : Type*} [Fintype I] (i : I) (f : ℝ →ᵇ ℂ)
    (h : Schrodinger.L2 I) :
    ((Schrodinger.unitaryGroup_positionGroup i).functionalCalculus f h : (I → ℝ) → ℂ)
      =ᵐ[volume] fun x => f (x i) * h x := by
  rw [UnitaryGroup.functionalCalculus_eq_calculus]
  set hQ := Schrodinger.unitaryGroup_positionGroup (I := I) i
  obtain ⟨⟨C, hC⟩, hf⟩ := (TrigPoly.exists_tendsto f).choose_spec
  set P := (TrigPoly.exists_tendsto f).choose
  have key : ∀ R : AddMonoidAlgebra ℂ ℝ,
      (hQ.trigOp R h : (I → ℝ) → ℂ) =ᵐ[volume] fun x => TrigPoly.eval R (x i) * h x := fun R => by
    induction R using AddMonoidAlgebra.induction_linear with
    | zero =>
      rw [_root_.map_zero, _root_.map_zero]
      change ((0 : Schrodinger.L2 I) : (I → ℝ) → ℂ) =ᵐ[volume] fun x => (0 : ℝ →ᵇ ℂ) (x i) * h x
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (I → ℝ))] with x hx
      rw [hx]
      simp
    | add R S hR hS =>
      rw [_root_.map_add, add_apply]
      filter_upwards [hR, hS, Lp.coeFn_add (hQ.trigOp R h) (hQ.trigOp S h)] with x h1 h2 h3
      rw [h3, Pi.add_apply, h1, h2, _root_.map_add, BoundedContinuousFunction.add_apply, add_mul]
    | single t w =>
      rw [trigOp_single, smul_apply]
      filter_upwards [Lp.coeFn_smul w (Schrodinger.positionGroup i t h),
        Schrodinger.coeFn_phase ⟨fun x => t * x i, by fun_prop⟩ h] with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, show (Schrodinger.positionGroup i t h : (I → ℝ) → ℂ) x =
        _ from h2, TrigPoly.eval_single, BoundedContinuousFunction.coe_smul]
      simp [mul_assoc]
  have hlim := hQ.tendsto_trigOp (P := P) hC hf h
  obtain ⟨s, hs, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.2 fun n => key (P n)] with x h1 h2
  refine tendsto_nhds_unique h1 ?_
  simp only [h2]
  exact ((hf (x i)).comp hs.tendsto_atTop).mul_const (h x)

end UnitaryGroup.CalculusSanity

end
