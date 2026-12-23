/-
The Levi-Civita connection of a metric on `ℝ × S³` in the frame `(∂/∂t, e₁, e₂, e₃)`.
-/
import Canon.Lemmas.InstantonFloer.Gauge
import Canon.Lemmas.InstantonFloer.LeftInvariant
import Canon.Lemmas.InstantonFloer.SobolevSections.ClosedGradient
import Canon.Lemmas.Manifold.Divergence.Determinant

/-!
# The covariant derivative of 1-forms on `ℝ × S³`

The connection that is given by the formula of Koszul is metric and has no torsion.  So the
antisymmetric part of the covariant derivative of a 1-form is its exterior covariant derivative, and
the trace is its covariant divergence.

## Main results

In the namespace `SingularInstanton.CovariantDerivativeTests`:

* `alongFrame_inner_of_sphere`: the product rule for inner products.
* `gradient_sub_gradient_eq`: the antisymmetric part.
* `sum_smul_gradient`: the trace.
-/

open scoped Quaternion Topology RealInnerProductSpace
open MeasureTheory Filter Metric

noncomputable section

namespace SingularInstanton.CovariantDerivativeTests

section Inverse

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
  {A : E → Matrix ι ι ℝ} {p : E}

theorem differentiableAt_det (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) p) :
    DifferentiableAt ℝ (fun y => (A y).det) p := by
  simp only [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ => (HasFDerivAt.finsetProd fun k _ =>
    (hA (σ k) k).hasFDerivAt).differentiableAt.const_mul _

theorem differentiableAt_inv (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) p)
    (h0 : (A p).det ≠ 0) (i j : ι) : DifferentiableAt ℝ (fun y => (A y)⁻¹ i j) p := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine ((differentiableAt_det hA).inv h0).mul (differentiableAt_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact hA k l

theorem fderiv_inv (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) p)
    (h0 : (A p).det ≠ 0) (v : E) (i j : ι) : fderiv ℝ (fun y => (A y)⁻¹ i j) p v =
      -∑ k, ∑ l, (A p)⁻¹ i k * fderiv ℝ (fun y => A y k l) p v * (A p)⁻¹ l j := by
  have h1 (k : ι) : ∑ l, (A p k l * fderiv ℝ (fun y => (A y)⁻¹ l j) p v +
      fderiv ℝ (fun y => A y k l) p v * (A p)⁻¹ l j) = 0 := by
    have h2 : (fun y => ∑ l, A y k l * (A y)⁻¹ l j) =ᶠ[𝓝 p]
        fun _ => (1 : Matrix ι ι ℝ) k j := by
      filter_upwards [(differentiableAt_det hA).continuousAt.eventually_ne h0] with y hy
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hy)]
    have h3 := congrArg (fun L : E →L[ℝ] ℝ => L v) h2.fderiv_eq
    have h4 : HasFDerivAt (fun y => ∑ l, A y k l * (A y)⁻¹ l j) _ p :=
      HasFDerivAt.fun_sum (u := .univ) fun l _ =>
        (hA k l).hasFDerivAt.mul (differentiableAt_inv hA h0 l j).hasFDerivAt
    rw [h4.fderiv] at h3
    simpa [mul_comm] using h3
  have h2 : ∑ k, (A p)⁻¹ i k * ∑ l, A p k l * fderiv ℝ (fun y => (A y)⁻¹ l j) p v =
      fderiv ℝ (fun y => (A y)⁻¹ i j) p v := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← Matrix.mul_apply,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h0)]
    simp [Matrix.one_apply]
  rw [← h2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h3 := h1 k
  rw [Finset.sum_add_distrib, add_eq_zero_iff_eq_neg] at h3
  rw [h3, mul_neg, Finset.mul_sum]
  simp only [mul_assoc]

theorem fderiv_det (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) p)
    (h0 : (A p).det ≠ 0) (v : E) : fderiv ℝ (fun y => (A y).det) p v =
      (A p).det * ∑ k, ∑ l, (A p)⁻¹ k l * fderiv ℝ (fun y => A y l k) p v := by
  have h1 := Manifold.hasFDerivAt_det_of_eq_one (A := fun y => (A p)⁻¹ * A y) (y₀ := p)
    (fun k m => HasFDerivAt.fun_sum (u := .univ) fun l _ =>
      (hA l m).hasFDerivAt.const_mul ((A p)⁻¹ k l))
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h0))
  have h2 := (h1.const_mul (A p).det).fderiv
  have h3 : (fun y => (A p).det * ((A p)⁻¹ * A y).det) = fun y => (A y).det := funext fun y => by
    rw [Matrix.det_mul, ← mul_assoc, ← Matrix.det_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h0), Matrix.det_one, one_mul]
  rw [h3] at h2
  rw [h2]
  simp

end Inverse

/-- The derivatives along the frame of a function that is differentiable near a point. -/
theorem alongFrame_eq_fderiv_frameVector {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → ℍ[ℝ] → F} {t : ℝ} {x : ℍ[ℝ]}
    (hf : DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => f p.1 p.2) (t, x)) (μ : Fin 4) :
    alongFrame μ f t x = fderiv ℝ (fun p : ℝ × ℍ[ℝ] => f p.1 p.2) (t, x) (frameVector μ x) := by
  refine Fin.cases ?_ (fun a => ?_) μ
  · exact (hf.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv
  · have h : HasFDerivAt (f t) _ x :=
      hf.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    exact (frameDeriv_eq_of_hasFDerivAt a h).trans (by simp [frameVector])

theorem frameBracket_comm (μ ν ρ : Fin 4) : frameBracket ν μ ρ = -frameBracket μ ν ρ := by
  refine Fin.cases ?_ (fun a => ?_) μ <;> refine Fin.cases ?_ (fun b => ?_) ν <;>
    refine Fin.cases ?_ (fun c => ?_) ρ <;> simp [frameBracket]
  rw [← inner_neg_left, neg_sub]

variable {G : Gram4} {t : ℝ} {x : ℍ[ℝ]}

/-- The Levi-Civita connection has no torsion. -/
theorem koszul_sub_koszul (hG : ∀ t x, (G t x).IsSymm) (μ ν ρ : Fin 4) :
    koszul G μ ν ρ t x - koszul G ν μ ρ t x = ∑ σ, frameBracket μ ν σ * G t x σ ρ := by
  have h (s y) : G s y ν μ = G s y μ ν := (hG s y).apply μ ν
  have e1 : ∑ σ, frameBracket ν μ σ * G t x σ ρ = -∑ σ, frameBracket μ ν σ * G t x σ ρ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ => by rw [frameBracket_comm μ ν, neg_mul]
  have e2 : ∑ σ, frameBracket ρ ν σ * G t x σ μ = -∑ σ, frameBracket ν ρ σ * G t x σ μ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ => by rw [frameBracket_comm ν ρ, neg_mul]
  have e3 : ∑ σ, frameBracket μ ρ σ * G t x σ ν = -∑ σ, frameBracket ρ μ σ * G t x σ ν := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ => by rw [frameBracket_comm ρ μ, neg_mul]
  simp only [koszul, h, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [e1, e2, e3]
  ring

/-- The Levi-Civita connection is metric. -/
theorem koszul_add_koszul (hG : ∀ t x, (G t x).IsSymm) (μ ν ρ : Fin 4) :
    koszul G μ ν ρ t x + koszul G μ ρ ν t x = alongFrame μ (fun s y => G s y ν ρ) t x := by
  have h (s y) (a b) : G s y a b = G s y b a := (hG s y).apply b a
  have e1 : ∑ σ, frameBracket ρ ν σ * G t x σ μ = -∑ σ, frameBracket ν ρ σ * G t x σ μ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ => by rw [frameBracket_comm ν ρ, neg_mul]
  have e2 : ∑ σ, frameBracket ν μ σ * G t x σ ρ = -∑ σ, frameBracket μ ν σ * G t x σ ρ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ => by rw [frameBracket_comm μ ν, neg_mul]
  have e3 : ∑ σ, frameBracket μ ρ σ * G t x σ ν = -∑ σ, frameBracket ρ μ σ * G t x σ ν := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ => by rw [frameBracket_comm ρ μ, neg_mul]
  have h1 (s y) : G s y ρ ν = G s y ν ρ := h s y _ _
  simp only [koszul, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1]
  rw [e1, e2, e3]
  ring

/-- The component `(μ, ν)` of the covariant derivative of the 1-form `u`, for the connection `A` and
the Levi-Civita connection of `G`. -/
def gradient (G : Gram4) (A u : PairPath) (μ ν : Fin 4) (t : ℝ) (x : ℍ[ℝ]) : ℍ[ℝ] :=
  alongFrame μ (formComponent u ν) t x + ⁅formComponent A μ t x, formComponent u ν t x⁆ -
    ∑ ρ, ∑ σ, (koszul G μ ν σ t x * (G t x)⁻¹ σ ρ) • formComponent u ρ t x

/-- The antisymmetric part of the covariant derivative is the exterior one. -/
theorem gradient_sub_gradient (hG : ∀ t x, (G t x).IsSymm) (hd : (G t x).det ≠ 0) (A u : PairPath)
    (μ ν : Fin 4) : gradient G A u μ ν t x - gradient G A u ν μ t x =
      alongFrame μ (formComponent u ν) t x - alongFrame ν (formComponent u μ) t x +
        ⁅formComponent A μ t x, formComponent u ν t x⁆ -
          ⁅formComponent A ν t x, formComponent u μ t x⁆ -
            ∑ ρ, frameBracket μ ν ρ • formComponent u ρ t x := by
  have h1 : ∀ ρ, ∑ σ, (koszul G μ ν σ t x * (G t x)⁻¹ σ ρ) • formComponent u ρ t x -
      ∑ σ, (koszul G ν μ σ t x * (G t x)⁻¹ σ ρ) • formComponent u ρ t x =
        frameBracket μ ν ρ • formComponent u ρ t x := fun ρ => by
    rw [← Finset.sum_smul, ← Finset.sum_smul, ← sub_smul, ← Finset.sum_sub_distrib]
    congr 1
    calc ∑ σ, (koszul G μ ν σ t x * (G t x)⁻¹ σ ρ - koszul G ν μ σ t x * (G t x)⁻¹ σ ρ)
        = ∑ σ, (∑ τ, frameBracket μ ν τ * G t x τ σ) * (G t x)⁻¹ σ ρ :=
          Finset.sum_congr rfl fun σ _ => by rw [← sub_mul, koszul_sub_koszul hG]
      _ = ∑ τ, frameBracket μ ν τ * (G t x * (G t x)⁻¹) τ ρ := by
          simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
      _ = frameBracket μ ν ρ := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd)]
          simp [Matrix.one_apply]
  simp only [gradient, ← h1, Finset.sum_sub_distrib]
  abel

/-- The inner product of two quaternions is invariant under the commutator with a third one. -/
theorem inner_lie_add_inner_lie (a u v : ℍ[ℝ]) : ⟪⁅a, u⁆, v⟫ + ⟪u, ⁅a, v⁆⟫ = 0 := by
  simp only [Ring.lie_def, inner_eq_components, Quaternion.re_sub, Quaternion.imI_sub,
    Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

/-- The terms of the connection in an inner product. -/
theorem sum_mul_inner_sum {H K : Matrix (Fin 4) (Fin 4) ℝ} (hH : H.IsSymm) (u v : Fin 4 → ℍ[ℝ]) :
    ∑ ν, ∑ ν', H ν ν' * ⟪∑ ρ, ∑ σ, (K ν σ * H σ ρ) • u ρ, v ν'⟫ =
      ∑ ν, ∑ ν', ⟪u ν, v ν'⟫ * ∑ k, ∑ l, H ν k * K l k * H l ν' := by
  simp only [sum_inner, real_inner_smul_left, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => by
    rw [hH.apply σ ρ]
    ring

/-- The covariant derivative is compatible with the metric: the product rule for the inner product
of two 1-forms. -/
theorem alongFrame_inner (hG : ∀ t x, (G t x).IsSymm) (h0 : (G t x).det ≠ 0)
    (hGd : ∀ a b, DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => G p.1 p.2 a b) (t, x)) {u v : PairPath}
    (hu : ∀ ν, DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => formComponent u ν p.1 p.2) (t, x))
    (hv : ∀ ν, DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => formComponent v ν p.1 p.2) (t, x))
    (A : PairPath) (μ : Fin 4) :
    alongFrame μ (fun s y => ∑ ν, ∑ ν', (G s y)⁻¹ ν ν' *
        ⟪formComponent u ν s y, formComponent v ν' s y⟫) t x =
      ∑ ν, ∑ ν', (G t x)⁻¹ ν ν' * (⟪gradient G A u μ ν t x, formComponent v ν' t x⟫ +
        ⟪formComponent u ν t x, gradient G A v μ ν' t x⟫) := by
  have hi := differentiableAt_inv hGd h0
  have h1 : HasFDerivAt (fun p : ℝ × ℍ[ℝ] => ∑ ν, ∑ ν', (G p.1 p.2)⁻¹ ν ν' *
      ⟪formComponent u ν p.1 p.2, formComponent v ν' p.1 p.2⟫) _ (t, x) :=
    HasFDerivAt.fun_sum (u := .univ) fun ν _ => HasFDerivAt.fun_sum (u := .univ) fun ν' _ =>
      (hi ν ν').hasFDerivAt.mul ((hu ν).hasFDerivAt.inner ℝ (hv ν').hasFDerivAt)
  have hH : (G t x)⁻¹.IsSymm := (hG t x).inv
  set K : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun k l => koszul G μ k l t x with hK
  have h2 (ν ν' : Fin 4) : ∑ k, ∑ l, (G t x)⁻¹ ν k * K l k * (G t x)⁻¹ l ν' +
      ∑ k, ∑ l, (G t x)⁻¹ ν' k * K l k * (G t x)⁻¹ l ν =
        -fderiv ℝ (fun p : ℝ × ℍ[ℝ] => (G p.1 p.2)⁻¹ ν ν') (t, x) (frameVector μ x) := by
    rw [fderiv_inv hGd h0, neg_neg, Finset.sum_comm (f := fun k l => (G t x)⁻¹ ν' k * _ * _)]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [← alongFrame_eq_fderiv_frameVector (f := fun s y => G s y k l) (hGd k l),
      ← koszul_add_koszul hG, hH.apply ν k, hH.apply l ν']
    simp only [hK, Matrix.of_apply]
    ring
  have h3 := sum_mul_inner_sum hH (K := K) (fun ρ => formComponent u ρ t x)
    fun ρ => formComponent v ρ t x
  have h4 := sum_mul_inner_sum hH (K := K) (fun ρ => formComponent v ρ t x)
    fun ρ => formComponent u ρ t x
  have h5 (ν ν' : Fin 4) : (G t x)⁻¹ ν ν' * (⟪gradient G A u μ ν t x, formComponent v ν' t x⟫ +
      ⟪formComponent u ν t x, gradient G A v μ ν' t x⟫) =
        (G t x)⁻¹ ν ν' * (⟪alongFrame μ (formComponent u ν) t x, formComponent v ν' t x⟫ +
          ⟪formComponent u ν t x, alongFrame μ (formComponent v ν') t x⟫) -
        ((G t x)⁻¹ ν ν' * ⟪∑ ρ, ∑ σ, (K ν σ * (G t x)⁻¹ σ ρ) • formComponent u ρ t x,
          formComponent v ν' t x⟫ + (G t x)⁻¹ ν' ν * ⟪∑ ρ, ∑ σ, (K ν' σ * (G t x)⁻¹ σ ρ) •
            formComponent v ρ t x, formComponent u ν t x⟫) := by
    have h6 := inner_lie_add_inner_lie (formComponent A μ t x) (formComponent u ν t x)
      (formComponent v ν' t x)
    rw [hH.apply ν ν', gradient, gradient, inner_sub_left, inner_sub_right, inner_add_left,
      inner_add_right, real_inner_comm (∑ ρ, ∑ σ, _) (formComponent u ν t x)]
    simp only [hK, Matrix.of_apply]
    linear_combination (G t x)⁻¹ ν ν' * h6
  have h6 : ∑ ν, ∑ ν', ((G t x)⁻¹ ν ν' * ⟪∑ ρ, ∑ σ, (K ν σ * (G t x)⁻¹ σ ρ) •
      formComponent u ρ t x, formComponent v ν' t x⟫ + (G t x)⁻¹ ν' ν *
        ⟪∑ ρ, ∑ σ, (K ν' σ * (G t x)⁻¹ σ ρ) • formComponent v ρ t x, formComponent u ν t x⟫) =
      -∑ ν, ∑ ν', ⟪formComponent u ν t x, formComponent v ν' t x⟫ *
        fderiv ℝ (fun p : ℝ × ℍ[ℝ] => (G p.1 p.2)⁻¹ ν ν') (t, x) (frameVector μ x) := by
    simp only [Finset.sum_add_distrib]
    rw [h3, Finset.sum_comm (f := fun ν ν' => (G t x)⁻¹ ν' ν * _), h4,
      Finset.sum_comm (f := fun ν ν' => ⟪formComponent v ν t x, _⟫ * _)]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ν' _ => ?_
    rw [real_inner_comm (formComponent u ν t x) (formComponent v ν' t x), ← mul_add, h2, mul_neg]
  rw [alongFrame_eq_fderiv_frameVector h1.differentiableAt, h1.fderiv]
  simp only [h5, Finset.sum_sub_distrib, h6, sub_neg_eq_add, ← Finset.sum_add_distrib,
    alongFrame_eq_fderiv_frameVector (hu _), alongFrame_eq_fderiv_frameVector (hv _)]
  simp [add_comm]

/-- The commutator of two imaginary units is twice the third one. -/
theorem frameBracket_succ (a c : Fin 3) :
    frameBracket (a + 1).succ (a + 2).succ c.succ = if c = a then 2 else 0 := by
  have h : frameBracket (a + 1).succ (a + 2).succ c.succ =
      ⟪⁅imUnit (a + 1), imUnit (a + 2)⁆, imUnit c⟫ := rfl
  rw [h, lie_imUnit, real_inner_smul_left, inner_eq_components]
  fin_cases a <;> fin_cases c <;> simp [imUnit]

/-- The antisymmetric part of the covariant derivative is the covariant exterior derivative: its
electric part and its magnetic part. -/
theorem gradient_sub_gradient_eq (hG : ∀ t x, (G t x).IsSymm) (hd : (G t x).det ≠ 0)
    (A u : PairPath) (k : Fin 3) :
    gradient G A u 0 k.succ t x - gradient G A u k.succ 0 t x = electric A u t k x ∧
      gradient G A u (k + 1).succ (k + 2).succ t x - gradient G A u (k + 2).succ (k + 1).succ t x =
        covCurl (A t).2 (u t).2 k x := by
  rw [gradient_sub_gradient hG hd, gradient_sub_gradient hG hd]
  constructor
  · have h (ρ : Fin 4) : frameBracket 0 k.succ ρ = 0 := rfl
    simp only [h, zero_smul, Finset.sum_const_zero, sub_zero]
    have h1 (p q r s : ℍ[ℝ]) : p - q + r - s = p + r - (q + s) := by abel
    exact h1 _ _ _ _
  · have h : frameBracket (k + 1).succ (k + 2).succ 0 = 0 := rfl
    have h1 (p q r s v : ℍ[ℝ]) : p - q + r - s - v = p - q - v + r - s := by abel
    simp only [Fin.sum_univ_succ (n := 3), h, frameBracket_succ, zero_smul, zero_add, ite_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact h1 _ _ _ _ _

/-- The trace of the Christoffel symbols. -/
theorem sum_mul_koszul (hG : ∀ t x, (G t x).IsSymm) (hd : (G t x).det ≠ 0) (σ : Fin 4) :
    ∑ μ, ∑ ν, (G t x)⁻¹ μ ν * koszul G μ ν σ t x =
      ∑ μ, ∑ ν, (G t x)⁻¹ μ ν * alongFrame μ (fun s y => G s y ν σ) t x -
        (∑ μ, ∑ ν, (G t x)⁻¹ μ ν * alongFrame σ (fun s y => G s y ν μ) t x) / 2 := by
  have hH : (G t x)⁻¹.IsSymm := (hG t x).inv
  have h1 : ∑ μ, ∑ ν, (G t x)⁻¹ μ ν * koszul G σ μ ν t x =
      (∑ μ, ∑ ν, (G t x)⁻¹ μ ν * alongFrame σ (fun s y => G s y ν μ) t x) / 2 := by
    have h2 : ∑ μ, ∑ ν, (G t x)⁻¹ μ ν * koszul G σ ν μ t x =
        ∑ μ, ∑ ν, (G t x)⁻¹ μ ν * koszul G σ μ ν t x := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [hH.apply]
    rw [eq_div_iff two_ne_zero, mul_two]
    nth_rewrite 1 [← h2]
    simp only [← Finset.sum_add_distrib, ← mul_add, koszul_add_koszul hG]
  have h2 : ∑ μ, ∑ ν, (G t x)⁻¹ μ ν * ∑ τ, frameBracket μ σ τ * G t x τ ν = 0 := by
    refine Finset.sum_eq_zero fun μ _ => ?_
    have h3 : ∑ ν, (G t x)⁻¹ μ ν * ∑ τ, frameBracket μ σ τ * G t x τ ν =
        ∑ τ, frameBracket μ σ τ * (G t x * (G t x)⁻¹) τ μ := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun ν _ => by
        rw [hH.apply μ ν]
        ring
    rw [h3, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd)]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    refine Fin.cases rfl (fun a => Fin.cases rfl (fun b => ?_) σ) μ
    have h4 := inner_lie_add_inner_lie (imUnit b) (imUnit a) (imUnit a)
    have h5 : frameBracket a.succ b.succ a.succ = ⟪⁅imUnit a, imUnit b⁆, imUnit a⟫ := rfl
    have h6 : ⁅imUnit a, imUnit b⁆ = -⁅imUnit b, imUnit a⁆ := by
      rw [Ring.lie_def, Ring.lie_def, neg_sub]
    rw [real_inner_comm (⁅imUnit b, imUnit a⁆) (imUnit a)] at h4
    rw [h5, h6, inner_neg_left]
    linarith
  have h3 (μ ν : Fin 4) : koszul G μ ν σ t x = alongFrame μ (fun s y => G s y ν σ) t x -
      koszul G σ μ ν t x - ∑ τ, frameBracket μ σ τ * G t x τ ν := by
    rw [← koszul_add_koszul hG, ← koszul_sub_koszul hG]
    ring
  simp only [h3, mul_sub, Finset.sum_sub_distrib, h1, h2, sub_zero]

/-- The trace of the derivative of the metric along `E_μ`. -/
def traceDeriv (G : Gram4) (t : ℝ) (x : ℍ[ℝ]) (μ : Fin 4) : ℝ :=
  ∑ k, ∑ l, (G t x)⁻¹ k l * alongFrame μ (fun s y => G s y l k) t x

theorem sum_fderiv_inv_add (hG : ∀ t x, (G t x).IsSymm) (h0 : (G t x).det ≠ 0)
    (hGd : ∀ a b, DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => G p.1 p.2 a b) (t, x)) (ρ : Fin 4) :
    ∑ μ, (fderiv ℝ (fun p : ℝ × ℍ[ℝ] => (G p.1 p.2)⁻¹ μ ρ) (t, x) (frameVector μ x) +
        traceDeriv G t x μ / 2 * (G t x)⁻¹ μ ρ) =
      -∑ μ, ∑ ν, (G t x)⁻¹ μ ν * ∑ σ, koszul G μ ν σ t x * (G t x)⁻¹ σ ρ := by
  have h6 : ∑ μ, ∑ ν, (G t x)⁻¹ μ ν * ∑ σ, koszul G μ ν σ t x * (G t x)⁻¹ σ ρ =
      ∑ σ, (∑ μ, ∑ ν, (G t x)⁻¹ μ ν * koszul G μ ν σ t x) * (G t x)⁻¹ σ ρ := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun σ _ => (mul_assoc _ _ _).symm
  have h7 : ∑ μ, fderiv ℝ (fun p : ℝ × ℍ[ℝ] => (G p.1 p.2)⁻¹ μ ρ) (t, x) (frameVector μ x) =
      -∑ σ, (∑ μ, ∑ ν, (G t x)⁻¹ μ ν * alongFrame μ (fun s y => G s y ν σ) t x) *
        (G t x)⁻¹ σ ρ := by
    have h8 (μ : Fin 4) : fderiv ℝ (fun p : ℝ × ℍ[ℝ] => (G p.1 p.2)⁻¹ μ ρ) (t, x)
        (frameVector μ x) = -∑ σ, ∑ ν, (G t x)⁻¹ μ ν * alongFrame μ (fun s y => G s y ν σ) t x *
          (G t x)⁻¹ σ ρ := by
      rw [fderiv_inv hGd h0, Finset.sum_comm]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => by
        rw [alongFrame_eq_fderiv_frameVector (f := fun s y => G s y ν σ) (hGd ν σ)])
    simp only [h8, Finset.sum_neg_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
  simp only [h6, sum_mul_koszul hG h0, Finset.sum_add_distrib, h7, sub_mul,
    Finset.sum_sub_distrib]
  simp only [traceDeriv]
  ring

theorem inv_sqrt_smul_alongFrame_raise (h0 : 0 < (G t x).det)
    (hGd : ∀ a b, DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => G p.1 p.2 a b) (t, x)) {u : PairPath}
    (hu : ∀ ν, DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => formComponent u ν p.1 p.2) (t, x))
    (a : ℍ[ℝ]) (μ : Fin 4) :
    (Real.sqrt (G t x).det)⁻¹ • (alongFrame μ (raise G u μ) t x + ⁅a, raise G u μ t x⁆) =
      ∑ ν, (G t x)⁻¹ μ ν • (alongFrame μ (formComponent u ν) t x + ⁅a, formComponent u ν t x⁆) +
        ∑ ν, (fderiv ℝ (fun p : ℝ × ℍ[ℝ] => (G p.1 p.2)⁻¹ μ ν) (t, x) (frameVector μ x) +
          traceDeriv G t x μ / 2 * (G t x)⁻¹ μ ν) • formComponent u ν t x := by
  have hi := differentiableAt_inv hGd h0.ne'
  set r := Real.sqrt (G t x).det with hr
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  have h1 (μ : Fin 4) : raise G u μ = fun s y => Real.sqrt (G s y).det •
      ∑ ν, (G s y)⁻¹ μ ν • formComponent u ν s y := funext fun s => funext fun y => by
    rw [Fin.sum_univ_succ (n := 3)]
    rfl
  have h2 : HasFDerivAt (fun p : ℝ × ℍ[ℝ] => Real.sqrt (G p.1 p.2).det •
      ∑ ν, (G p.1 p.2)⁻¹ μ ν • formComponent u ν p.1 p.2) _ (t, x) :=
    ((differentiableAt_det hGd).hasFDerivAt.sqrt h0.ne').smul
      (HasFDerivAt.fun_sum (u := .univ) fun ν _ => (hi μ ν).hasFDerivAt.smul (hu ν).hasFDerivAt)
  have h3 : fderiv ℝ (fun p : ℝ × ℍ[ℝ] => (G p.1 p.2).det) (t, x) (frameVector μ x) =
      (G t x).det * traceDeriv G t x μ := by
    rw [fderiv_det hGd h0.ne', traceDeriv]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      rw [alongFrame_eq_fderiv_frameVector (f := fun s y => G s y l k) (hGd l k)])
  have h5 : (1 / (2 * r)) * ((G t x).det * traceDeriv G t x μ) = r * (traceDeriv G t x μ / 2) := by
    have h6 : (G t x).det = r * r := (Real.mul_self_sqrt h0.le).symm
    rw [h6]
    field_simp
  have h6 {c : ℝ} (hc : c = r * (traceDeriv G t x μ / 2)) (X Y : ℍ[ℝ]) :
      r⁻¹ • (r • X + c • Y + ⁅a, r • Y⁆) = X + (traceDeriv G t x μ / 2) • Y + ⁅a, Y⁆ := by
    have h7 : ⁅a, r • Y⁆ = r • ⁅a, Y⁆ := by
      rw [Ring.lie_def, Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [h7, hc, mul_smul, ← smul_add, ← smul_add, smul_smul, inv_mul_cancel₀ hr0, one_smul]
  have h8 (c : Fin 4 → ℝ) (w : Fin 4 → ℍ[ℝ]) : ⁅a, ∑ ν, c ν • w ν⁆ = ∑ ν, c ν • ⁅a, w ν⁆ := by
    simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, smul_sub, Finset.sum_sub_distrib,
      mul_smul_comm, smul_mul_assoc]
  rw [h1, alongFrame_eq_fderiv_frameVector h2.differentiableAt, h2.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, h3, sum_apply,
    ← alongFrame_eq_fderiv_frameVector (hu _)]
  refine (h6 h5 _ _).trans ?_
  rw [h8]
  simp only [smul_add, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  abel

/-- The trace of the covariant derivative is the covariant divergence. -/
theorem sum_smul_gradient (hG : ∀ t x, (G t x).IsSymm) (h0 : 0 < (G t x).det)
    (hGd : ∀ a b, DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => G p.1 p.2 a b) (t, x)) {u : PairPath}
    (hu : ∀ ν, DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => formComponent u ν p.1 p.2) (t, x))
    (A : PairPath) : ∑ μ, ∑ ν, (G t x)⁻¹ μ ν • gradient G A u μ ν t x = divergence G A u t x := by
  have h3 : divergence G A u t x = (Real.sqrt (G t x).det)⁻¹ •
      ∑ μ, (alongFrame μ (raise G u μ) t x + ⁅formComponent A μ t x, raise G u μ t x⁆) := by
    rw [Fin.sum_univ_succ (n := 3)]
    rfl
  have h6 (μ ν : Fin 4) : (G t x)⁻¹ μ ν • gradient G A u μ ν t x = (G t x)⁻¹ μ ν •
      (alongFrame μ (formComponent u ν) t x + ⁅formComponent A μ t x, formComponent u ν t x⁆) -
        ∑ ρ, ((G t x)⁻¹ μ ν * ∑ σ, koszul G μ ν σ t x * (G t x)⁻¹ σ ρ) •
          formComponent u ρ t x := by
    simp only [gradient, smul_sub, Finset.smul_sum, Finset.mul_sum, Finset.sum_smul, smul_smul]
  have h7 : ∑ μ, ∑ ν, ∑ ρ, ((G t x)⁻¹ μ ν * ∑ σ, koszul G μ ν σ t x * (G t x)⁻¹ σ ρ) •
      formComponent u ρ t x = ∑ ρ, (∑ μ, ∑ ν, (G t x)⁻¹ μ ν * ∑ σ, koszul G μ ν σ t x *
        (G t x)⁻¹ σ ρ) • formComponent u ρ t x := by
    simp only [Finset.sum_smul]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_comm
  rw [h3, Finset.smul_sum]
  simp only [inv_sqrt_smul_alongFrame_raise h0 hGd hu, h6, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [h7, sub_eq_add_neg]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← Finset.sum_smul, sum_fderiv_inv_add hG h0.ne' hGd, neg_smul]

/-- The path `u` of pairs, extended from the sphere along rays. -/
def ray (u : PairPath) : PairPath := fun t =>
  (fun x => (u t).1 (‖x‖⁻¹ • x), fun a x => (u t).2 a (‖x‖⁻¹ • x))

theorem formComponent_ray (u : PairPath) (ν : Fin 4) :
    formComponent (ray u) ν = fun t x => formComponent u ν t (‖x‖⁻¹ • x) :=
  Fin.cases rfl (fun _ => rfl) ν

theorem alongFrame_ray {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Fin 4)
    (f : ℝ → ℍ[ℝ] → F) (hx : ‖x‖ = 1) :
    alongFrame μ (fun s y => f s (‖y‖⁻¹ • y)) t x = alongFrame μ f t x := by
  refine Fin.cases ?_ (fun a => frameDeriv_radial a (f t) hx) μ
  simp only [alongFrame, Fin.cases_zero, hx, inv_one, one_smul]

theorem gradient_ray (A u : PairPath) (μ ν : Fin 4) (hx : ‖x‖ = 1) :
    gradient (fun s y => G s (‖y‖⁻¹ • y)) (ray A) (ray u) μ ν t x = gradient G A u μ ν t x := by
  have h (a b c : Fin 4) : koszul (fun s y => G s (‖y‖⁻¹ • y)) a b c t x = koszul G a b c t x := by
    have e (a b c : Fin 4) : alongFrame a (fun s y => G s (‖y‖⁻¹ • y) b c) t x =
        alongFrame a (fun s y => G s y b c) t x := alongFrame_ray a (fun s y => G s y b c) hx
    simp only [koszul, e, hx, inv_one, one_smul]
  simp only [gradient, h, formComponent_ray, alongFrame_ray _ _ hx, hx, inv_one, one_smul]

/-- The covariant derivative is compatible with the metric, for smooth forms over the sphere. -/
theorem alongFrame_inner_of_sphere (hx : ‖x‖ = 1) (hG : ∀ t x, (G t x).IsSymm)
    (h0 : (G t x).det ≠ 0)
    (hGd : ∀ a b, DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => G p.1 (‖p.2‖⁻¹ • p.2) a b) (t, x))
    {u v : PairPath} (hu : ∀ ν, DifferentiableAt ℝ
      (fun p : ℝ × ℍ[ℝ] => formComponent u ν p.1 (‖p.2‖⁻¹ • p.2)) (t, x))
    (hv : ∀ ν, DifferentiableAt ℝ
      (fun p : ℝ × ℍ[ℝ] => formComponent v ν p.1 (‖p.2‖⁻¹ • p.2)) (t, x))
    (A : PairPath) (μ : Fin 4) :
    alongFrame μ (fun s y => ∑ ν, ∑ ν', (G s y)⁻¹ ν ν' *
        ⟪formComponent u ν s y, formComponent v ν' s y⟫) t x =
      ∑ ν, ∑ ν', (G t x)⁻¹ ν ν' * (⟪gradient G A u μ ν t x, formComponent v ν' t x⟫ +
        ⟪formComponent u ν t x, gradient G A v μ ν' t x⟫) := by
  have h := alongFrame_inner (G := fun s y => G s (‖y‖⁻¹ • y)) (t := t) (x := x) (u := ray u)
    (v := ray v) (fun _ _ => hG _ _) (by simpa [hx] using h0) hGd
    (fun ν => by simpa only [formComponent_ray] using hu ν)
    (fun ν => by simpa only [formComponent_ray] using hv ν) (ray A) μ
  simp only [gradient_ray _ _ _ _ hx, formComponent_ray, hx, inv_one, one_smul] at h
  exact (alongFrame_ray μ (fun s y => ∑ ν, ∑ ν', (G s y)⁻¹ ν ν' *
    ⟪formComponent u ν s y, formComponent v ν' s y⟫) hx).symm.trans h

/-- The trace of the covariant derivative is the covariant divergence, for smooth forms over the
sphere. -/
theorem sum_smul_gradient_of_sphere (hx : ‖x‖ = 1) (hG : ∀ t x, (G t x).IsSymm)
    (h0 : 0 < (G t x).det)
    (hGd : ∀ a b, DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => G p.1 (‖p.2‖⁻¹ • p.2) a b) (t, x))
    {u : PairPath} (hu : ∀ ν, DifferentiableAt ℝ
      (fun p : ℝ × ℍ[ℝ] => formComponent u ν p.1 (‖p.2‖⁻¹ • p.2)) (t, x)) (A : PairPath) :
    ∑ μ, ∑ ν, (G t x)⁻¹ μ ν • gradient G A u μ ν t x = divergence G A u t x := by
  have h := sum_smul_gradient (G := fun s y => G s (‖y‖⁻¹ • y)) (t := t) (x := x) (u := ray u)
    (fun _ _ => hG _ _) (by simpa [hx] using h0) hGd
    (fun ν => by simpa only [formComponent_ray] using hu ν) (ray A)
  simp only [gradient_ray _ _ _ _ hx, hx, inv_one, one_smul] at h
  have h1 (μ : Fin 4) : raise (fun s y => G s (‖y‖⁻¹ • y)) (ray u) μ =
      fun s y => raise G u μ s (‖y‖⁻¹ • y) := rfl
  have h2 (k : Fin 3) : frameDeriv k (fun y => raise G u k.succ t (‖y‖⁻¹ • y)) x =
      frameDeriv k (raise G u k.succ t) x := frameDeriv_radial k _ hx
  rw [h]
  simp only [divergence, h1, h2, ray, hx, inv_one, one_smul]

/-- The coefficients of the brackets are those of the commutators of derivatives along the frame. -/
theorem frameDeriv_frameDeriv_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℍ[ℝ] → F} {x : ℍ[ℝ]} (hf : ContDiffAt ℝ 2 f x) (a b : Fin 3) :
    frameDeriv a (frameDeriv b f) x - frameDeriv b (frameDeriv a f) x =
      ∑ c : Fin 3, frameBracket a.succ b.succ c.succ • frameDeriv c f x := by
  have h (a : Fin 3) : frameDeriv (a + 1) (frameDeriv (a + 2) f) x -
      frameDeriv (a + 2) (frameDeriv (a + 1) f) x =
        ∑ c : Fin 3, frameBracket (a + 1).succ (a + 2).succ c.succ • frameDeriv c f x := by
    simp [frameBracket_succ, frameDeriv_comm hf]
  rcases (by decide +revert : b = a ∨ b = a + 1 ∨ b = a + 2) with rfl | rfl | rfl
  · have h0 (c : Fin 4) : frameBracket b.succ b.succ c = 0 := by
      have := frameBracket_comm b.succ b.succ c
      linarith
    simp [h0]
  · have h1 := h (a + 2)
    rw [show a + 2 + 1 = a by omega, show a + 2 + 2 = a + 1 by omega] at h1
    exact h1
  · have h1 := h (a + 1)
    rw [show a + 1 + 1 = a + 2 by omega, show a + 1 + 2 = a by omega] at h1
    rw [← neg_sub, h1, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => by rw [← neg_smul, ← frameBracket_comm]

/-- The derivatives along `∂/∂t` and along a left-invariant field commute. -/
theorem deriv_frameDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → ℍ[ℝ] → F}
    {t : ℝ} {x : ℍ[ℝ]} (hf : ContDiffAt ℝ 2 (fun p : ℝ × ℍ[ℝ] => f p.1 p.2) (t, x)) (a : Fin 3) :
    deriv (fun s => frameDeriv a (f s) x) t =
      frameDeriv a (fun y => deriv (fun s => f s y) t) x := by
  obtain ⟨H, hH⟩ : ∃ H : ℝ × ℍ[ℝ] → F, H = fun p => f p.1 p.2 := ⟨_, rfl⟩
  rw [← hH] at hf
  have h0 : ∀ᶠ p in 𝓝 (t, x), DifferentiableAt ℝ H p := by
    filter_upwards [hf.eventually (by simp)] with p hp using hp.differentiableAt (by norm_num)
  have h1 (v : ℝ × ℍ[ℝ]) :
      HasFDerivAt (fun p => fderiv ℝ H p v) ((fderiv ℝ (fderiv ℝ H) (t, x)).flip v) (t, x) := by
    simpa using ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const v (t, x))
  have h2 : (fun s => frameDeriv a (f s) x) =ᶠ[𝓝 t]
      fun s => fderiv ℝ H (s, x) (0, x * imUnit a) := by
    filter_upwards [(Continuous.prodMk_left x).continuousAt.eventually h0] with s hs
    rw [hH] at hs ⊢
    exact alongFrame_eq_fderiv_frameVector hs a.succ
  have h3 : (fun y => deriv (fun s => f s y) t) =ᶠ[𝓝 x] fun y => fderiv ℝ H (t, y) (1, 0) := by
    filter_upwards [(Continuous.prodMk_right t).continuousAt.eventually h0] with y hy
    rw [hH] at hy ⊢
    exact alongFrame_eq_fderiv_frameVector hy 0
  have h4 : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have h5 : HasFDerivAt (fun y : ℍ[ℝ] => (t, y)) (ContinuousLinearMap.inr ℝ ℝ ℍ[ℝ]) x :=
    hasFDerivAt_prodMk_right t x
  have h6 : IsSymmSndFDerivAt ℝ H (t, x) := hf.isSymmSndFDerivAt (by simp)
  rw [h2.deriv_eq, frameDeriv_congr_of_eventuallyEq a h3]
  exact ((h1 (0, x * imUnit a)).comp_hasDerivAt t h4).deriv.trans
    ((h6 (1, 0) (0, x * imUnit a)).trans
      (frameDeriv_eq_of_hasFDerivAt a ((h1 (1, 0)).comp x h5)).symm)

/-- The derivatives of a constant along the frame are zero. -/
theorem alongFrame_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Fin 4) (c : F)
    (t : ℝ) (x : ℍ[ℝ]) : alongFrame μ (fun _ _ => c) t x = 0 :=
  Fin.cases (deriv_const t c) (fun a => frameDeriv_const a c x) μ

/-- The field `∂/∂t` commutes with the left-invariant fields. -/
theorem frameBracket_zero (μ ν : Fin 4) :
    frameBracket 0 μ ν = 0 ∧ frameBracket μ 0 ν = 0 ∧ frameBracket μ ν 0 = 0 :=
  ⟨rfl, Fin.cases rfl (fun _ => rfl) μ,
    Fin.cases rfl (fun _ => Fin.cases rfl (fun _ => rfl) ν) μ⟩

/-- The Levi-Civita connection of the round metric. -/
theorem koszul_one (μ ν ρ : Fin 4) (t : ℝ) (x : ℍ[ℝ]) :
    koszul (fun _ _ => 1) μ ν ρ t x =
      (frameBracket μ ν ρ - frameBracket ν ρ μ + frameBracket ρ μ ν) / 2 := by
  simp [koszul, alongFrame_const, Matrix.one_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

/-- The covariant derivative for the round metric. -/
theorem gradient_one (A u : PairPath) (μ ν : Fin 4) (t : ℝ) (x : ℍ[ℝ]) :
    gradient (fun _ _ => 1) A u μ ν t x = alongFrame μ (formComponent u ν) t x +
      ⁅formComponent A μ t x, formComponent u ν t x⁆ -
        ∑ ρ, ((frameBracket μ ν ρ - frameBracket ν ρ μ + frameBracket ρ μ ν) / 2) •
          formComponent u ρ t x := by
  simp [gradient, koszul_one, Matrix.one_apply]

end SingularInstanton.CovariantDerivativeTests
