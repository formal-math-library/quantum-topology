/-
Cauchy-Riemann operators as operators of Banach spaces.
-/
import Canon.Lemmas.BareCurves.Linear.Spaces

/-!
# Cauchy-Riemann operators on Banach spaces

The operator `w ↦ dw + i dw ∘ i + A w` extends to an operator of the Banach spaces of functions with
derivative in `L⁴` and of forms in `L⁴`, which depends continuously on the term `A` of order zero.

## Main definitions

* `BareCurves.operator`: this operator.

## Main results

* `BareCurves.operator_ofMap`: its values on smooth functions.
* `BareCurves.continuous_operator`: it depends continuously on the term of order zero.
-/

open Filter Set SkeinCount Topology
open scoped Manifold

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {F G : Type} [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace ℝ F] [NormedSpace ℝ G] {n : ℕ}

/-- The value `a + i b` of the linear map with the values `a` and `b` on the coordinate vectors. -/
def conjPart (n : ℕ) : (ℝ × ℝ →L[ℝ] Fin n → ℂ) →L[ℝ] Fin n → ℂ :=
  ContinuousLinearMap.apply ℝ _ (1, 0) + Complex.I • ContinuousLinearMap.apply ℝ _ (0, 1)

/-- The values of a field of linear maps on a function. -/
def evalMap (a : C(S, G →L[ℝ] F)) : C(S, G) →L[ℝ] C(S, F) :=
  LinearMap.mkContinuous
    { toFun := fun w => ⟨fun p => a p (w p), a.continuous.clm_apply w.continuous⟩
      map_add' := fun w u => ContinuousMap.ext fun p => map_add (a p) (w p) (u p)
      map_smul' := fun c w => ContinuousMap.ext fun p => map_smul (a p) c (w p) } ‖a‖ fun w =>
    (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg a) (norm_nonneg w))).2 fun p =>
      ((a p).le_opNorm (w p)).trans (mul_le_mul (a.norm_coe_le_norm p) (w.norm_coe_le_norm p)
        (norm_nonneg (w p)) (norm_nonneg a))

/-- The values of a term of order zero on the coordinate field `∂ₛ`, cut off. -/
def symbol (x : S) : potentials S n →ₗ[ℝ] C(S, (Fin n → ℂ) →L[ℝ] Fin n → ℂ) where
  toFun A := ⟨fun p => bump x p • (A.1 p).flip (inward x p),
    continuous_clm_apply.2 fun z => (component x ⟨_, A.2 z⟩).continuous⟩
  map_add' A B := by
    ext1 p
    refine ContinuousLinearMap.ext fun z => ?_
    exact smul_add (bump x p) (A.1 p z (inward x p)) (B.1 p z (inward x p))
  map_smul' c A := by
    ext1 p
    refine ContinuousLinearMap.ext fun z => ?_
    exact smul_comm (bump x p) c (A.1 p z (inward x p))

omit [CompactSpace S] in
theorem conjPart_gradient (x : S) (w : realFunctions S n) :
    (conjPart n).compLeftContinuous ℝ S (gradient x w) = component x (dbarForm w) := by
  ext1 p
  refine (map_smul (conjPart n) (bump x p)
    (fderivWithin ℝ (w.1 ∘ param x) halfPlane (coord x p))).trans ?_
  by_cases hp : p ∈ (extChartAt (𝓡∂ 2) x).source
  · have h := dbar_inward (w := w.1) (coord_mem hp) (w.2.1.mdifferentiable (by simp) _)
    rw [param_coord hp] at h
    exact congrArg (bump x p • ·) h.symm
  · have h0 : ∀ z : Fin n → ℂ, bump x p • z = 0 := fun z => by rw [bump_eq_zero hp, zero_smul]
    exact (h0 _).trans (h0 _).symm

/-- The operator `w ↦ dw + i dw ∘ i + A w` in the charts. -/
def operatorData (A : potentials S n) : MapSpace S n →L[ℝ] FormData S n :=
  ContinuousLinearMap.pi fun x => (postcomp (conjPart n) x.1).comp (chartGradient x) +
    ((pull x.1).comp (evalMap (symbol x.1 A))).comp (inclusion S n)

theorem operatorData_ofMap (A : potentials S n) (w : realFunctions S n) :
    operatorData A (ofMap S n w) = formData S n (dbarForm w + termForm A w) := by
  funext x
  have h1 : postcomp (conjPart n) x.1 (chartGradient x (ofMap S n w)) =
      formData S n (dbarForm w) x :=
    (postcomp_pull (conjPart n) x.1 (gradient x.1 w)).trans
      (congrArg (pull x.1) (conjPart_gradient x.1 w))
  rw [map_add]
  exact congrArg₂ (fun a b : ChartSpace (Fin n → ℂ) x.1 => a + b) h1 rfl

/-- The operator `w ↦ dw + i dw ∘ i + A w` of Banach spaces. -/
def operator (A : potentials S n) : MapSpace S n →L[ℝ] FormSpace S n :=
  (operatorData A).codRestrict _ fun u => (denseRange_ofMap S n).induction_on u
    ((Submodule.isClosed_topologicalClosure _).preimage (operatorData A).continuous) fun w => by
      rw [operatorData_ofMap]
      exact subset_closure (mem_range_self _)

/-- The operator on smooth functions. -/
theorem operator_ofMap (A : potentials S n) (w : realFunctions S n) :
    operator A (ofMap S n w) = ofForm S n (dbarForm w + termForm A w) :=
  Subtype.ext (operatorData_ofMap A w)

theorem operator_zero_ofMap (w : realFunctions S n) :
    operator 0 (ofMap S n w) = ofForm S n (dbarForm w) :=
  (operator_ofMap 0 w).trans (congrArg (ofForm S n) (add_zero _))

/-- The values of the operator in a chart. -/
theorem chartForm_operator (A : potentials S n) (u : MapSpace S n) (x : Centre S) :
    chartForm x (operator A u) = postcomp (conjPart n) x.1 (chartGradient x u) +
      pull x.1 (evalMap (symbol x.1 A) (inclusion S n u)) := rfl

/-- On functions without values all operators agree. -/
theorem operator_eq_of_inclusion_eq_zero {v : MapSpace S n} (hv : inclusion S n v = 0)
    (A B : potentials S n) : operator A v = operator B v := by
  refine Subtype.ext (funext fun x => ?_)
  have h : ∀ A, chartForm x (operator A v) = postcomp (conjPart n) x.1 (chartGradient x v) := by
    intro A
    rw [chartForm_operator, hv, map_zero, map_zero, add_zero]
  exact (h A).trans (h B).symm

/-- The operators depend continuously on the values of the terms of order zero. -/
theorem norm_operator_sub_le (A B : potentials S n) : ‖operator A - operator B‖ ≤
    ∑ x : Centre S, ‖pull (F := Fin n → ℂ) x.1‖ * ‖symbol x.1 A - symbol x.1 B‖ := by
  have hs : ∀ x : S, 0 ≤ ‖symbol x A - symbol x B‖ := fun x => norm_nonneg (symbol x A - symbol x B)
  have h0 : 0 ≤ ∑ x : Centre S, ‖pull (F := Fin n → ℂ) x.1‖ * ‖symbol x.1 A - symbol x.1 B‖ :=
    Finset.sum_nonneg fun x _ => mul_nonneg (norm_nonneg _) (hs x.1)
  refine ContinuousLinearMap.opNorm_le_bound _ h0 fun u =>
    norm_form_le (mul_nonneg h0 (norm_nonneg _)) fun x => ?_
  set θ := evalMap (symbol x.1 A) (inclusion S n u) - evalMap (symbol x.1 B) (inclusion S n u)
  have h1 : chartForm x ((operator A - operator B) u) = pull x.1 θ := by
    rw [sub_apply, map_sub, chartForm_operator, chartForm_operator, add_sub_add_left_eq_sub,
      ← map_sub]
  have h2 : ‖θ‖ ≤ ‖symbol x.1 A - symbol x.1 B‖ * ‖u‖ := by
    refine (ContinuousMap.norm_le _ (mul_nonneg (hs x.1) (norm_nonneg _))).2 fun p => ?_
    have h3 : θ p = (symbol x.1 A - symbol x.1 B) p (inclusion S n u p) := rfl
    rw [h3]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      ((symbol x.1 A - symbol x.1 B).norm_coe_le_norm p) (((inclusion S n u).norm_coe_le_norm
        p).trans (norm_inclusion_le u)) (norm_nonneg _) (hs x.1))
  rw [h1]
  refine ((pull x.1).le_opNorm θ).trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun x : Centre S =>
    ‖pull (F := Fin n → ℂ) x.1‖ * ‖symbol x.1 A - symbol x.1 B‖)
      (fun x _ => mul_nonneg (norm_nonneg _) (hs x.1)) (Finset.mem_univ x)) (norm_nonneg _)

/-- **The operators depend continuously on the term of order zero.** -/
theorem continuous_operator {Θ : Type} [TopologicalSpace Θ] {A : Θ → potentials S n}
    (hA : ∀ z, Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S => (A q.1).1 q.2.1 z q.2.2) :
    Continuous fun τ => operator (A τ) := by
  have h1 : ∀ x : S, Continuous fun τ => symbol x (A τ) := fun x => by
    refine ContinuousMap.continuous_of_continuous_uncurry _ (continuous_clm_apply.2 fun z =>
      continuous_iff_continuousAt.2 fun q => ?_)
    by_cases hq : q.2 ∈ (extChartAt (𝓡∂ 2) x).source
    · have h2 : ContinuousAt (fun r : Θ × S =>
          (r.1, (⟨r.2, inward x r.2⟩ : TangentBundle (𝓡∂ 2) S))) q :=
        continuousAt_fst.prodMk ((contMDiffAt_inward hq).continuousAt.comp continuousAt_snd)
      exact ((bump x).continuous.continuousAt.comp continuousAt_snd).smul
        ((hA z).continuousAt.comp h2)
    · have h2 : q.2 ∉ tsupport (bump x) := fun h =>
        hq ((bump x).tsupport_subset_extChartAt_source h)
      refine (continuousAt_const (y := 0)).congr ?_
      filter_upwards [continuousAt_snd.eventually (notMem_tsupport_iff_eventuallyEq.1 h2)] with r hr
      have h3 : symbol x (A r.1) r.2 z = bump x r.2 • (A r.1).1 r.2 z (inward x r.2) := rfl
      refine Eq.symm (h3.trans ?_)
      rw [hr]
      exact zero_smul ℝ _
  refine continuous_iff_continuousAt.2 fun τ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => norm_nonneg _) (fun σ => norm_operator_sub_le (A σ) (A τ)) ?_
  have h2 : ∀ x : S, Tendsto (fun σ => ‖symbol x (A σ) - symbol x (A τ)‖) (𝓝 τ) (𝓝 0) := fun x =>
    (tendsto_iff_norm_sub_tendsto_zero (E := C(S, (Fin n → ℂ) →L[ℝ] Fin n → ℂ))).1
      ((h1 x).tendsto τ)
  simpa only [mul_zero, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
    fun (x : Centre S) _ => (h2 x.1).const_mul ‖pull (F := Fin n → ℂ) x.1‖

end BareCurves

end
