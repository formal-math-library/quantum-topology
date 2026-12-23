/-
Perturbation fields as gradients of periodised functions.
-/
import Canon.Lemmas.Analysis.SymmetricFamilyCount.LatticeAction
import Canon.Lemmas.Analysis.SymmetricFamilyCount.Perturbation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Invariant gradient fields

The gradient of an invariant smooth function on `H`, read on the domain through the compact
inclusion, is an admissible field of perturbation.  Quadratic functions invariant under the
phases, cut off in the translated coordinates and summed over the lattice, detect every vector
orthogonal to the phases.

## Main definitions and results

* `SymmetricFamilyCount.periodise`: the sum of the translates of a function.
* `SymmetricFamilyCount.IsLatticeAction.isPerturbationField_gradient`: gradients of invariant
  functions are admissible.
* `SymmetricFamilyCount.IsLatticeAction.exists_isPerturbationField_inner_ne_zero`: detection.
-/

open Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace SymmetricFamilyCount

variable {D H E G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G] [MulAction G D]
  [MulAction G H]

/-- The sum of the translates of `f`, one for each value of `τ`. -/
noncomputable def periodise (τ : G → E) (f : H → ℝ) (y : H) : ℝ :=
  ∑ᶠ t : range τ, f (t.2.choose • y)

namespace IsLatticeAction

variable {j : D →L[ℝ] H} {J : H →L[ℝ] H} {U : G → H ≃ₗᵢ[ℝ] H} {π : H →L[ℝ] E} {τ : G → E}
  (h : IsLatticeAction j J U π τ)

include h

theorem contDiff_smul (g : G) : ContDiff ℝ ∞ fun y : H => g • y := by
  have e : (fun y : H => g • y) = fun y => U g y + g • (0 : H) := funext (h.smul_eq g)
  rw [e]
  exact (U g).toContinuousLinearEquiv.contDiff.add contDiff_const

theorem proj_phaseRot (θ : ℝ) (y : H) : π (phaseRot J θ y) = π y := by
  obtain ⟨g, hg⟩ := h.phase θ
  have e0 := h.proj_smul g 0
  rw [hg, map_zero, map_zero, zero_add] at e0
  rw [← hg, h.proj_smul, ← e0, add_zero]

variable {f : H → ℝ} (hf : ∀ θ y, f (phaseRot J θ y) = f y)

include hf in
/-- The summand at the translation of `g` is the translate by `g`. -/
theorem apply_choose_smul (g : G) (t : range τ) (ht : (t : E) = τ g) (y : H) :
    f (t.2.choose • y) = f (g • y) := by
  obtain ⟨θ, hθ⟩ := h.exists_smul_eq_phaseRot (t.2.choose_spec.trans ht)
  rw [hθ, hf]

include hf in
theorem periodise_smul (g : G) (y : H) : periodise τ f (g • y) = periodise τ f y := by
  let e : range τ ≃ range τ :=
    { toFun := fun t => ⟨τ (t.2.choose * g), mem_range_self _⟩
      invFun := fun t => ⟨τ (t.2.choose * g⁻¹), mem_range_self _⟩
      left_inv := fun t => by
        apply Subtype.ext
        simp only
        have e1 := h.tau_mul g g⁻¹
        rw [mul_inv_cancel, h.tau_one] at e1
        rw [h.tau_mul, Exists.choose_spec (mem_range_self (f := τ) (t.2.choose * g)), h.tau_mul,
          t.2.choose_spec, ← add_assoc, ← e1, zero_add]
      right_inv := fun t => by
        apply Subtype.ext
        simp only
        have e1 := h.tau_mul g⁻¹ g
        rw [inv_mul_cancel, h.tau_one] at e1
        rw [h.tau_mul, Exists.choose_spec (mem_range_self (f := τ) (t.2.choose * g⁻¹)), h.tau_mul,
          t.2.choose_spec, ← add_assoc, ← e1, zero_add] }
  unfold periodise
  rw [← finsum_comp_equiv e (f := fun t : range τ => f (t.2.choose • y))]
  exact finsum_congr fun t => by
    rw [← mul_smul]
    exact (h.apply_choose_smul hf _ (e t) rfl y).symm

/-- A cut-off function has near each point a finite periodisation. -/
theorem exists_eventually_periodise_eq_sum {C : ℝ} (hC : ∀ y, C < ‖π y‖ → f y = 0) (y₀ : H) :
    ∃ S : Finset (range τ), ∀ᶠ y in 𝓝 y₀, periodise τ f y = ∑ t ∈ S, f (t.2.choose • y) := by
  have hfin : {t : range τ | ‖(t : E)‖ ≤ C + ‖π y₀‖ + 1}.Finite := by
    refine ((h.finite (C + ‖π y₀‖ + 1)).preimage Subtype.val_injective.injOn).subset fun t ht => ?_
    exact ⟨t.2, mem_closedBall_zero_iff.2 ht⟩
  refine ⟨hfin.toFinset, ?_⟩
  filter_upwards [(π.continuous.norm.tendsto y₀).eventually
    (Iio_mem_nhds (lt_add_one ‖π y₀‖))] with y hy
  refine finsum_eq_sum_of_support_subset _ fun t ht => ?_
  rw [Finite.coe_toFinset]
  show ‖(t : E)‖ ≤ C + ‖π y₀‖ + 1
  by_contra hlt
  refine ht (hC _ ?_)
  rw [h.proj_smul, t.2.choose_spec]
  have := norm_sub_le (π y + (t : E)) (π y)
  rw [add_sub_cancel_left] at this
  linarith [not_le.1 hlt]

/-- The periodisation of a cut-off smooth function is smooth. -/
theorem contDiff_periodise (hfd : ContDiff ℝ ∞ f) {C : ℝ} (hC : ∀ y, C < ‖π y‖ → f y = 0) :
    ContDiff ℝ ∞ (periodise τ f) := by
  refine contDiff_iff_contDiffAt.2 fun y₀ => ?_
  obtain ⟨S, hS⟩ := h.exists_eventually_periodise_eq_sum hC y₀
  exact (ContDiff.sum fun t _ => hfd.comp (h.contDiff_smul _)).contDiffAt.congr_of_eventuallyEq hS

include hf in
/-- Near `y₀` a function cut off in a small ball is its own periodisation. -/
theorem periodise_eventuallyEq {y₀ : H} {δ : ℝ} (hgap : ∀ g, τ g ≠ 0 → δ ≤ ‖τ g‖)
    (hC : ∀ y, δ / 2 ≤ ‖π y - π y₀‖ → f y = 0) (hδ : 0 < δ) :
    periodise τ f =ᶠ[𝓝 y₀] f := by
  filter_upwards [(π.continuous.tendsto y₀).eventually (ball_mem_nhds _ (half_pos hδ))]
    with y hy
  have h0 : (0 : E) ∈ range τ := ⟨1, h.tau_one⟩
  rw [periodise, finsum_eq_single _ (⟨0, h0⟩ : range τ) fun t ht => hC _ ?_,
    h.apply_choose_smul hf 1 ⟨0, h0⟩ h.tau_one.symm, one_smul]
  rw [h.proj_smul, t.2.choose_spec]
  have ht' : (t : E) ≠ 0 := fun e => ht (Subtype.ext e)
  have hgap' := hgap t.2.choose (by rwa [t.2.choose_spec])
  rw [t.2.choose_spec] at hgap'
  rw [dist_eq_norm] at hy
  have h1 := norm_sub_le (π y + (t : E) - π y₀) (π y - π y₀)
  rw [show π y + (t : E) - π y₀ - (π y - π y₀) = t by abel] at h1
  linarith

variable [CompleteSpace H]

/-- **The gradient of an invariant function is an admissible field.** -/
theorem isPerturbationField_gradient (hj : IsCompactOperator j) {F : H → ℝ}
    (hF : ContDiff ℝ ∞ F) (hinv : ∀ (g : G) y, F (g • y) = F y) :
    IsPerturbationField j J U fun x => gradient F (j x) := by
  let R : StrongDual ℝ H ≃L[ℝ] H := (toDual ℝ H).symm.toContinuousLinearEquiv
  have hdd : ∀ y, DifferentiableAt ℝ F y := fun y => (hF.differentiable (by simp)) y
  have hd2 : ∀ y, DifferentiableAt ℝ (fderiv ℝ F) y := fun y =>
    ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) y
  have hder : ∀ x, fderiv ℝ (fun x => gradient F (j x)) x =
      (R : StrongDual ℝ H →L[ℝ] H) ∘L fderiv ℝ (fderiv ℝ F) (j x) ∘L j :=
    fun x => (R.hasFDerivAt.comp x ((hd2 (j x)).hasFDerivAt.comp x j.hasFDerivAt)).fderiv
  refine ⟨R.contDiff.comp ((hF.fderiv_right (by simp)).comp j.contDiff), fun g x => ?_,
    fun x => ?_, fun x a a' => ?_, fun x => ?_⟩
  · rw [h.incl_smul]
    refine ext_inner_right ℝ fun w => ?_
    obtain ⟨w, rfl⟩ := (U g).surjective w
    rw [LinearIsometryEquiv.inner_map_map, inner_gradient_left, inner_gradient_left]
    have e := ((hdd (g • j x)).hasFDerivAt.comp (j x) (h.hasFDerivAt_smul g (j x))).unique
      ((hdd (j x)).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun y => hinv g y))
    exact congrArg (fun L : H →L[ℝ] ℝ => L w) e
  · rw [inner_gradient_left]
    have hrot : HasDerivAt (fun θ => phaseRot J θ (j x)) (J (j x)) 0 := by
      have hd := ((hasDerivAt_const (0 : ℝ) (j x)).add
        ((Real.hasDerivAt_sin 0).smul_const (J (j x)))).add
        (((Real.hasDerivAt_cos 0).const_sub (1 : ℝ)).smul_const (J (J (j x))))
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_)).congr_deriv (by simp)
      simp [phaseRot_apply]
    have h0 : HasDerivAt (fun θ => F (phaseRot J θ (j x))) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (F (j x))).congr_of_eventuallyEq (Eventually.of_forall fun θ => by
        obtain ⟨g, hg⟩ := h.phase θ
        simp [← hg, hinv])
    exact ((hdd (j x)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hrot
      (by simp [phaseRot_apply])).unique h0
  · rw [hder]
    simp only [ContinuousLinearMap.comp_apply]
    rw [real_inner_comm _ (j a)]
    show ⟪(toDual ℝ H).symm _, j a'⟫ = ⟪(toDual ℝ H).symm _, j a⟫
    rw [toDual_symm_apply, toDual_symm_apply]
    exact (hF.contDiffAt.isSymmSndFDerivAt 
      (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) (j a) (j a')
  · rw [hder]
    exact hj.clm_comp ((R : StrongDual ℝ H →L[ℝ] H) ∘L fderiv ℝ (fderiv ℝ F) (j x))

variable [FiniteDimensional ℝ E]

/-- **Detection.**  Every vector orthogonal to the phases at a point moved by them is seen by
some admissible field. -/
theorem exists_isPerturbationField_inner_ne_zero (hj : IsCompactOperator j)
    (hinj : Function.Injective j) {x w : D} (hx : J (j x) ≠ 0) (hxw : ⟪J (j x), j w⟫ = 0)
    (hw : w ≠ 0) : ∃ V : D → H, IsPerturbationField j J U V ∧ ⟪V x, j w⟫ ≠ 0 := by
  -- a quadratic function invariant under the phases with derivative non-zero along `j w`
  obtain ⟨q, hqd, hq, hqw⟩ : ∃ q : H → ℝ, ContDiff ℝ ∞ q ∧
      (∀ θ y, q (phaseRot J θ y) = q y) ∧ fderiv ℝ q (j x) (j w) ≠ 0 := by
    have hJJ : ∀ y y', ⟪J (J y), y'⟫ = ⟪y, J (J y')⟫ := fun y y' => by
      rw [h.skew, h.skew, neg_neg]
    set w' := j w
    set y₀ := j x
    by_cases hc : w' + J (J w') = 0
    · set a := -J (J y₀)
      have hw' : J (J w') = -w' := eq_neg_of_add_eq_zero_right hc
      have ha : J (J a) = -a := by simp [a, h.cube]
      have hJa : J a = J y₀ := by simp [a, h.cube]
      have hrot : ∀ b : H, J (J b) = -b → ∀ θ y,
          ⟪b, phaseRot J θ y⟫ = Real.cos θ * ⟪b, y⟫ - Real.sin θ * ⟪J b, y⟫ ∧
          ⟪J b, phaseRot J θ y⟫ = Real.cos θ * ⟪J b, y⟫ + Real.sin θ * ⟪b, y⟫ := by
        intro b hb θ y
        have e1 : ⟪b, J y⟫ = -⟪J b, y⟫ := by rw [h.skew, neg_neg]
        have e2 : ⟪b, J (J y)⟫ = -⟪b, y⟫ := by rw [← hJJ, hb, inner_neg_left]
        have e3 : ⟪J b, J y⟫ = ⟪b, y⟫ := by rw [h.skew, e2, neg_neg]
        have e4 : ⟪J b, J (J y)⟫ = -⟪J b, y⟫ := by rw [← hJJ, h.cube, inner_neg_left]
        simp only [phaseRot_apply, inner_add_right, real_inner_smul_right, e1, e2, e3, e4]
        constructor <;> ring
      refine ⟨fun y => ⟪a, y⟫ * ⟪w', y⟫ + ⟪J a, y⟫ * ⟪J w', y⟫,
        ((innerSL ℝ a).contDiff.mul (innerSL ℝ w').contDiff).add
        ((innerSL ℝ (J a)).contDiff.mul (innerSL ℝ (J w')).contDiff), fun θ y => ?_, ?_⟩
      · simp only [(hrot a ha θ y).1, (hrot a ha θ y).2, (hrot w' hw' θ y).1, (hrot w' hw' θ y).2]
        linear_combination (⟪a, y⟫ * ⟪w', y⟫ + ⟪J a, y⟫ * ⟪J w', y⟫) * Real.sin_sq_add_cos_sq θ
      · have hd : HasFDerivAt (fun y => ⟪a, y⟫ * ⟪w', y⟫ + ⟪J a, y⟫ * ⟪J w', y⟫) _ y₀ :=
          ((innerSL ℝ a).hasFDerivAt.mul (innerSL ℝ w').hasFDerivAt).add
            ((innerSL ℝ (J a)).hasFDerivAt.mul (innerSL ℝ (J w')).hasFDerivAt)
        rw [hd.fderiv]
        have e1 : ⟪J w', w'⟫ = 0 := by
          have := h.skew w' w'
          rw [real_inner_comm (J w') w'] at this
          linarith
        have e2 : ⟪a, w'⟫ = ⟪w', y₀⟫ := by
          simp [a, hJJ, hw', real_inner_comm y₀ w']
        have e3 : ⟪a, y₀⟫ = ⟪J y₀, J y₀⟫ := by
          simp [a, h.skew (J y₀) y₀]
        simp only [_root_.add_apply, _root_.smul_apply, innerSL_apply_apply, smul_eq_mul, hJa,
          hxw, e1, e2, e3, mul_zero, add_zero]
        have hpos : 0 < ⟪J y₀, J y₀⟫ * ⟪w', w'⟫ := mul_pos (real_inner_self_pos.2 hx)
          (real_inner_self_pos.2 fun e => hw (hinj (e.trans (map_zero j).symm)))
        nlinarith [mul_self_nonneg ⟪w', y₀⟫]
    · set c := w' + J (J w')
      have hJc : J c = 0 := by simp [c, h.cube]
      refine ⟨fun y => ⟪c, y⟫, (innerSL ℝ c).contDiff, fun θ y => ?_, ?_⟩
      · have e : ⟪c, J y⟫ = 0 := by rw [← neg_eq_zero, ← h.skew, hJc, inner_zero_left]
        have e' : ⟪c, J (J y)⟫ = 0 := by rw [← neg_eq_zero, ← h.skew, hJc, inner_zero_left]
        simp [phaseRot_apply, inner_add_right, real_inner_smul_right, e, e']
      · show fderiv ℝ (innerSL ℝ c) y₀ w' ≠ 0
        rw [(innerSL ℝ c).hasFDerivAt.fderiv]
        show ⟪c, w'⟫ ≠ 0
        have e : ⟪c, J (J w')⟫ = 0 := by rw [← neg_eq_zero, ← h.skew, hJc, inner_zero_left]
        have hcc : ⟪c, c⟫ = ⟪c, w'⟫ := by
          rw [show ⟪c, c⟫ = ⟪c, w'⟫ + ⟪c, J (J w')⟫ from inner_add_right _ _ _, e, add_zero]
        exact hcc ▸ (real_inner_self_pos.2 hc).ne'
  obtain ⟨δ, hδ, hgap⟩ := h.exists_pos_le_norm
  let χ : ContDiffBump (π (j x)) := ⟨δ / 4, δ / 2, by linarith, by linarith⟩
  set f : H → ℝ := fun y => χ (π y) * q y
  have hfd : ContDiff ℝ ∞ f := (χ.contDiff.comp π.contDiff).mul hqd
  have hf : ∀ θ y, f (phaseRot J θ y) = f y := fun θ y => by simp only [f, h.proj_phaseRot, hq]
  have hC : ∀ y, δ / 2 ≤ ‖π y - π (j x)‖ → f y = 0 := fun y hy => by
    simp [f, χ.zero_of_le_dist (x := π y) (by rwa [dist_eq_norm])]
  have hC' : ∀ y, δ / 2 + ‖π (j x)‖ < ‖π y‖ → f y = 0 := fun y hy => hC y (by
    linarith [norm_sub_norm_le (π y) (π (j x))])
  refine ⟨_, h.isPerturbationField_gradient hj (h.contDiff_periodise hfd hC')
    (h.periodise_smul hf), ?_⟩
  have heq : periodise τ f =ᶠ[𝓝 (j x)] q := (h.periodise_eventuallyEq hf hgap hC hδ).trans (by
    filter_upwards [(π.continuous.tendsto (j x)).eventually χ.eventuallyEq_one] with y hy
    simp [f, hy])
  rwa [inner_gradient_left, heq.fderiv_eq]

end IsLatticeAction

end SymmetricFamilyCount
