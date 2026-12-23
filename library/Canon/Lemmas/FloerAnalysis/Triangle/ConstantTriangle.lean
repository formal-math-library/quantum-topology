/-
The constant triangle at the common point of three lines of the plane.
-/
import Canon.Lemmas.FloerAnalysis.Triangle.QuarterTriangle

/-!
# The constant triangle at a triple point

The horizontal, the vertical and the diagonal line of the plane meet at the origin.  The constant
triangle there is holomorphic, has multiplicity zero off the origin and is not of index zero.

## Main results

* `FloerAnalysis.ConstantTriangle.constantTriangle_mem`,
  `FloerAnalysis.ConstantTriangle.not_isTriangleIndex_zero`.
-/

noncomputable section

namespace FloerAnalysis

namespace ConstantTriangle

open Complex Metric Set HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel
open QuarterDisc TriangleModel
open scoped Manifold ContDiff Real

/-- The line through `0` of slope one. -/
def diagonal : Set ℂ := {u | u.re = u.im}

/-- The constant triangle at the origin for the horizontal, the vertical and the diagonal line. -/
def constantTriangle : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 1) :=
  symDisk (ContinuousMap.const _ 0)

/-- It is a holomorphic Whitney triangle. -/
theorem constantTriangle_mem :
    ∃ h : IsWhitneyTriangle (torus (single PlaneTriangle.horizontal))
        (torus (single PlaneTriangle.vertical)) (torus (single diagonal)) (pt 0) (pt 0) (pt 0)
        constantTriangle,
      constantTriangle ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ) complexFamily
        (Quot.mk _ ⟨constantTriangle, h⟩ : TriangleClass (torus (single PlaneTriangle.horizontal))
          (torus (single PlaneTriangle.vertical)) (torus (single diagonal)) (pt 0) (pt 0) (pt 0)) ∧
      IsTriangleMultiplicity (1 + 2 * I : ℂ) (Quot.mk _ ⟨constantTriangle, h⟩ :
        TriangleClass (torus (single PlaneTriangle.horizontal))
          (torus (single PlaneTriangle.vertical)) (torus (single diagonal)) (pt 0) (pt 0) (pt 0))
        0 := by
  have e : ∀ z, constantTriangle z = pt 0 := fun z => symDisk_apply _ z
  have hm : ∀ A : Set ℂ, (0 : ℂ) ∈ A → ∀ z, constantTriangle z ∈ torus (single A) :=
    fun A hA z => by rw [e]; exact (mk_mem_torus_single_iff _).2 hA
  have h : IsWhitneyTriangle (torus (single PlaneTriangle.horizontal))
      (torus (single PlaneTriangle.vertical)) (torus (single diagonal)) (pt 0) (pt 0) (pt 0)
      constantTriangle :=
    ⟨fun z _ => e z, fun z _ => e z, fun z _ => e z,
      fun z _ _ => hm _ (by simp [PlaneTriangle.horizontal]) z,
      fun z _ _ _ => hm _ (by simp [PlaneTriangle.vertical]) z,
      fun z _ _ _ => hm _ (by simp [diagonal]) z⟩
  have hext : ∀ z ∈ ball (0 : ℂ) 1, diskExtension constantTriangle z = pt 0 := fun z hz => by
    rw [diskExtension, dif_pos (ball_subset_closedBall hz), e]
  have hd : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI constantTriangle := by
    refine StandardDisk.isHolomorphicDisk_of_differentiableAt fun z hz => ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    refine (differentiableAt_const
      (chartAt (Fin 1 → ℂ) (diskExtension constantTriangle z) (pt 0))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hy] with t ht
    rw [hext t ht]
  refine ⟨h, ⟨h, rfl, hd.1, fun z hz => hd.2 z hz⟩, _, h, rfl,
    ⟨∅, fun _ => 0, fun z hz => iff_of_false ?_ (Finset.notMem_empty z), by simp, by simp⟩⟩
  rintro ⟨q, hq, j, hj⟩
  rw [diskExtension, dif_pos hz, e, pt] at hq
  rw [congrFun (TorusModel.mk_injective hq) j] at hj
  simpa using congrArg Complex.re hj

/-- No class of triangles on these lines at the origin has index zero. -/
theorem not_isTriangleIndex_zero
    (ψ : TriangleClass (torus (single PlaneTriangle.horizontal))
      (torus (single PlaneTriangle.vertical)) (torus (single diagonal)) (pt 0) (pt 0) (pt 0)) :
    ¬ IsTriangleIndex (single PlaneTriangle.horizontal) (single PlaneTriangle.vertical)
      (single diagonal) ψ 0 := by
  rintro ⟨u', hu', -, hμ⟩
  obtain ⟨g, rfl⟩ := exists_eq_symDisk u'
  have h' := hasTriangleIndex_comp planeSym.symm hμ
  have e1 : (planeSym.symm : _ → Fin 1 → ℂ) ∘ SymmetricProductSpace.mk =
      fun p : Fin 1 → ℂ => p := by
    rw [← planeSym_comp]
    funext p
    exact planeSym.symm_apply_apply p
  have e3 : (planeSym.symm.toHomeomorph : C(SymmetricProductSpace ℂ 1, Fin 1 → ℂ)).comp
      (symDisk g) = planeDisk g :=
    ContinuousMap.ext fun z => planeSym.symm_apply_apply (planeDisk g z)
  rw [e1, show planeSym.symm (pt 0) = fun _ => (0 : ℂ) from congrFun e1 _, e3] at h'
  obtain ⟨Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΨ, hϑa, hϑc, hϑb, hx, hy, hv, he⟩ := h'
  have hdiag : ∀ {p τ : ℂ}, p ∈ diagonal → IsTangentVector diagonal p τ →
      ∃ r : ℝ, τ = r * (1 + I) := by
    intro p τ _ hτ
    obtain ⟨γ, -, hγ, -, hd⟩ := isTangentVector_plane_iff.1 hτ
    have h1 := reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    have h2 := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    rw [show (imCLM ∘ γ) = reCLM ∘ γ from funext fun t => (hγ t).symm] at h2
    exact ⟨τ.re, Complex.ext (by simp) (by simpa using h2.unique h1)⟩
  have hdiag' : ∀ r : ℝ, IsTangentVector diagonal 0 (r * (1 + I)) := fun r => by
    refine isTangentVector_plane_iff.2 ⟨fun t => (t : ℂ) * (r * (1 + I)), by simp,
      fun t => by simp [diagonal], by fun_prop, ?_⟩
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const ((r : ℂ) * (1 + I))
  have hz : (0 : ℂ) ∈ PlaneTriangle.horizontal ∧ (0 : ℂ) ∈ PlaneTriangle.vertical ∧
      (0 : ℂ) ∈ diagonal := by
    simp [PlaneTriangle.horizontal, PlaneTriangle.vertical, diagonal]
  have hmem : ∀ {A : Set ℂ} {z}, symDisk g z ∈ torus (single A) → g z ∈ A := fun {A z} hA =>
    (mk_mem_torus_single_iff _).1 (symDisk_apply g z ▸ hA)
  have hsum := TriangleTurning.increase_eq_of_isBoundaryAngle hΨ hϑa hϑc hϑb
    (va := fun _ => 1) (vc := fun _ => ((Real.sqrt 2)⁻¹ : ℝ) * (1 + I)) (vb := fun _ => I)
    (ga := fun _ => 0) (gc := fun _ => π / 2) (gb := fun _ => π)
    continuousOn_const continuousOn_const continuousOn_const
    (fun t ht => ⟨fun τ hτ => (PlaneTriangle.isTangentVector_horizontal_iff
      (hmem (hu'.2.2.2.1 _ (norm_circlePt t) (by
        rw [re_circlePt]; exact Real.cos_nonneg_of_mem_Icc ht)))).1 hτ, by simp⟩)
    (fun t ht => ⟨fun τ hτ => by
      have hp : g (circlePt t) ∈ diagonal := hmem (hu'.2.2.2.2.2 _ (norm_circlePt t)
        (by rw [re_circlePt]; exact cos_nonpos_of_mem ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩)
        (by
          rw [im_circlePt]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, Real.pi_pos]) ht.2))
      obtain ⟨r, rfl⟩ := hdiag hp hτ
      refine ⟨r * Real.sqrt 2, ?_⟩
      have hs : Real.sqrt 2 ≠ 0 := by positivity
      rw [← mul_assoc, ← ofReal_mul, mul_assoc, mul_inv_cancel₀ hs, mul_one], by
        rw [mul_pow, ← ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num), Complex.exp_mul_I]
        push_cast
        rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
        linear_combination (1 / 2 : ℂ) * Complex.I_sq⟩)
    (fun t ht => ⟨fun τ hτ => by
      refine (PlaneTriangle.isTangentVector_vertical_iff
        (hmem (hu'.2.2.2.2.1 _ (norm_circlePt t) ?_ ?_))).1 hτ
      · rw [re_circlePt]; exact cos_nonpos_of_mem ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
      · rw [im_circlePt]
        have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := t - π) (by linarith [ht.1])
          (by linarith [ht.2, Real.pi_pos])
        rw [Real.sin_sub_pi] at h
        linarith, by simp⟩)
  have hq : (((1 + I : ℂ)) / 1).im ≠ 0 ∧ ((1 + I : ℂ) / I).im ≠ 0 := by simp
  have cx : Θx = π / 2 := by
    unfold single at hx
    rw [isCornerAngle_iff_of hz.1
      (fun τ => PlaneTriangle.isTangentVector_horizontal_iff hz.1)
      (fun τ => PlaneTriangle.isTangentVector_vertical_iff hz.2.1) (by simp),
      lineAngle_one_I] at hx
    exact hx
  have cy : Θy = 3 * π / 4 := by
    unfold single at hy
    rw [isCornerAngle_iff_of hz.2.1
      (fun τ => PlaneTriangle.isTangentVector_vertical_iff hz.2.1)
      (fun τ => ⟨hdiag hz.2.2, fun ⟨r, h⟩ => h ▸ hdiag' r⟩) hq.2] at hy
    rw [hy, lineAngle]
    rw [if_neg (by simp), show -((1 + I) / I) = -1 + I by
      rw [← neg_div, div_eq_iff I_ne_zero]; linear_combination -Complex.I_sq]
    rw [show (-1 + I : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) *
      (Complex.cos (3 * π / 4 : ℝ) + Complex.sin (3 * π / 4 : ℝ) * I) by
        rw [← ofReal_cos, ← ofReal_sin, show (3 * π / 4 : ℝ) = π - π / 4 by ring,
          Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
        apply Complex.ext <;> simp <;>
          nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]]
    exact Complex.arg_mul_cos_add_sin_mul_I (by positivity)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have cv : Θv = π / 4 := by
    unfold single at hv
    rw [isCornerAngle_iff_of hz.1
      (fun τ => PlaneTriangle.isTangentVector_horizontal_iff hz.1)
      (fun τ => ⟨hdiag hz.2.2, fun ⟨r, h⟩ => h ▸ hdiag' r⟩) hq.1] at hv
    rw [hv, lineAngle, if_pos (by simp), div_one]
    rw [show (1 + I : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) *
      (Complex.cos (π / 4 : ℝ) + Complex.sin (π / 4 : ℝ) * I) by
        rw [← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
        apply Complex.ext <;> simp <;>
          nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]]
    exact Complex.arg_mul_cos_add_sin_mul_I (by positivity)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [hsum, cx, cy, cv] at he
  push_cast at he
  nlinarith [Real.pi_pos]

end ConstantTriangle

end FloerAnalysis
