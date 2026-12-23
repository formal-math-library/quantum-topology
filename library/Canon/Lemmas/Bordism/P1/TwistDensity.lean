/-
The Pontryagin form of the complex connection of a changed trivialisation along the collar.
-/
import Canon.Lemmas.Bordism.P1.CubeForm
import Canon.Lemmas.Bordism.P1.TwistGauge
import Canon.Lemmas.Bordism.P1.TwoFrameForm

/-!
# The Pontryagin form of the changed connection

Let the outward normal and the frame `τ` be parallel near the boundary for a connection `∇`.  Along
the collar the complex connection which is adapted to the trivialisation `g τ` has the Pontryagin
form `(k² - k) dk ∧ Re tr (a ∧ a ∧ a) / 4π²` for the step `k` and `a = g⁻¹ dg`, and off the collar
it has the form of `∇`.

## Main results

* `BordismB.complexPontryaginForm_twist_collar`
* `BordismB.complexPontryaginForm_twist_eq`
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

open Manifold3.KKT

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {W : BordismB.Bounding (𝓡 3) M o}
  {τ : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
  {g : M → ComplexEnd 3}
  {cov : CovariantDerivative boundingCorners BoundingModel
    (fun x : W.carrier => TangentSpace boundingCorners x)}

/-- The value of `g⁻¹ dg` on the collar. -/
theorem twistForm_collar (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ComplexEnd 3) ∞ g) (hgu : ∀ x, IsUnit (g x))
    (p : EuclideanHalfSpace 1 × M) (u : TangentSpace boundingCorners p) :
    twistForm W g (W.collar p) (mfderiv boundingCorners boundingCorners W.collar p u) =
      blockEnd (leftForm g p.2 (show BoundingModel from u).2) := by
  have hf : ContMDiffAt boundingCorners 𝓘(ℝ, ComplexEnd 4) ∞
      (fun a : EuclideanHalfSpace 1 × M => extendEnd (g a.2)) p :=
    (contDiff_extendEnd.comp_contMDiff (hg.comp contMDiff_snd)) p
  have hd : mvfderiv boundingCorners (twistLift W g) (W.collar p)
      (mfderiv boundingCorners boundingCorners W.collar p u) =
      blockEnd (mvfderiv (𝓡 3) g p.2 (show BoundingModel from u).2) := by
    rw [twistLift, mvfderiv_collarLift W hf]
    exact DFunLike.congr_fun ((hasFDerivAt_extendEnd (g p.2)).hasMFDerivAt.comp p
      (((hg p.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡 3) p))).mfderiv u
  have hT : twistLift W g (W.collar p) = extendEnd (g p.2) := collarLift_collar W _ p
  refine (congrArg (Ring.inverse (twistLift W g (W.collar p)) * ·) hd).trans ?_
  have h1 : blockEnd (mvfderiv (𝓡 3) g p.2 (show BoundingModel from u).2) =
      extendEnd (g p.2) * blockEnd (leftForm g p.2 (show BoundingModel from u).2) := by
    rw [extendEnd_mul_blockEnd]
    exact congrArg blockEnd (Ring.mul_inverse_cancel_left _
      (show ComplexEnd 3 from mvfderiv (𝓡 3) g p.2 (show BoundingModel from u).2) (hgu p.2)).symm
  rw [h1, hT, Ring.inverse_mul_cancel_left _ _ (isUnit_extendEnd (hgu p.2))]

variable (W) in
/-- The map `g` in coordinates is smooth. -/
theorem contDiffWithinAt_twistLift (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ComplexEnd 3) ∞ g)
    (p : EuclideanHalfSpace 1 × M) :
    ContDiffWithinAt ℝ ∞ (twistLift W g ∘ (extChartAt boundingCorners (W.collar p)).symm)
      (range boundingCorners) (extChartAt boundingCorners (W.collar p) (W.collar p)) :=
  contDiffWithinAt_comp_symm W (mem_extChartAt_source (W.collar p)) (contMDiffAt_twistLift W hg p)

variable (W) in
/-- The form `g⁻¹ dg` in coordinates is differentiable. -/
theorem differentiableWithinAt_chartTwist (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ComplexEnd 3) ∞ g)
    (hgu : ∀ x, IsUnit (g x)) (p : EuclideanHalfSpace 1 × M) :
    DifferentiableWithinAt ℝ (chartTwist W g (W.collar p)) (range boundingCorners)
      (extChartAt boundingCorners (W.collar p) (W.collar p)) := by
  set q := W.collar p
  have hq : q ∈ (extChartAt boundingCorners q).source := mem_extChartAt_source q
  have hG := contDiffWithinAt_twistLift W hg p
  have hGu : IsUnit ((twistLift W g ∘ (extChartAt boundingCorners q).symm)
      (extChartAt boundingCorners q q)) := by
    rw [Function.comp_apply, (extChartAt boundingCorners q).left_inv hq]
    exact isUnit_twistLift W hgu p
  obtain ⟨w, hw⟩ := hGu
  have h1 : DifferentiableWithinAt ℝ
      (fun y => Ring.inverse ((twistLift W g ∘ (extChartAt boundingCorners q).symm) y))
      (range boundingCorners) (extChartAt boundingCorners q q) :=
    (hw ▸ differentiableAt_inverse w.isUnit :
      DifferentiableAt ℝ Ring.inverse ((twistLift W g ∘ (extChartAt boundingCorners q).symm)
        (extChartAt boundingCorners q q))).comp_differentiableWithinAt
      _ (hG.differentiableWithinAt (by simp))
  exact ((ContinuousLinearMap.compL ℝ (Fin 4 → ℂ) (Fin 4 → ℂ)
    (Fin 4 → ℂ)).differentiableAt.comp_differentiableWithinAt _ h1).clm_comp
    ((hG.fderivWithin_right boundingCorners.uniqueDiffOn (m := 1) (WithTop.coe_le_coe.2 le_top)
      (extChartAt_target_subset_range q ((extChartAt boundingCorners q).map_source
        hq))).differentiableWithinAt one_ne_zero)

variable (W) in
/-- The form `g⁻¹ dg` in coordinates is flat. -/
theorem localCurvature_chartTwist (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ComplexEnd 3) ∞ g)
    (hgu : ∀ x, IsUnit (g x)) (p : EuclideanHalfSpace 1 × M) (x y : BoundingModel) :
    localCurvature (chartTwist W g (W.collar p)) (range boundingCorners)
      (extChartAt boundingCorners (W.collar p) (W.collar p)) x y = 0 := by
  have hq : W.collar p ∈ (extChartAt boundingCorners (W.collar p)).source :=
    mem_extChartAt_source (W.collar p)
  have hz := extChartAt_target_subset_range (W.collar p)
    ((extChartAt boundingCorners (W.collar p)).map_source hq)
  refine localCurvature_maurerCartan boundingCorners.uniqueDiffOn hz
    (boundingCorners.range_subset_closure_interior hz)
    ((contDiffWithinAt_twistLift W hg p).of_le (WithTop.coe_le_coe.2 le_top)) ?_
    (differentiableWithinAt_chartTwist W hg hgu p) ?_ x y
  · rw [Function.comp_apply, (extChartAt boundingCorners (W.collar p)).left_inv hq]
    exact isUnit_twistLift W hgu p
  filter_upwards [eventually_collar_symm W (lt_add_one (p.1.1 0))] with z ⟨b, _, hbz, _, _⟩ w
  have hu : IsUnit (twistLift W g ((extChartAt boundingCorners (W.collar p)).symm z)) := by
    rw [← hbz]
    exact isUnit_twistLift W hgu b
  exact Ring.mul_inverse_cancel_left _ _ hu

section Parallel

variable [CompactSpace M] (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
  (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i x => τ x (EuclideanSpace.single i 1)) univ)
  (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ComplexEnd 3) ∞ g) (hgu : ∀ x, IsUnit (g x))
  (hgc : ∀ x, Commute (mulI 3) (g x)) {δ : ℝ} (hδ : 0 < δ)
  (hpar : ∀ (i : Fin 4) (s : (x : W.carrier) → TangentSpace boundingCorners x),
    (∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ →
      s (W.collar p) =
        mfderiv boundingCorners boundingCorners W.collar p (collarFrame τ p i)) →
    ∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ → cov s (W.collar p) = 0)

include hcov hτ hg hgu hδ in
/-- The real part of the changed connection is smooth. -/
theorem contMDiff_twistConnection : CovariantDerivative.ContMDiffCovariantDerivative
    (addBilinear cov (twistField W τ g Complex.reCLM δ)) ∞ :=
  contMDiffCovariantDerivative_addBilinear hcov (isSmoothBilinear_twistField W hτ hg hgu _ hδ)

include hcov hτ hg hgu hgc hδ hpar in
/-- In the frame `τ` the Pontryagin integrand is that of the cut-off times the flat form. -/
theorem pontryaginDensity_twist {p : EuclideanHalfSpace 1 × M} (hp : p.1.1 0 < δ)
    (v : Fin 4 → BoundingModel) :
    pontryaginDensity (reTrace 4) (complexForm (addBilinear cov (twistField W τ g Complex.reCLM δ))
        (twistField W τ g Complex.imCLM δ) (W.collar p)) (range boundingCorners) v
        (extChartAt boundingCorners (W.collar p) (W.collar p)) =
      pontryaginDensity (reTrace 4)
        (fun y => collarCut W δ ((extChartAt boundingCorners (W.collar p)).symm y) •
          chartTwist W g (W.collar p) y)
        (range boundingCorners) v (extChartAt boundingCorners (W.collar p) (W.collar p)) := by
  have hq : W.collar p ∈ (extChartAt boundingCorners (W.collar p)).source :=
    mem_extChartAt_source (W.collar p)
  have hz := extChartAt_target_subset_range (W.collar p)
    ((extChartAt boundingCorners (W.collar p)).map_source hq)
  have hcov' := contMDiff_twistConnection hcov hτ hg hgu hδ
  have hS : ContDiffWithinAt ℝ 2
      (fun y => complexify (frameCoord W τ (W.collar p)
        ((extChartAt boundingCorners (W.collar p)).symm y)))
      (range boundingCorners) (extChartAt boundingCorners (W.collar p) (W.collar p)) :=
    complexify.contDiff.comp_contDiffWithinAt
      ((contDiffWithinAt_comp_symm W hq (contMDiffAt_frameCoord W hτ hq)).of_le
        (WithTop.coe_le_coe.2 le_top))
  have hSu : IsUnit (complexify (frameCoord W τ (W.collar p)
      ((extChartAt boundingCorners (W.collar p)).symm
        (extChartAt boundingCorners (W.collar p) (W.collar p))))) := by
    rw [(extChartAt boundingCorners (W.collar p)).left_inv hq]
    obtain ⟨u, hu⟩ := isUnit_of_bijective (bijective_frameCoord W τ hq (mem_range_self p))
    rw [← hu]
    exact ⟨⟨complexify u, complexify ↑u⁻¹, by
      rw [← complexifyMul_mul, Units.mul_inv, complexify_one], by
      rw [← complexifyMul_mul, Units.inv_mul, complexify_one]⟩, rfl⟩
  refine pontryaginDensity_gauge_unit reTrace_mul_comm boundingCorners.uniqueDiffOn hz
    (boundingCorners.range_subset_closure_interior hz) hS hSu
    (hasFDerivWithinAt_complex complexify (complexifyMul Complex.I)
      (differentiableWithinAt_connectionForm hcov' hq)
      (differentiableWithinAt_bilinearForm hcov'
        (isSmoothBilinear_twistField W hτ hg hgu _ hδ) hq)).differentiableWithinAt
    (differentiableWithinAt_smul_form (contDiffWithinAt_comp_symm W hq
      ((contMDiff_collarCut hδ) (W.collar p))|>.differentiableWithinAt (by simp))
      (differentiableWithinAt_chartTwist W hg hgu p)) ?_ v
  filter_upwards [eventually_collar_symm W hp] with y ⟨b, hb, hby, hbs, hey⟩ w
  have h := complexForm_twist_gauge W hτ hg hgu hgc hpar hb hbs w
  rw [hey, hby] at h
  exact h

omit hδ in
/-- The derivative of the cut-off in coordinates. -/
theorem fderivWithin_collarCut (hδ : 0 < δ) (p : EuclideanHalfSpace 1 × M)
    (u : TangentSpace boundingCorners p) :
    fderivWithin ℝ (fun y => collarCut W δ ((extChartAt boundingCorners (W.collar p)).symm y))
        (range boundingCorners) (extChartAt boundingCorners (W.collar p) (W.collar p))
        (mfderiv boundingCorners boundingCorners W.collar p u) =
      -(deriv (collarStep δ) (p.1.1 0) * (show BoundingModel from u).1 0) := by
  have h := fderivWithin_stepCoord (W := W) hδ p u
  rw [fderivWithin_const_sub (boundingCorners.uniqueDiffOn _ (extChartAt_target_subset_range
    (W.collar p) (mem_extChartAt_target (W.collar p))))] at h
  exact neg_eq_iff_eq_neg.1 h

include hcov hτ hg hgu hgc hδ hpar in
/-- **The Pontryagin form of the changed connection along the collar.** -/
theorem complexPontryaginForm_twist_collar {p : EuclideanHalfSpace 1 × M} (hp : p.1.1 0 < δ)
    (u : Fin 4 → BoundingModel) :
    complexPontryaginForm (addBilinear cov (twistField W τ g Complex.reCLM δ))
        (twistField W τ g Complex.imCLM δ) (W.collar p)
        (fun i => mfderiv boundingCorners boundingCorners W.collar p (u i)) =
      1 / (4 * Real.pi ^ 2) * (collarStep δ (p.1.1 0) ^ 2 - collarStep δ (p.1.1 0)) *
        altSum fun σ => deriv (collarStep δ) (p.1.1 0) * (u (σ 0)).1 0 *
          reTrace 3 (leftForm g p.2 (u (σ 1)).2 * leftForm g p.2 (u (σ 2)).2 *
            leftForm g p.2 (u (σ 3)).2) := by
  have hq : W.collar p ∈ (extChartAt boundingCorners (W.collar p)).source :=
    mem_extChartAt_source (W.collar p)
  refine (complexPontryaginForm_apply (contMDiff_twistConnection hcov hτ hg hgu hδ)
    (isSmoothBilinear_twistField W hτ hg hgu _ hδ) (W.collar p) _).trans ?_
  have hcut : DifferentiableWithinAt ℝ
      (fun y => collarCut W δ ((extChartAt boundingCorners (W.collar p)).symm y))
      (range boundingCorners) (extChartAt boundingCorners (W.collar p) (W.collar p)) :=
    (contDiffWithinAt_comp_symm W hq
      ((contMDiff_collarCut hδ) (W.collar p))).differentiableWithinAt (by simp)
  refine (congrArg _ ((pontryaginDensity_twist hcov hτ hg hgu hgc hδ hpar hp _).trans
    (pontryaginDensity_smul_flat (boundingCorners.uniqueDiffOn _
      (extChartAt_target_subset_range (W.collar p)
        ((extChartAt boundingCorners (W.collar p)).map_source hq))) hcut
      (differentiableWithinAt_chartTwist W hg hgu p)
      (localCurvature_chartTwist W hg hgu p) (reTrace 4) reTrace_mul_comm _))).trans ?_
  have hstep : collarCut W δ ((extChartAt boundingCorners (W.collar p)).symm
      (extChartAt boundingCorners (W.collar p) (W.collar p))) = 1 - collarStep δ (p.1.1 0) := by
    rw [(extChartAt boundingCorners (W.collar p)).left_inv hq, collarCut, collarLift_collar]
  have hterm := fun i => fderivWithin_collarCut (W := W) hδ p (u i)
  have hai : ∀ i, chartTwist W g (W.collar p) (extChartAt boundingCorners (W.collar p) (W.collar p))
      (mfderiv boundingCorners boundingCorners W.collar p (u i)) =
      blockEnd (leftForm g p.2 (u i).2) := fun i => by
    refine (chartTwist_eq W hg hq _).trans ?_
    erw [tangentCoordChange_self hq]
    exact twistForm_collar hg hgu p (u i)
  have hneg : (altSum fun σ => -(deriv (collarStep δ) (p.1.1 0) * (u (σ 0)).1 0) *
      reTrace 3 (leftForm g p.2 (u (σ 1)).2 * leftForm g p.2 (u (σ 2)).2 *
        leftForm g p.2 (u (σ 3)).2)) =
      -1 * altSum fun σ => deriv (collarStep δ) (p.1.1 0) * (u (σ 0)).1 0 *
        reTrace 3 (leftForm g p.2 (u (σ 1)).2 * leftForm g p.2 (u (σ 2)).2 *
          leftForm g p.2 (u (σ 3)).2) := by
    rw [← altSum_const_mul]
    exact congrArg altSum (funext fun σ => by ring)
  simp only [hstep, hterm, hai, ← blockEnd_mul, reTrace_blockEnd]
  rw [hneg]
  ring

include hcov hτ hg hgu hδ in
/-- Off the part of the collar below the width the form is that of the first connection. -/
theorem complexPontryaginForm_twist_eq {q : W.carrier}
    (hq : ∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ → W.collar p ≠ q) :
    complexPontryaginForm (addBilinear cov (twistField W τ g Complex.reCLM δ))
      (twistField W τ g Complex.imCLM δ) q = pontryaginForm cov q := by
  have hcut : ∀ᶠ y in 𝓝 q, collarCut W δ y = 0 := by
    filter_upwards [(isCompact_collar_le W (2 * δ / 3)).isClosed.isOpen_compl.mem_nhds
      (fun ⟨p, hp, he⟩ => hq p (by
        have : p.1.1 0 ≤ 2 * δ / 3 := hp
        linarith) he)] with y hy
    by_cases hy' : y ∈ range W.collar
    · obtain ⟨p, rfl⟩ := hy'
      rw [collarCut, collarLift_collar, collarStep_eq_one hδ, sub_self]
      exact le_of_not_ge fun h => hy ⟨p, h, rfl⟩
    · exact collarLift_of_notMem W _ hy'
  have hzero : ∀ φ : ℂ →L[ℝ] ℝ, ∀ᶠ y in 𝓝 q, twistField W τ g φ δ y = 0 := fun φ => by
    filter_upwards [hcut] with y hy
    refine LinearMap.ext fun w => LinearMap.ext fun s => ?_
    rw [twistField_apply, hy]
    exact zero_smul ℝ _
  rw [complexPontryaginForm_eq_of_eventually_eq_zero (contMDiff_twistConnection hcov hτ hg hgu hδ)
    (isSmoothBilinear_twistField W hτ hg hgu _ hδ) (hzero _), pontryaginForm_addBilinear_eq hcov
    (isSmoothBilinear_twistField W hτ hg hgu _ hδ) (hzero _)]

end Parallel

end BordismB

end
