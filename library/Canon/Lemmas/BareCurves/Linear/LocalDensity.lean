/-
Functionals on forms on a surface with boundary that kill the range of the Cauchy-Riemann operator.
-/
import Canon.Lemmas.BareCurves.Linear.FormRange
import Canon.Lemmas.FloerAnalysis.GenericCurves.PlaneDensity
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Holomorphic densities up to the boundary

A functional on the antilinear forms on a surface with boundary that kills the image of the
functions which are real on the boundary is, near each point, the pairing with a holomorphic
function that is real on the boundary.

## Main results

* `BareCurves.exists_density_one`, `BareCurves.exists_densities`: the density near a point, for
  forms with one and with several components.
* `BareCurves.exists_realFunction_eq`: holomorphic functions near a point, as functions on the
  surface.
-/

open Filter FloerAnalysis MeasureTheory Metric Set SkeinCount
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace BareCurves

/-- Functions with values in `ℂ`, as functions with one component. -/
private def oneComponent (O : Set ℂ) : continuousTests ℂ O →ₗ[ℝ] continuousTests (Fin 1 → ℂ) O where
  toFun f := ⟨fun z _ => f.1 z, continuous_pi fun _ => f.2.1,
    f.2.2.1.comp_left (g := fun (c : ℂ) (_ : Fin 1) => c) rfl,
    (tsupport_comp_subset (g := fun (c : ℂ) (_ : Fin 1) => c) rfl f.1).trans f.2.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A functional on smooth functions of the plane with compact support that is bounded by the
supremum and kills the image of `∂ₛ + i ∂ₜ` has, near each point, a holomorphic density. -/
theorem exists_holomorphic_density_of_le_sup {O : Set ℂ} (hO : IsOpen O)
    {l : smoothTests (Fin 1 → ℂ) O →ₗ[ℝ] ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hl : ∀ f : smoothTests (Fin 1 → ℂ) O, ∀ M, (∀ z, ‖f.1 z‖ ≤ M) → |l f| ≤ C * M)
    (hker : ∀ ξ f : smoothTests (Fin 1 → ℂ) O, (∀ z, f.1 z =
      fderiv ℝ ξ.1 z 1 + Complex.I • fderiv ℝ ξ.1 z Complex.I) → l f = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ O) :
    ∃ r > 0, ball z₀ r ⊆ O ∧ ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball z₀ r) ∧
      ∀ f : smoothTests (Fin 1 → ℂ) O, tsupport f.1 ⊆ ball z₀ r →
        l f = ∫ z, (H z * f.1 z 0).re := by
  obtain ⟨r, hr, hrO, L, C', hC', hL, hLl⟩ := exists_continuousTests_extension (B := 0) hO
    contDiffOn_const hC hl (fun ξ f hf => hker ξ f fun z => by simp [hf]) hz₀
  have hs {f : ℂ → Fin 1 → ℂ} (hf : f ∈ smoothTests (Fin 1 → ℂ) (ball z₀ r)) :
      (fun z => f z 0) ∈ continuousTests ℂ (ball z₀ r) :=
    ⟨(continuous_apply 0).comp hf.1.continuous,
      hf.2.1.comp_left (g := fun c : Fin 1 → ℂ => c 0) rfl,
      (tsupport_comp_subset (g := fun c : Fin 1 → ℂ => c 0) rfl f).trans hf.2.2⟩
  have he (f : ℂ → Fin 1 → ℂ) : f = fun z _ => f z 0 :=
    funext fun z => funext fun k => congrArg (f z) (Subsingleton.elim k 0)
  have h1 (f : continuousTests ℂ (ball z₀ r)) : |L (oneComponent _ f)| ≤
      C' * (eLpNorm (f : ℂ → ℂ) ((4 : NNReal) : ENNReal) volume).toReal := by
    refine (hL _).trans_eq ?_
    rw [eLpNorm_congr_norm_ae (g := (f : ℂ → ℂ)) (.of_forall fun z => ?_), ENNReal.coe_ofNat]
    exact pi_norm_const (f.1 z)
  obtain ⟨H, hH, hHL⟩ := GenericCurves.exists_holomorphic_density (l := L ∘ₗ oneComponent _)
    isOpen_ball (by norm_num) h1 fun χ hχ hχc hχs f hf => by
      let ξ : smoothTests (Fin 1 → ℂ) O := ⟨fun z _ => χ z, contDiff_pi.2 fun _ => hχ,
        hχc.comp_left (g := fun (c : ℂ) (_ : Fin 1) => c) rfl,
        (tsupport_comp_subset (g := fun (c : ℂ) (_ : Fin 1) => c) rfl χ).trans (hχs.trans hrO)⟩
      have hd (z v : ℂ) : fderiv ℝ ξ.1 z v = fun _ => fderiv ℝ χ z v := by
        rw [(hasFDerivAt_pi.2 fun _ => (hχ.differentiable (by simp) z).hasFDerivAt).fderiv]
        rfl
      have hf' : ContDiff ℝ ∞ f.1 := by
        have h := hχ.fderiv_right (m := ∞) (by simp)
        rw [funext hf]
        exact (h.clm_apply contDiff_const).add (contDiff_const.mul (h.clm_apply contDiff_const))
      let g : smoothTests (Fin 1 → ℂ) O := ⟨(oneComponent _ f).1, contDiff_pi.2 fun _ => hf',
        (oneComponent _ f).2.2.1, (oneComponent _ f).2.2.2.trans hrO⟩
      refine (hLl g _ rfl).trans (hker ξ g fun z => ?_)
      rw [hd, hd]
      exact funext fun _ => hf z
  refine ⟨r, hr, hrO, H, hH, fun f hf => ?_⟩
  exact (hLl f (oneComponent _ ⟨_, hs ⟨f.2.1, f.2.2.1, hf⟩⟩) (he f.1)).symm.trans (hHL _)

/-- A function with one component, with values and argument conjugated. -/
private def reflect (g : ℂ → Fin 1 → ℂ) (z : ℂ) : Fin 1 → ℂ := starL' ℝ (g (conj z))

private theorem fderiv_reflect {g : ℂ → Fin 1 → ℂ} (hg : ContDiff ℝ ∞ g) (z v : ℂ) :
    fderiv ℝ (reflect g) z v = star (fderiv ℝ g (conj z) (conj v)) :=
  congrArg (fun L : ℂ →L[ℝ] (Fin 1 → ℂ) => L v)
    ((starL' ℝ : (Fin 1 → ℂ) ≃L[ℝ] (Fin 1 → ℂ)).hasFDerivAt.comp z
      ((hg.differentiable (by simp) _).hasFDerivAt.comp z Complex.conjCLE.hasFDerivAt)).fderiv

private theorem conj_mem_ball {z₀ : ℂ} (hz₀ : z₀.im = 0) {r : ℝ} {z : ℂ} (hz : conj z ∈ ball z₀ r) :
    z ∈ ball z₀ r := by
  rw [mem_ball, ← Complex.dist_conj_conj]
  rwa [Complex.conj_eq_iff_im.2 hz₀]

private theorem reflect_mem {z₀ : ℂ} (hz₀ : z₀.im = 0) {r : ℝ} {g : ℂ → Fin 1 → ℂ}
    (hg : g ∈ smoothTests (Fin 1 → ℂ) (ball z₀ r)) :
    reflect g ∈ smoothTests (Fin 1 → ℂ) (ball z₀ r) :=
  ⟨(starL' ℝ : (Fin 1 → ℂ) ≃L[ℝ] (Fin 1 → ℂ)).contDiff.comp (hg.1.comp Complex.conjCLE.contDiff),
    (hg.2.1.comp_homeomorph Complex.conjCLE.toHomeomorph).comp_left (map_zero (starL' ℝ)),
    (tsupport_comp_subset (map_zero (starL' ℝ)) _).trans
      ((tsupport_comp_eq_preimage g Complex.conjCLE.toHomeomorph).subset.trans fun _ hz =>
        conj_mem_ball hz₀ (hg.2.2 hz))⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The points with coordinates near the coordinate of `q` are near `q`. -/
theorem exists_closedBall_subset_chartRegion (q : S) {N : Set S} (hN : N ∈ 𝓝 q) :
    ∃ r > 0, closedBall (chartCoord q q) r ⊆ chartRegion q ∧
      (extChartAt (𝓡∂ 2) q).source ∩ chartCoord q ⁻¹' closedBall (chartCoord q q) r ⊆ N := by
  set e := chartAt (EuclideanHalfSpace 2) q with he
  have hs := mem_chart_source (EuclideanHalfSpace 2) q
  have h1 (p : S) : EuclideanHalfSpace.ofComplex (chartCoord q p) = e p :=
    (congrArg _ (toComplex_eq_chartCoord q p)).symm.trans (EuclideanHalfSpace.ofComplex_toComplex _)
  have h2 : ContinuousAt (fun z => e.symm (EuclideanHalfSpace.ofComplex z)) (chartCoord q q) :=
    ContinuousAt.comp (g := e.symm) (by rw [h1]; exact e.continuousAt_symm (e.map_source hs))
      EuclideanHalfSpace.continuous_ofComplex.continuousAt
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
    ((isOpen_chartRegion q).mem_nhds (chartCoord_mem (mem_extChartAt_source q)))
      (h2.preimage_mem_nhds (by rwa [h1, e.left_inv hs])))
  refine ⟨r, hr, h.trans inter_subset_left, fun p hp => ?_⟩
  have h3 : e.symm (EuclideanHalfSpace.ofComplex (chartCoord q p)) ∈ N := (h hp.2).2
  rwa [h1, e.left_inv (by simpa [extChartAt_source] using hp.1)] at h3

variable [BorderedRiemannSurface S]

/-- Boundary points have real coordinates. -/
theorem chartCoord_im_eq_zero {q p : S} (hp : p ∈ (extChartAt (𝓡∂ 2) q).source)
    (hpb : p ∈ (𝓡∂ 2).boundary S) : (chartCoord q p).im = 0 := by
  refine le_antisymm (not_lt.1 fun h => ?_) (chartAt (EuclideanHalfSpace 2) q p).2
  exact ((𝓡∂ 2).disjoint_interior_boundary).le_bot ⟨(BorderedRiemannSurface.isInteriorPoint_iff
    (chart_mem_atlas _ q) (by rwa [← extChartAt_source (𝓡∂ 2)])).2 h, hpb⟩

variable {T : antilinearForms S 1 →ₗ[ℝ] ℝ} {q : S} {N : Set S}

private theorem exists_density_comp
    (hT : ∀ {Θ : Type} [TopologicalSpace Θ] (f : Θ → antilinearForms S 1),
      (Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S => (f q.1).1 q.2.1 q.2.2) →
        Continuous fun τ => T (f τ))
    (hN : ∀ w ∈ realFunctions S 1, tsupport w ⊆ N →
      ∀ f : antilinearForms S 1, f.1 = dbar w → T f = 0)
    {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hq : closedBall z₀ r₀ ⊆ chartRegion q)
    (hqN : (extChartAt (𝓡∂ 2) q).source ∩ chartCoord q ⁻¹' closedBall z₀ r₀ ⊆ N)
    (P : smoothTests (Fin 1 → ℂ) (ball z₀ r₀) →ₗ[ℝ] smoothTests (Fin 1 → ℂ) (chartRegion q))
    (hP : ∀ f, tsupport (P f).1 ⊆ ball z₀ r₀)
    (hP' : ∀ f M, (∀ z, ‖f.1 z‖ ≤ M) → ∀ z, ‖(P f).1 z‖ ≤ 2 * M)
    (hPd : ∀ ξ f : smoothTests (Fin 1 → ℂ) (ball z₀ r₀), (∀ z, f.1 z =
      fderiv ℝ ξ.1 z 1 + Complex.I • fderiv ℝ ξ.1 z Complex.I) → ∀ z, (P f).1 z =
        fderiv ℝ (P ξ).1 z 1 + Complex.I • fderiv ℝ (P ξ).1 z Complex.I)
    (hPr : ∀ f, ∀ p ∈ (𝓡∂ 2).boundary S, ∀ k, (ofChart q (P f).1 p k).im = 0) :
    ∃ r > 0, ball z₀ r ⊆ ball z₀ r₀ ∧ ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball z₀ r) ∧
      ∀ f : smoothTests (Fin 1 → ℂ) (ball z₀ r₀), tsupport f.1 ⊆ ball z₀ r →
        T (formsOfChart q (P f)) = ∫ z, (H z * f.1 z 0).re := by
  obtain ⟨K, hK, hKb⟩ := exists_norm_formsOfChart_le hT (isCompact_closedBall z₀ r₀) hq
  refine exists_holomorphic_density_of_le_sup (l := T ∘ₗ formsOfChart q ∘ₗ P) isOpen_ball
    (C := K * 2) (by positivity) (fun f M hM => ?_) (fun ξ f hf => ?_) (mem_ball_self hr₀)
  · rw [mul_assoc]
    exact hKb (P f) ((hP f).trans ball_subset_closedBall) _ (hP' f M hM)
  · refine hN (ofChart q (P ξ).1) ⟨contMDiff_ofChart (P ξ).2, hPr ξ⟩
      ((tsupport_ofChart_subset q (P ξ).2.2.1 (P ξ).2.2.2).trans fun p hp =>
        hqN ⟨hp.1, ball_subset_closedBall (hP ξ hp.2)⟩) _ ?_
    rw [dbar_ofChart (P ξ).2]
    exact congrArg (formOfChart q) (funext (hPd ξ f hf))

/-- The product of a continuous function and a test function is integrable. -/
private theorem integrable_re_mul {O O' : Set ℂ} {w : ℂ → ℂ} (hw : ContinuousOn w O)
    {g : ℂ → Fin 1 → ℂ} (hg : g ∈ smoothTests (Fin 1 → ℂ) O') (hgs : tsupport g ⊆ O) :
    Integrable fun z => (w z * g z 0).re := by
  have h := GenericCurves.integrableOn_mul_test isClosed_univ (hw.mono inter_subset_left)
    ⟨fun z => g z 0, (continuous_apply 0).comp hg.1.continuous,
      hg.2.1.comp_left (g := fun c : Fin 1 → ℂ => c 0) rfl,
      (tsupport_comp_subset (g := fun c : Fin 1 → ℂ => c 0) rfl g).trans hgs⟩
  exact Complex.reCLM.integrable_comp (integrableOn_univ.1 h)

/-- **The density near a point.**  A functional on forms, continuous on families, that kills the
image of the functions which are real on the boundary and have their support near `q`, is near `q`
the pairing with a holomorphic function that is real on the boundary. -/
theorem exists_density_one
    (hT : ∀ {Θ : Type} [TopologicalSpace Θ] (f : Θ → antilinearForms S 1),
      (Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S => (f q.1).1 q.2.1 q.2.2) →
        Continuous fun τ => T (f τ))
    (hN : ∀ w ∈ realFunctions S 1, tsupport w ⊆ N →
      ∀ f : antilinearForms S 1, f.1 = dbar w → T f = 0) (hNq : N ∈ 𝓝 q) :
    ∃ r > 0, ball (chartCoord q q) r ⊆ chartRegion q ∧ ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (ball (chartCoord q q) r) ∧
        (∀ z ∈ ball (chartCoord q q) r, z.im = 0 → (H z).im = 0) ∧
          ∀ g : smoothTests (Fin 1 → ℂ) (chartRegion q),
            tsupport g.1 ⊆ ball (chartCoord q q) r ∩ {z | 0 < z.im} →
              T (formsOfChart q g) = ∫ z, (H z * g.1 z 0).re := by
  obtain ⟨r₀, hr₀, hq, hqN⟩ := exists_closedBall_subset_chartRegion q hNq
  by_cases hz₀ : 0 < (chartCoord q q).im
  · obtain ⟨r₁, hr₁, h₁⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
      (closedBall_mem_nhds _ hr₀) ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz₀))
    have hm := (h₁.trans inter_subset_left).trans hq
    obtain ⟨r, hr, hrr, H, hH, h⟩ := exists_density_comp hT hN hr₁ hm
      (fun p hp => hqN ⟨hp.1, (h₁ hp.2).1⟩)
      { toFun := fun f => ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.trans (ball_subset_closedBall.trans hm)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } (fun f => f.2.2.2) (fun f M hM z => (hM z).trans (by
          linarith [(norm_nonneg _).trans (hM z)])) (fun _ _ hf => hf) (fun f p hp k => by
        refine congrArg (fun v : Fin 1 → ℂ => (v k).im)
          (by_contra fun h => ?_ : ofChart q f.1 p = 0)
        have h2 := support_ofChart_subset q f.1 h
        exact (h₁ (ball_subset_closedBall (f.2.2.2 h2.2))).2.ne' (chartCoord_im_eq_zero h2.1 hp))
    have hr' := hrr.trans ball_subset_closedBall
    exact ⟨r, hr, hr'.trans hm, H, hH, fun z hz h0 => absurd h0 (h₁ (hr' hz)).2.ne',
      fun g hg => h ⟨g.1, g.2.1, g.2.2.1, (hg.trans inter_subset_left).trans hrr⟩
        (hg.trans inter_subset_left)⟩
  · replace hz₀ : (chartCoord q q).im = 0 :=
      le_antisymm (not_lt.1 hz₀) (chartAt (EuclideanHalfSpace 2) q q).2
    have hm (f : smoothTests (Fin 1 → ℂ) (ball (chartCoord q q) r₀)) :=
      add_mem f.2 (reflect_mem hz₀ f.2)
    have hd (ξ : smoothTests (Fin 1 → ℂ) (ball (chartCoord q q) r₀)) (z v : ℂ) :
        fderiv ℝ (ξ.1 + reflect ξ.1) z v =
          fderiv ℝ ξ.1 z v + star (fderiv ℝ ξ.1 (conj z) (conj v)) := by
      rw [fderiv_add (ξ.2.1.differentiable (by simp) z)
        ((reflect_mem hz₀ ξ.2).1.differentiable (by simp) z), add_apply, fderiv_reflect ξ.2.1]
    let P : smoothTests (Fin 1 → ℂ) (ball (chartCoord q q) r₀) →ₗ[ℝ]
        smoothTests (Fin 1 → ℂ) (chartRegion q) :=
      { toFun := fun f => ⟨f.1 + reflect f.1, (hm f).1, (hm f).2.1,
          (hm f).2.2.trans (ball_subset_closedBall.trans hq)⟩
        map_add' := fun f g => Subtype.ext (funext fun z => by
          change f.1 z + g.1 z + starL' ℝ (f.1 (conj z) + g.1 (conj z)) =
            f.1 z + starL' ℝ (f.1 (conj z)) + (g.1 z + starL' ℝ (g.1 (conj z)))
          rw [map_add, add_add_add_comm])
        map_smul' := fun c f => Subtype.ext (funext fun z => by
          change c • f.1 z + starL' ℝ (c • f.1 (conj z)) =
            c • (f.1 z + starL' ℝ (f.1 (conj z)))
          rw [map_smul, smul_add]) }
    obtain ⟨r, hr, hrr, H, hH, h⟩ := exists_density_comp hT hN hr₀ hq hqN P (fun f => (hm f).2.2)
      (fun f M hM z => by
        refine (norm_add_le _ _).trans ((add_le_add (hM z) ?_).trans_eq (two_mul M).symm)
        exact (norm_star (f.1 (conj z))).trans_le (hM _))
      (fun ξ f hf z => by
        change f.1 z + star (f.1 (conj z)) = fderiv ℝ (ξ.1 + reflect ξ.1) z 1 +
          Complex.I • fderiv ℝ (ξ.1 + reflect ξ.1) z Complex.I
        rw [hd, hd, hf, hf, star_add, star_smul]
        simp only [map_one, Complex.conj_I, map_neg, star_neg, Complex.star_def]
        module)
      (fun f p hp k => by
        change (ofChart q (f.1 + reflect f.1) p k).im = 0
        by_cases hps : p ∈ (extChartAt (𝓡∂ 2) q).source
        · have h : conj (chartCoord q p) = chartCoord q p :=
            Complex.conj_eq_iff_im.2 (chartCoord_im_eq_zero hps hp)
          rw [ofChart_apply hps, Pi.add_apply, reflect, h]
          change (f.1 (chartCoord q p) k + conj (f.1 (chartCoord q p) k)).im = 0
          rw [Complex.add_im, Complex.conj_im, add_neg_cancel]
        · rw [ofChart_of_notMem hps]
          rfl)
    have hr' := hrr.trans ball_subset_closedBall
    have hH' : DifferentiableOn ℂ (fun z => conj (H (conj z))) (ball (chartCoord q q) r) :=
      fun z hz => by
        have h2 := (hH.differentiableAt (isOpen_ball.mem_nhds (x := conj z)
          (conj_mem_ball hz₀ (by rwa [Complex.conj_conj])))).conj_conj
        rw [Complex.conj_conj] at h2
        exact h2.differentiableWithinAt
    refine ⟨r, hr, hr'.trans hq, fun z => (H z + conj (H (conj z))) / 2,
      (hH.add hH').div_const 2, fun z hz h0 => ?_, fun g hg => ?_⟩
    · simp only [Complex.conj_eq_iff_im.2 h0, Complex.add_conj]
      norm_cast
    · have hg' := hg.trans inter_subset_left
      let f : smoothTests (Fin 1 → ℂ) (ball (chartCoord q q) r₀) :=
        ⟨g.1, g.2.1, g.2.2.1, hg'.trans hrr⟩
      have hf' := reflect_mem hz₀ ⟨g.2.1, g.2.2.1, hg'⟩
      have h1 : formsOfChart q g = formsOfChart q (P f) := by
        refine Subtype.ext (funext fun p => ?_)
        suffices h : ofChart q g.1 p = ofChart q (g.1 + reflect g.1) p from
          ContinuousLinearMap.ext fun v => congrArg (conj (chartDeriv q p v) • ·) h
        by_cases hp : p ∈ (extChartAt (𝓡∂ 2) q).source
        · have h0 : g.1 (conj (chartCoord q p)) = 0 := by
            by_contra h0
            have h1 : 0 < (conj (chartCoord q p)).im := (hg (subset_tsupport g.1 h0)).2
            rw [Complex.conj_im] at h1
            have h2 : 0 ≤ (chartCoord q p).im := (chartAt (EuclideanHalfSpace 2) q p).2
            linarith
          rw [ofChart_apply hp, ofChart_apply hp, Pi.add_apply, reflect, h0, map_zero, add_zero]
        · rw [ofChart_of_notMem hp, ofChart_of_notMem hp]
      have h2 : P ⟨reflect g.1, hf'.1, hf'.2.1, hf'.2.2.trans hrr⟩ = P f := by
        refine Subtype.ext (funext fun z => ?_)
        change reflect g.1 z + star (star (g.1 (conj (conj z)))) = g.1 z + reflect g.1 z
        rw [star_star, Complex.conj_conj, add_comm]
      have h3 : _ = ∫ z, (H z * g.1 z 0).re := h f hg'
      have h4 := h ⟨reflect g.1, hf'.1, hf'.2.1, hf'.2.2.trans hrr⟩ hf'.2.2
      have h5 : ∫ z, (H z * reflect g.1 z 0).re = ∫ z, (conj (H (conj z)) * g.1 z 0).re := by
        rw [← Complex.conjLIE.measurePreserving.integral_comp
          Complex.conjLIE.toHomeomorph.measurableEmbedding]
        refine integral_congr_ae (.of_forall fun z => ?_)
        change (H (conj z) * conj (g.1 (conj (conj z)) 0)).re = (conj (H (conj z)) * g.1 z 0).re
        rw [Complex.conj_conj]
        simp
      have hi {w : ℂ → ℂ} (hw : DifferentiableOn ℂ w (ball (chartCoord q q) r)) :
          Integrable fun z => (w z * g.1 z 0).re := integrable_re_mul hw.continuousOn g.2 hg'
      rw [h2, h5] at h4
      have h6 : ∫ z, ((H z + conj (H (conj z))) / 2 * g.1 z 0).re =
          ((∫ z, (H z * g.1 z 0).re) + ∫ z, (conj (H (conj z)) * g.1 z 0).re) / 2 := by
        rw [← integral_add (hi hH) (hi hH'), ← integral_div]
        refine integral_congr_ae (.of_forall fun z => ?_)
        simp only [← Complex.add_re, ← add_mul, div_mul_eq_mul_div]
        exact Complex.div_ofNat_re _ 2
      rw [h6, h1, ← h4, ← h3]
      ring

variable {n : ℕ}

/-- The inclusion of the component `k`. -/
private def singleMap (k : Fin n) : (Fin 1 → ℂ) →L[ℝ] (Fin n → ℂ) :=
  (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℂ) k).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0)

private theorem singleMap_apply (k : Fin n) (z : Fin 1 → ℂ) (l : Fin n) :
    singleMap k z l = if l = k then z 0 else 0 :=
  Pi.single_apply k (z 0) l

private theorem singleMap_smul (k : Fin n) (c : ℂ) (z : Fin 1 → ℂ) :
    singleMap k (c • z) = c • singleMap k z :=
  Pi.single_smul' k c (z 0)

/-- Forms with one component, as forms in the direction `k`. -/
private def singleForm (k : Fin n) : antilinearForms S 1 →ₗ[ℝ] antilinearForms S n where
  toFun f := ⟨fun p => (singleMap k).comp (f.1 p), (singleMap k).contDiff.contMDiff.comp f.2.1,
    fun p v => (congrArg (singleMap k) (f.2.2 p v)).trans (singleMap_smul k _ _)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => ContinuousLinearMap.comp_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => ContinuousLinearMap.comp_smul _ _ _)

/-- **The densities near a point**, for forms with several components. -/
theorem exists_densities {T : antilinearForms S n →ₗ[ℝ] ℝ}
    (hT : ∀ {Θ : Type} [TopologicalSpace Θ] (f : Θ → antilinearForms S n),
      (Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S => (f q.1).1 q.2.1 q.2.2) →
        Continuous fun τ => T (f τ))
    (hN : ∀ w ∈ realFunctions S n, tsupport w ⊆ N →
      ∀ f : antilinearForms S n, f.1 = dbar w → T f = 0) (hNq : N ∈ 𝓝 q) :
    ∃ r > 0, ball (chartCoord q q) r ⊆ chartRegion q ∧ ∃ H : Fin n → ℂ → ℂ,
      (∀ k, DifferentiableOn ℂ (H k) (ball (chartCoord q q) r) ∧
        ∀ z ∈ ball (chartCoord q q) r, z.im = 0 → (H k z).im = 0) ∧
          ∀ g : smoothTests (Fin n → ℂ) (chartRegion q),
            tsupport g.1 ⊆ ball (chartCoord q q) r ∩ {z | 0 < z.im} →
              T (formsOfChart q g) = ∫ z, ∑ k, (H k z * g.1 z k).re := by
  have h (k : Fin n) : ∃ r > 0, ball (chartCoord q q) r ⊆ chartRegion q ∧ ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (ball (chartCoord q q) r) ∧
        (∀ z ∈ ball (chartCoord q q) r, z.im = 0 → (H z).im = 0) ∧
          ∀ g : smoothTests (Fin 1 → ℂ) (chartRegion q),
            tsupport g.1 ⊆ ball (chartCoord q q) r ∩ {z | 0 < z.im} →
              T (singleForm k (formsOfChart q g)) = ∫ z, (H z * g.1 z 0).re := by
    refine exists_density_one (T := T ∘ₗ singleForm k)
      (fun f hf => hT (fun τ => singleForm k (f τ)) ((singleMap k).continuous.comp hf))
      (fun w hw hwN f hf => ?_) hNq
    have hd (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
        mvfderiv (𝓡∂ 2) (fun r => singleMap k (w r)) p v = singleMap k (mvfderiv (𝓡∂ 2) w p v) :=
      congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) => L v)
        ((singleMap k).hasMFDerivAt.comp p
          ((hw.1.mdifferentiable (by simp) p).hasMFDerivAt)).mfderiv
    refine hN (fun p => singleMap k (w p)) ⟨(singleMap k).contDiff.contMDiff.comp hw.1,
      fun p hp l => ?_⟩ ((tsupport_comp_subset (map_zero _) w).trans hwN) _ (funext fun p =>
        ContinuousLinearMap.ext fun v => ?_)
    · beta_reduce
      rw [singleMap_apply]
      split_ifs
      exacts [hw.2 p hp 0, rfl]
    · refine (congrArg (fun g => singleMap k (g p v)) hf).trans ?_
      refine (map_add (singleMap k) _ _).trans ?_
      exact congrArg₂ (· + ·) (hd p v).symm
        ((singleMap_smul k _ _).trans (congrArg _ (hd p (turn v)).symm))
  choose r hr hrq H hH hreal hg using h
  obtain ⟨δ, hδ, hδr⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    ((isOpen_chartRegion q).mem_nhds (chartCoord_mem (mem_extChartAt_source q)))
      (Filter.iInter_mem.2 fun k => ball_mem_nhds (chartCoord q q) (hr k)))
  have hδk (k : Fin n) := (hδr.trans inter_subset_right).trans (iInter_subset _ k)
  refine ⟨δ, hδ, hδr.trans inter_subset_left, H, fun k => ⟨(hH k).mono (hδk k), fun z hz =>
    hreal k z (hδk k hz)⟩, fun g hgs => ?_⟩
  have h2 (k : Fin n) : tsupport (fun z (_ : Fin 1) => g.1 z k) ⊆ tsupport g.1 :=
    tsupport_comp_subset (g := fun (c : Fin n → ℂ) (_ : Fin 1) => c k) rfl g.1
  let c (k : Fin n) : smoothTests (Fin 1 → ℂ) (chartRegion q) := ⟨fun z _ => g.1 z k,
    contDiff_pi.2 fun _ => contDiff_pi.1 g.2.1 k,
    g.2.2.1.comp_left (g := fun (c : Fin n → ℂ) (_ : Fin 1) => c k) rfl, (h2 k).trans g.2.2.2⟩
  have h1 : formsOfChart q g = ∑ k, singleForm k (formsOfChart q (c k)) := by
    refine Subtype.ext (funext fun p => ContinuousLinearMap.ext fun v => funext fun l => ?_)
    have h3 (k : Fin n) : (singleForm k (formsOfChart q (c k))).1 p v l =
        if l = k then (formsOfChart q g).1 p v k else 0 := by
      refine (singleMap_apply k _ l).trans (if_congr Iff.rfl ?_ rfl)
      refine congrArg (conj (chartDeriv q p v) * ·) (?_ : ofChart q (c k).1 p 0 = ofChart q g.1 p k)
      by_cases hp : p ∈ (extChartAt (𝓡∂ 2) q).source
      · rw [ofChart_apply hp, ofChart_apply hp]
      · rw [ofChart_of_notMem hp, ofChart_of_notMem hp]
        rfl
    rw [Submodule.coe_sum, Finset.sum_apply, sum_apply, Finset.sum_apply]
    simp only [h3]
    simp
  rw [h1, map_sum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ => hg k (c k) ((h2 k).trans (hgs.trans
      (inter_subset_inter_left _ (hδk k))))
  · exact fun k _ => integrable_re_mul (hH k).continuousOn (c k).2 ((h2 k).trans (hgs.trans
      ((inter_subset_inter_left _ (hδk k)).trans inter_subset_left)))

/-- **Holomorphic functions near a point** that are real on the boundary, cut off. -/
theorem exists_realFunction_eq {r : ℝ} (hr : 0 < r) (hrq : ball (chartCoord q q) r ⊆ chartRegion q)
    {H : Fin n → ℂ → ℂ} (hH : ∀ k, DifferentiableOn ℂ (H k) (ball (chartCoord q q) r) ∧
      ∀ z ∈ ball (chartCoord q q) r, z.im = 0 → (H k z).im = 0) :
    ∃ ξ ∈ smoothTests (Fin n → ℂ) (chartRegion q), ofChart q ξ ∈ realFunctions S n ∧
      ∀ z ∈ ball (chartCoord q q) (r / 3), (∀ k, ξ z k = H k z) ∧
        fderiv ℝ ξ z 1 + Complex.I • fderiv ℝ ξ z Complex.I = 0 := by
  let χ : ContDiffBump (chartCoord q q) := ⟨r / 3, r / 2, by positivity, by linarith⟩
  have hχ : tsupport χ ⊆ ball (chartCoord q q) r := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by linarith : r / 2 < r)
  let ξ : ℂ → Fin n → ℂ := fun z k => χ z • H k z
  have hξ : tsupport ξ ⊆ tsupport χ := closure_mono fun z hz h => Function.mem_support.1 hz
    (funext fun k => (congrArg (· • H k z) h).trans (zero_smul ℝ _))
  have hd {z : ℂ} (hz : z ∈ ball (chartCoord q q) r) (k : Fin n) : DifferentiableAt ℂ (H k) z :=
    (hH k).1.differentiableAt (isOpen_ball.mem_nhds hz)
  have hs : ContDiff ℝ ∞ ξ := by
    refine contDiff_pi.2 fun k => contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport χ
    · exact χ.contDiff.contDiffAt.smul ((((hH k).1.contDiffOn isOpen_ball).contDiffAt
        (isOpen_ball.mem_nhds (hχ hz))).restrict_scalars ℝ)
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with y hy
      exact congrFun (image_eq_zero_of_notMem_tsupport fun h => hy (hξ h)) k
  have hξ' : ξ ∈ smoothTests (Fin n → ℂ) (chartRegion q) :=
    ⟨hs, χ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport ξ) hξ, (hξ.trans hχ).trans hrq⟩
  refine ⟨ξ, hξ', ⟨contMDiff_ofChart hξ', fun p hp k => ?_⟩, fun z hz => ?_⟩
  · by_cases hps : p ∈ (extChartAt (𝓡∂ 2) q).source
    · rw [ofChart_apply hps, Complex.smul_im, smul_eq_mul]
      by_cases hz : chartCoord q p ∈ tsupport χ
      · rw [(hH k).2 _ (hχ hz) (chartCoord_im_eq_zero hps hp), mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
    · rw [ofChart_of_notMem hps]
      rfl
  · have h1 : ξ =ᶠ[𝓝 z] fun y k => H k y := by
      filter_upwards [χ.eventuallyEq_one_of_mem_ball hz] with y hy
      exact funext fun k => (congrArg (· • H k y) hy).trans (one_smul ℝ _)
    have hz' : z ∈ ball (chartCoord q q) r := ball_subset_ball (by linarith) hz
    refine ⟨fun k => congrFun h1.eq_of_nhds k, ?_⟩
    rw [h1.fderiv_eq, (hasFDerivAt_pi.2 fun k =>
      (hd hz' k).hasDerivAt.complexToReal_fderiv).fderiv]
    funext k
    change deriv (H k) z * 1 + Complex.I * (deriv (H k) z * Complex.I) = 0
    linear_combination deriv (H k) z * Complex.I_mul_I

end BareCurves
