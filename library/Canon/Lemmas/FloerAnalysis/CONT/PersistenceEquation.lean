/-
Persistence of a regular zero of the equation in a chart when the path of structures varies.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ChartCoefficients
import Canon.Lemmas.FloerAnalysis.GLUB.SplicedSolution
import Canon.Lemmas.FloerAnalysis.TR.CoefficientContinuity
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting
import Canon.Lemmas.FloerAnalysis.TR.SectionConvergence
import Canon.Lemmas.FloerAnalysis.TR.StripCoeffBridge

/-!
# A regular zero persists when the path varies

Paths of almost complex structures `J i` tend to `J₀` in the topology of all derivatives.  In a
chart family along a disc of `J₀` the derivatives of the equations of the `J i` at sections near
the section `ξ₀` of the disc tend in operator norm to the linearisation at `ξ₀`.  So, when this
linearisation is completed to an isomorphism, the equation of `J i` has one zero near `ξ₀` with
each value of the completing coordinates, and zeros of the `J i` that converge uniformly to `ξ₀`
converge in the Sobolev norm.  Nothing is asked of the tori for the paths `J i`.

## Main results

* `FloerAnalysis.Persistence.norm_deriv_sub_deriv_le_of_close`: nearby linearisations.
* `FloerAnalysis.Persistence.exists_zero_of_close`: the implicit function theorem for a family.
* `FloerAnalysis.Persistence.exists_persistent_zero`: the persistent zero.
* `FloerAnalysis.Persistence.tendsto_of_stripMap_eq_zero`: convergence in the Sobolev norm.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open MeasureTheory Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Persistence

/-! ### Abstract statements -/

section Coefficients

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The linearisations of two quasilinear maps with close coefficients at two elements with close
values are close in operator norm, up to the distance of the time derivatives in `L^p`. -/
theorem norm_deriv_sub_deriv_le_of_close (J : GLUB.Jets μ p V W)
    {c c' : GLUB.Coefficients μ p V} {x x' : W} {r ε m : ℝ} (hε : 0 ≤ ε) (hm : 0 ≤ m)
    (hr : r ≤ c.radius) (hin : c.InBall J x) (hin' : c'.InBall J x')
    (hx : ∀ᵐ o ∂μ, ‖J.val x o‖ ≤ r) (hx' : ∀ᵐ o ∂μ, ‖J.val x' o‖ ≤ r)
    (hxx : ∀ᵐ o ∂μ, ‖J.val x' o - J.val x o‖ ≤ m)
    (hclose : ∀ᵐ o ∂μ, ∀ z ∈ closedBall (0 : V) r, ‖c'.a o z - c.a o z‖ ≤ ε ∧
      ‖c'.Da o z - c.Da o z‖ ≤ ε ∧ ‖c'.Db o z - c.Db o z‖ ≤ ε) :
    ‖c'.deriv J hin' - c.deriv J hin‖ ≤
      (ε + c.bound * m) * (‖J.dt‖ + J.supConst * ‖J.dt x'‖ + ‖J.val‖) +
        c.bound * J.supConst * ‖J.dt (x' - x)‖ := by
  have hC := c.bound_nonneg
  have hK := J.supConst_nonneg
  set k := ε + c.bound * m
  have hk : 0 ≤ k := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun δ => ?_
  refine (GLUB.Lp_norm_le_sum_of_ae_le (c := ![k, k * (J.supConst * ‖δ‖), k,
      c.bound * (J.supConst * ‖δ‖)])
    (g := ![J.dt δ, J.dt x', J.val δ, J.dt (x' - x)]) ?_ ?_).trans ?_
  · intro i
    fin_cases i <;> simp <;> positivity
  · filter_upwards [Lp.coeFn_sub (c'.deriv J hin' δ) (c.deriv J hin δ), c.coeFn_deriv J hin δ,
      c'.coeFn_deriv J hin' δ, hx, hx', hxx, hclose, J.ae_norm_val_le δ, c.ae_hasFDeriv_a,
      c.ae_bound, c.ae_lipschitz, (J.dt.map_sub x' x) ▸ Lp.coeFn_sub (J.dt x') (J.dt x)]
      with o h₁ h₂ h₃ hz hz' hzz hcl hδ hA hbd hLip hd
    have hsub : closedBall (0 : V) r ⊆ closedBall 0 c.radius := closedBall_subset_closedBall hr
    rw [← mem_closedBall_zero_iff] at hz hz'
    have hdist : c.bound * ‖J.val x' o - J.val x o‖ ≤ c.bound * m :=
      mul_le_mul_of_nonneg_left hzz hC
    have ea : ‖c'.a o (J.val x' o) - c.a o (J.val x o)‖ ≤ k := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (c.a o (J.val x' o)) _).trans
        (add_le_add (hcl _ hz').1 (le_trans ?_ hdist))
      exact (convex_closedBall (0 : V) c.radius).norm_image_sub_le_of_norm_hasFDerivWithin_le hA
        (fun z hz => (hbd z hz).2.1) (hsub hz) (hsub hz')
    have eA : ‖c'.Da o (J.val x' o) - c.Da o (J.val x o)‖ ≤ k :=
      (norm_sub_le_norm_sub_add_norm_sub _ (c.Da o (J.val x' o)) _).trans
        (add_le_add (hcl _ hz').2.1 ((hLip _ (hsub hz') _ (hsub hz)).1.trans hdist))
    have eB : ‖c'.Db o (J.val x' o) - c.Db o (J.val x o)‖ ≤ k :=
      (norm_sub_le_norm_sub_add_norm_sub _ (c.Db o (J.val x' o)) _).trans
        (add_le_add (hcl _ hz').2.2 ((hLip _ (hsub hz') _ (hsub hz)).2.trans hdist))
    simp only [sub_apply, h₁, Pi.sub_apply, h₂, h₃, GLUB.Coefficients.derivFun,
      GLUB.quasilinearDeriv, Fin.sum_univ_four, Matrix.cons_val, hd]
    have e : (J.ds δ o + c'.a o (J.val x' o) (J.dt δ o) +
          c'.Da o (J.val x' o) (J.val δ o) (J.dt x' o) + c'.Db o (J.val x' o) (J.val δ o)) -
        (J.ds δ o + c.a o (J.val x o) (J.dt δ o) +
          c.Da o (J.val x o) (J.val δ o) (J.dt x o) + c.Db o (J.val x o) (J.val δ o)) =
        (c'.a o (J.val x' o) - c.a o (J.val x o)) (J.dt δ o) +
          (c'.Da o (J.val x' o) - c.Da o (J.val x o)) (J.val δ o) (J.dt x' o) +
          (c'.Db o (J.val x' o) - c.Db o (J.val x o)) (J.val δ o) +
          c.Da o (J.val x o) (J.val δ o) (J.dt x' o - J.dt x o) := by
      simp only [sub_apply, map_sub]
      abel
    rw [e]
    refine norm_add₄_le.trans ?_
    gcongr
    · exact ContinuousLinearMap.le_of_opNorm_le _ ea _
    · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul eA hδ (norm_nonneg _) hk))
        (norm_nonneg _))
    · exact ContinuousLinearMap.le_of_opNorm_le _ eB _
    · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hbd _ (hsub hz)).2.1 hδ (norm_nonneg _) hC)) (norm_nonneg _))
  · simp only [Fin.sum_univ_four, Matrix.cons_val]
    have h₁ := mul_le_mul_of_nonneg_left (J.dt.le_opNorm δ) hk
    have h₂ := mul_le_mul_of_nonneg_left (J.val.le_opNorm δ) hk
    linear_combination h₁ + h₂

end Coefficients

/-- The bound for the distance of two nearby linearisations is monotone in the distances. -/
theorem close_bound_le {t a D v x y A B S : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hv : 0 ≤ v) (ha : a ≤ t) (hx₀ : 0 ≤ x) (hx : x ≤ A + D) (hy : y ≤ D * t) :
    (t + B * (S * a)) * (D + S * x + v) + B * S * y ≤
      (t + B * (S * t)) * (D + S * (A + D) + v) + B * S * (D * t) := by
  gcongr

/-- **The implicit function theorem for a family.**  Maps `N i` whose derivatives near `0` tend
to one isomorphism and whose values at `0` tend to `0` are, eventually, injective on one ball
about `0` and have zeros there, which tend to `0`. -/
theorem exists_zero_of_close {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ι : Type*} {l : Filter ι}
    (e : W ≃L[ℝ] Y) {N : ι → W → Y}
    (hclose : ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in l, ∀ w ∈ closedBall (0 : W) δ,
      ∃ T : W →L[ℝ] Y, HasFDerivAt (N i) T w ∧ ‖T - (e : W →L[ℝ] Y)‖ ≤ ε)
    (h0 : Tendsto (fun i => N i 0) l (𝓝 0)) :
    ∃ δ > 0, ∃ η : ι → W, Tendsto η l (𝓝 0) ∧
      ∀ᶠ i in l, N i (η i) = 0 ∧ InjOn (N i) (closedBall 0 δ) := by
  set M : ℝ := ‖(e.symm : Y →L[ℝ] W)‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨δ, hδ, hev⟩ := hclose (1 / (2 * M)) (by positivity)
  have hsmall : ∀ᶠ i in l, 2 * M * ‖N i 0‖ ≤ δ := by
    have := (tendsto_zero_iff_norm_tendsto_zero.1 h0).const_mul (2 * M)
    rw [mul_zero] at this
    exact this.eventually_le_const hδ
  have hMc : M * ((1 / (2 * M)).toNNReal : ℝ) ≤ 1 / 2 := by
    rw [Real.coe_toNNReal _ (by positivity)]
    exact le_of_eq (by field_simp)
  have hall : ∀ᶠ i in l, InjOn (N i) (closedBall 0 δ) ∧
      ∃ η, ‖η‖ ≤ 2 * M * ‖N i 0‖ ∧ N i η = 0 := by
    filter_upwards [hev, hsmall] with i hi hs
    choose! T hT hTe using hi
    have hap : ApproximatesLinearOn (N i) (e : W →L[ℝ] Y) (closedBall 0 δ)
        (1 / (2 * M)).toNNReal := fun x hx y hy => by
      rw [Real.coe_toNNReal _ (by positivity)]
      exact (convex_closedBall (0 : W) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun z hz => (hT z hz).hasFDerivWithinAt) hTe hy hx
    refine ⟨fun x hx y hy hxy => ?_, ?_⟩
    · have h := hap x hx y hy
      rw [hxy, sub_self, zero_sub, norm_neg] at h
      have h' : ‖x - y‖ ≤ M * ‖(e : W →L[ℝ] Y) (x - y)‖ := by
        have h1 := ContinuousLinearMap.le_of_opNorm_le (e.symm : Y →L[ℝ] W)
          (show _ ≤ M by simp [M]) (e (x - y))
        simpa using h1
      have h'' := mul_le_mul_of_nonneg_left h hM.le
      have h3 := mul_le_mul_of_nonneg_right hMc (norm_nonneg (x - y))
      exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (x - y)]))
    · obtain ⟨η, hη, hη0, -⟩ := GLUB.existsUnique_zero hap (M := M) (by simp [M]) hMc hs
      exact ⟨η, hη, hη0⟩
  choose! η hη hη0 using fun i (hi : ∃ η, ‖η‖ ≤ 2 * M * ‖N i 0‖ ∧ N i η = 0) => hi
  refine ⟨δ, hδ, η, ?_, hall.mono fun i hi => ⟨hη0 i hi.2, hi.1⟩⟩
  refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero' (.of_forall fun i => norm_nonneg _)
    (hall.mono fun i hi => hη i hi.2) ?_)
  simpa using (tendsto_zero_iff_norm_tendsto_zero.1 h0).const_mul (2 * M)

/-- A derivative near the first component of an isomorphism, completed by its second component,
is near the isomorphism. -/
theorem exists_augmented_deriv {W Y K : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup K] [NormedSpace ℝ K]
    (e : W ≃L[ℝ] Y × K) {L : W →L[ℝ] Y} (he : ∀ ζ, (e ζ).1 = L ζ) {N : W → Y} {a w : W}
    {T : W →L[ℝ] Y} (hT : HasFDerivAt N T (a + w)) {ε : ℝ} (hTe : ‖T - L‖ ≤ ε) :
    ∃ S : W →L[ℝ] Y × K,
      HasFDerivAt (fun v => (N (a + v), ((ContinuousLinearMap.snd ℝ Y K).comp
        (e : W →L[ℝ] Y × K)) v)) S w ∧ ‖S - (e : W →L[ℝ] Y × K)‖ ≤ ε := by
  have h1 : HasFDerivAt (fun v => N (a + v)) T w := by
    simpa [Function.comp_def] using hT.comp w ((hasFDerivAt_id w).const_add a)
  refine ⟨_, h1.prodMk (((ContinuousLinearMap.snd ℝ Y K).comp
    (e : W →L[ℝ] Y × K)).hasFDerivAt), ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hTe) fun ζ => ?_
  have hsub : ((T.prod ((ContinuousLinearMap.snd ℝ Y K).comp (e : W →L[ℝ] Y × K))) -
      (e : W →L[ℝ] Y × K)) ζ = ((T - L) ζ, 0) :=
    Prod.ext (by simp [he]) (by simp)
  rw [hsub, Prod.norm_mk, norm_zero]
  exact max_le (((T - L).le_opNorm ζ).trans (mul_le_mul_of_nonneg_right hTe (norm_nonneg _)))
    (mul_nonneg ((norm_nonneg _).trans hTe) (norm_nonneg _))

/-! ### The equation in a chart family -/

section Chart

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The term of order zero at the zero section vanishes beyond the time of the chart family. -/
theorem chartB_zero_of_large (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) {q : ℝ × ℝ} (hq : q ∈ strip) (hR : R < |q.2|) :
    GLUB.chartB Φ J (q, 0) = 0 := by
  have hV0 : (q, (0 : Fin d → ℂ)) ∈ V :=
    h.subset_source ⟨hq, mem_ball_self h.radius_pos⟩
  have hnear : ∀ᶠ q' in 𝓝 q, (q', (0 : Fin d → ℂ)) ∈ V :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (h.isOpen_source.mem_nhds hV0)
  have hmd := (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hV0)).mdifferentiableAt
    (by simp)
  rcases lt_abs.1 hR with hlt | hlt
  · refine GLUB.chartB_eq_zero (y := y) hmd ?_
    filter_upwards [hnear, (isOpen_lt continuous_const continuous_snd).mem_nhds hlt]
      with q' h₁ h₂ using h.zero_pos q' h₁ h₂
  · refine GLUB.chartB_eq_zero (y := x) hmd ?_
    filter_upwards [hnear, (isOpen_lt continuous_snd continuous_const).mem_nhds
      (show q.2 < -R by linarith)] with q' h₁ h₂ using h.zero_neg q' h₁ h₂

omit [Fact (1 ≤ p)] in
/-- The coefficients of one path in a chart family, with the fibre derivatives as their
derivatives. -/
theorem exists_chartCoefficients (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    {r : ℝ} (hr : 0 < r) (hrρ : r < ρ) :
    ∃ C : GLUB.Coefficients (volume.restrict strip) p (Fin d → ℂ),
      C.radius = r ∧ (∀ q v, C.a q v = GLUB.chartA Φ J (q, v)) ∧
        (∀ q v, C.b q v = GLUB.chartB Φ J (q, v)) ∧
        ∀ᵐ q ∂volume.restrict strip, ∀ z ∈ closedBall (0 : Fin d → ℂ) r,
          C.Da q z = fderiv ℝ (fun v => GLUB.chartA Φ J (q, v)) z ∧
            C.Db q z = fderiv ℝ (fun v => GLUB.chartB Φ J (q, v)) z := by
  have hsub : (Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ closedBall (0 : Fin d → ℂ) r ⊆ V := fun q hq =>
    h.subset_source ⟨hq.1, closedBall_subset_ball hrρ hq.2⟩
  obtain ⟨C, hCr, hCa, hCb, -, -⟩ := GLUB.exists_coefficients_of_chart p hJ h.isOpen_source
    h.contMDiffOn h.isInvertible hr h.time_nonneg hsub h.static_pos h.static_neg h.zero_pos
    h.zero_neg
  refine ⟨C, hCr, hCa, hCb, ?_⟩
  obtain ⟨hsa, hsb⟩ := GLUB.contDiffOn_chartA_and_chartB h.isOpen_source h.contMDiffOn
    h.isInvertible hJ
  filter_upwards [C.ae_hasFDeriv_a, C.ae_hasFDeriv_b,
    (ae_restrict_mem CR.measurableSet_strip : ∀ᵐ q ∂volume.restrict strip, q ∈ strip)]
    with q hA hB hq z hz
  have hmaps : ∀ v ∈ ball (0 : Fin d → ℂ) ρ, ((q, v) : (ℝ × ℝ) × (Fin d → ℂ)) ∈
      V ∩ {q | q.1.1 ∈ Icc (0 : ℝ) 1} := fun v hv => ⟨h.subset_source ⟨hq, hv⟩, hq.1⟩
  have hud : UniqueDiffWithinAt ℝ (closedBall (0 : Fin d → ℂ) r) z :=
    uniqueDiffOn_convex (convex_closedBall 0 r)
      ((nonempty_ball.2 hr).mono ball_subset_interior_closedBall) z hz
  rw [← hCr] at hud hz
  constructor
  · have hd : DifferentiableAt ℝ (fun v => GLUB.chartA Φ J (q, v)) z :=
      ((hsa.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmaps).contDiffAt
        (isOpen_ball.mem_nhds (closedBall_subset_ball (hCr ▸ hrρ) hz))).differentiableAt (by simp)
    refine hud.eq (hA z hz) (hd.hasFDerivAt.hasFDerivWithinAt.congr (fun v _ => hCa q v) (hCa q z))
  · have hd : DifferentiableAt ℝ (fun v => GLUB.chartB Φ J (q, v)) z :=
      ((hsb.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmaps).contDiffAt
        (isOpen_ball.mem_nhds (closedBall_subset_ball (hCr ▸ hrρ) hz))).differentiableAt (by simp)
    refine hud.eq (hB z hz) (hd.hasFDerivAt.hasFDerivWithinAt.congr (fun v _ => hCb q v) (hCb q z))

variable {ι : Type*} {l : Filter ι} {J : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

omit [Fact (1 ≤ p)] in
/-- The coefficients of converging paths converge, with the fibre derivatives, and their terms
of order zero at the zero section converge in `L^p`. -/
theorem tendsto_chartCoefficients (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J i))
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀) (ht : Tendsto J l (𝓝 J₀))
    {r : ℝ} (hr : 0 < r) (hrρ : r < ρ) :
    ∃ (C₀ : GLUB.Coefficients (volume.restrict strip) p (Fin d → ℂ))
      (C : ι → GLUB.Coefficients (volume.restrict strip) p (Fin d → ℂ)),
      C₀.radius = r ∧ (∀ q v, C₀.a q v = GLUB.chartA Φ J₀ (q, v)) ∧
        (∀ q v, C₀.b q v = GLUB.chartB Φ J₀ (q, v)) ∧
      (∀ i, (C i).radius = r ∧ (∀ q v, (C i).a q v = GLUB.chartA Φ (J i) (q, v)) ∧
        ∀ q v, (C i).b q v = GLUB.chartB Φ (J i) (q, v)) ∧
      (∀ ε > 0, ∀ᶠ i in l, ∀ᵐ q ∂volume.restrict strip, ∀ z ∈ closedBall (0 : Fin d → ℂ) r,
        ‖(C i).a q z - C₀.a q z‖ ≤ ε ∧ ‖(C i).Da q z - C₀.Da q z‖ ≤ ε ∧
          ‖(C i).Db q z - C₀.Db q z‖ ≤ ε) ∧
      Tendsto (fun i => eLpNorm (fun q => (C i).b q 0 - C₀.b q 0) p (volume.restrict strip)) l
        (𝓝 0) := by
  obtain ⟨C₀, h0r, h0a, h0b, h0D⟩ := exists_chartCoefficients (p := p) h hJ₀ hr hrρ
  choose C hCr hCa hCb hCD using fun i => exists_chartCoefficients (p := p) h (hJ i) hr hrρ
  have hs : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)).restrict strip, q ∈ strip :=
    ae_restrict_mem CR.measurableSet_strip
  obtain ⟨ha, ha'⟩ := h.tendstoUniformlyOn_chartA hJ hJ₀ ht hrρ
  obtain ⟨hb, hb'⟩ := h.tendstoUniformlyOn_chartB hJ hJ₀ ht hrρ
  refine ⟨C₀, C, h0r, h0a, h0b, fun i => ⟨hCr i, hCa i, hCb i⟩, fun ε hε => ?_, ?_⟩
  · have key : ∀ {G : Type} [NormedAddCommGroup G] {a b : G}, dist a b < ε → ‖b - a‖ ≤ ε :=
      fun {G _ a b} h => by
        rw [norm_sub_rev, ← dist_eq_norm]
        exact h.le
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 ha ε hε,
      ha' _ (Metric.dist_mem_uniformity
        (α := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] Fin d → ℂ) hε),
        Metric.tendstoUniformlyOn_iff.1 hb' ε hε]
      with i h₁ h₂ h₃
    filter_upwards [hs, h0D, hCD i] with q hq hD0 hD z hz
    rw [hCa, h0a, (hD z hz).1, (hD z hz).2, (hD0 z hz).1, (hD0 z hz).2]
    have k₁ := key (h₁ (q, z) ⟨hq, hz⟩)
    have k₂ := key (G := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (h₂ (q, z) ⟨hq, hz⟩)
    have k₃ := key (G := (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (h₃ (q, z) ⟨hq, hz⟩)
    exact ⟨k₁, k₂, k₃⟩
  set K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-(R + 1)) (R + 1)
  have hK : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  set L : ℝ≥0∞ := (volume K) ^ p.toReal⁻¹
  have hL : L ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
  obtain ⟨ε, hε, hεe⟩ : ∃ ε : ℝ, 0 < ε ∧ L * ENNReal.ofReal ε ≤ e := by
    have : Tendsto (fun ε : ℝ => L * ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
      have h0 := ENNReal.Tendsto.const_mul (a := L)
        ((ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
        (Or.inr hL)
      simpa using h0
    obtain ⟨ε, h1, h2⟩ := ((this.eventually_le_const he).and self_mem_nhdsWithin).exists
    exact ⟨ε, h2, h1⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hb ε hε] with i hi
  have hle : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)).restrict strip,
      ‖(C i).b q 0 - C₀.b q 0‖ ≤ ‖K.indicator (fun _ => ε) q‖ := by
    filter_upwards [hs] with q hq
    rw [hCb, h0b]
    by_cases hqK : q ∈ K
    · rw [indicator_of_mem hqK, Real.norm_of_nonneg hε.le, norm_sub_rev, ← dist_eq_norm]
      exact (hi (q, 0) ⟨hq, mem_closedBall_self hr.le⟩).le
    · have hR : R < |q.2| := by
        by_contra hlt
        exact hqK ⟨hq.1, abs_le.1 ((not_lt.1 hlt).trans (by linarith))⟩
      rw [chartB_zero_of_large h (J i) hq hR, chartB_zero_of_large h J₀ hq hR, sub_self, norm_zero]
      exact norm_nonneg _
  refine (eLpNorm_mono_ae hle).trans (le_trans ?_ hεe)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hK]
  refine (eLpNorm_le_of_ae_bound (C := ε) (Eventually.of_forall fun _ => by
    rw [Real.norm_of_nonneg hε.le])).trans ?_
  gcongr
  rw [Measure.restrict_apply_univ]
  exact ENNReal.rpow_le_rpow (Measure.restrict_apply_le _ _)
    (inv_nonneg.2 ENNReal.toReal_nonneg)

/-- The equation of a path in the chart family, as a map of the sections. -/
def equation (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (ξ : TR.StripSections d p) : Lp (Fin d → ℂ) p (volume.restrict strip) :=
  TR.stripMap (TR.chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
    (TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) (0, ξ)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- With coefficients for the path, the equation at a section with values well inside their ball
is their quasilinear map, and its derivative, the linearisation, is theirs. -/
theorem equation_facts (Jt : GLUB.Jets (volume.restrict strip) p (Fin d → ℂ) (TR.StripSections d p))
    (hJt : ∀ ξ, ∀ᵐ q ∂volume.restrict strip, Jt.val ξ q = (CR.jet ξ q).1 ∧
      Jt.ds ξ q = (CR.jet ξ q).2.1 ∧ Jt.dt ξ q = (CR.jet ξ q).2.2)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {C : GLUB.Coefficients (volume.restrict strip) p (Fin d → ℂ)}
    (ha : ∀ q v, C.a q v = GLUB.chartA Φ J (q, v)) (hb : ∀ q v, C.b q v = GLUB.chartB Φ J (q, v))
    {ξ : TR.StripSections d p} {m : ℝ} (hm : 0 < m)
    (hmargin : ∀ᵐ q ∂volume.restrict strip, ‖Jt.val ξ q‖ + m ≤ C.radius) :
    ∃ hin : C.InBall Jt ξ, equation Φ J ξ = C.op Jt ξ ∧
      HasFDerivAt (equation Φ J) (C.deriv Jt hin) ξ ∧
        TR.linearisation Φ J ξ = C.deriv Jt hin := by
  have hin : C.InBall Jt ξ := hmargin.mono fun q hq => by
    rw [mem_closedBall_zero_iff]
    linarith
  have hd := TR.fderiv_stripMap_slice Jt hJt
    (a := TR.chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
    (b := TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
    (c := (0 : EuclideanSpace ℝ (Fin 0))) ha hb hin hm hmargin
  refine ⟨hin, (TR.op_eq_stripMap Jt hJt ha hb hin).symm, hd, ?_⟩
  exact (TR.linearisation_eq_fderiv Φ J ξ hd.differentiableAt).trans hd.fderiv

/-- The derivatives of the equations of converging paths at sections near a given one tend to the
linearisation of the limit there, in operator norm. -/
theorem exists_deriv_close (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J i))
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀) (ht : Tendsto J l (𝓝 J₀))
    {ξ₀ : TR.StripSections d p} (hξ₀ : ∃ r < ρ, ∀ q, ‖CR.rep ξ₀ q‖ ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ i in l, ∀ w : TR.StripSections d p, ‖w‖ ≤ δ → ∃ T,
      HasFDerivAt (equation Φ (J i)) T (ξ₀ + w) ∧ ‖T - TR.linearisation Φ J₀ ξ₀‖ ≤ ε := by
  obtain ⟨r, hrρ, hr⟩ := hξ₀
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 0)
  obtain ⟨m₀, hm₀, hrm⟩ : ∃ m₀ > 0, r + m₀ + m₀ < ρ := ⟨(ρ - r) / 4, by linarith, by linarith⟩
  obtain ⟨C₀, C, h0r, h0a, h0b, hC, hclose, -⟩ := tendsto_chartCoefficients (p := p) h hJ hJ₀ ht
    (show 0 < r + m₀ + m₀ by linarith) hrm
  obtain ⟨Jt, -, hJt⟩ := TR.exists_stripJets (d := d) hp hp'
  have hval : ∀ᵐ q ∂volume.restrict strip, ‖Jt.val ξ₀ q‖ ≤ r := by
    filter_upwards [hJt ξ₀, CR.rep_ae_eq ξ₀] with q hq hq'
    rw [hq.1, hq']
    exact hr q
  have hvalw : ∀ w : TR.StripSections d p, Jt.supConst * ‖w‖ ≤ m₀ →
      ∀ᵐ q ∂volume.restrict strip, ‖Jt.val (ξ₀ + w) q‖ + m₀ ≤ r + m₀ + m₀ ∧
        ‖Jt.val (ξ₀ + w) q - Jt.val ξ₀ q‖ ≤ Jt.supConst * ‖w‖ := fun w hw => by
    filter_upwards [hval, Jt.ae_norm_val_le w,
      (Jt.val.map_add ξ₀ w) ▸ Lp.coeFn_add (Jt.val ξ₀) (Jt.val w)] with q h₁ h₂ h₃
    rw [h₃, Pi.add_apply, add_sub_cancel_left]
    exact ⟨by linarith [norm_add_le (Jt.val ξ₀ q) (Jt.val w q)], h₂⟩
  obtain ⟨hin₀, -, -, hlin⟩ := equation_facts (Φ := Φ) Jt hJt h0a h0b (ξ := ξ₀) hm₀
    (hval.mono fun q hq => by rw [h0r]; linarith)
  have hS := Jt.supConst_nonneg
  have hC0 := C₀.bound_nonneg
  have hlimε : Tendsto (fun t : ℝ => (t + C₀.bound * (Jt.supConst * t)) *
      (‖Jt.dt‖ + Jt.supConst * (‖Jt.dt ξ₀‖ + ‖Jt.dt‖) + ‖Jt.val‖) +
        C₀.bound * Jt.supConst * (‖Jt.dt‖ * t)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => (t + C₀.bound * (Jt.supConst * t)) *
        (‖Jt.dt‖ + Jt.supConst * (‖Jt.dt ξ₀‖ + ‖Jt.dt‖) + ‖Jt.val‖) +
          C₀.bound * Jt.supConst * (‖Jt.dt‖ * t) := by fun_prop
    simpa using this.tendsto 0
  have hlimS : Tendsto (fun t : ℝ => Jt.supConst * t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul Jt.supConst
  obtain ⟨t, ⟨ht₁, ht₂, ht₃⟩, ht₀ : 0 < t⟩ := ((((hlimε.eventually_le_const hε).and
    ((hlimS.eventually_le_const hm₀).and (eventually_le_nhds one_pos))).filter_mono
      nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨t, ht₀, (hclose t ht₀).mono fun i hi w hw => ?_⟩
  have hw' : Jt.supConst * ‖w‖ ≤ m₀ := (mul_le_mul_of_nonneg_left hw hS).trans ht₂
  obtain ⟨hin, -, hd, -⟩ := equation_facts (Φ := Φ) Jt hJt (hC i).2.1 (hC i).2.2 (ξ := ξ₀ + w)
    hm₀ ((hvalw w hw').mono fun q hq => by rw [(hC i).1]; exact hq.1)
  refine ⟨_, hd, ?_⟩
  rw [hlin]
  refine le_trans ?_ ht₁
  refine (norm_deriv_sub_deriv_le_of_close Jt (r := r + m₀ + m₀) ht₀.le
    (mul_nonneg hS (norm_nonneg w)) h0r.ge hin₀ hin
    (hval.mono fun q hq => hq.trans (by linarith))
    ((hvalw w hw').mono fun q hq => by linarith [hq.1])
    ((hvalw w hw').mono fun q hq => hq.2) hi).trans ?_
  rw [add_sub_cancel_left, map_add]
  have h₁ : ‖Jt.dt w‖ ≤ ‖Jt.dt‖ * t :=
    (Jt.dt.le_opNorm w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg Jt.dt))
  exact close_bound_le ht₀.le hC0 hS (norm_nonneg Jt.dt) (norm_nonneg Jt.val) hw
    (norm_nonneg (Jt.dt ξ₀ + Jt.dt w)) ((norm_add_le (Jt.dt ξ₀) (Jt.dt w)).trans
      (add_le_add le_rfl (h₁.trans (mul_le_of_le_one_right (norm_nonneg Jt.dt) ht₃)))) h₁

/-- The values of the equations of converging paths at a section tend to the value of the
limit. -/
theorem tendsto_equation (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J i))
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀) (ht : Tendsto J l (𝓝 J₀))
    {ξ₀ : TR.StripSections d p} (hξ₀ : ∃ r < ρ, ∀ q, ‖CR.rep ξ₀ q‖ ≤ r) :
    Tendsto (fun i => equation Φ (J i) ξ₀) l (𝓝 (equation Φ J₀ ξ₀)) := by
  obtain ⟨r, hrρ, hr⟩ := hξ₀
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 0)
  obtain ⟨m₀, hm₀, hrm⟩ : ∃ m₀ > 0, r + m₀ + m₀ < ρ := ⟨(ρ - r) / 4, by linarith, by linarith⟩
  obtain ⟨C₀, C, h0r, h0a, h0b, hC, hclose, hb⟩ := tendsto_chartCoefficients (p := p) h hJ hJ₀ ht
    (show 0 < r + m₀ + m₀ by linarith) hrm
  obtain ⟨Jt, -, hJt⟩ := TR.exists_stripJets (d := d) hp hp'
  have hval : ∀ᵐ q ∂volume.restrict strip, ‖Jt.val ξ₀ q‖ ≤ r := by
    filter_upwards [hJt ξ₀, CR.rep_ae_eq ξ₀] with q hq hq'
    rw [hq.1, hq']
    exact hr q
  obtain ⟨-, h00, -, -⟩ := equation_facts (Φ := Φ) Jt hJt h0a h0b (ξ := ξ₀) hm₀
    (hval.mono fun q hq => by rw [h0r]; linarith)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (Metric.tendsto_nhds.2 fun ε hε => ?_)
  have hb' : Tendsto (fun i => (eLpNorm (fun q => (C i).b q 0 - C₀.b q 0) p
      (volume.restrict strip)).toReal) l (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hb
  obtain ⟨A, hA, hAle⟩ : ∃ A > 0, ‖Jt.dt ξ₀‖ + ‖Jt.val ξ₀‖ ≤ A :=
    ⟨_, by positivity, (le_add_iff_nonneg_right _).2 zero_le_one⟩
  filter_upwards [hclose (ε / 2 / A) (by positivity),
    hb'.eventually_lt_const (half_pos hε)] with i hi hi'
  obtain ⟨hin, heq, -, -⟩ := equation_facts (Φ := Φ) Jt hJt (hC i).2.1 (hC i).2.2 (ξ := ξ₀)
    hm₀ (hval.mono fun q hq => by rw [(hC i).1]; linarith)
  rw [dist_zero_right, norm_norm, heq, h00]
  refine (norm_op_sub_op_le Jt (c := C₀) (c' := C i) (ε := ε / 2 / A) (by positivity)
    (show 0 ≤ r + m₀ + m₀ by linarith) h0r.ge (hC i).1.ge
    (hval.mono fun q hq => hq.trans (by linarith))
    (hi.mono fun q hq z hz => ⟨(hq z hz).1, (hq z hz).2.2⟩)).trans_lt ?_
  have h2 : ε / 2 / A * A = ε / 2 := div_mul_cancel₀ _ hA.ne'
  have h3 := mul_le_mul_of_nonneg_left hAle (show 0 ≤ ε / 2 / A by positivity)
  rw [mul_add, h2] at h3
  linarith

/-- **The persistent zero.**  If the linearisation at a zero for `J₀` is completed to an
isomorphism by further coordinates, then for paths near `J₀` the equation with these coordinates
is injective on one ball about the zero and has one solution with the coordinates of the zero,
which tends to it. -/
theorem exists_persistent_zero (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J i))
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀) (ht : Tendsto J l (𝓝 J₀))
    {ξ₀ : TR.StripSections d p} (hξ₀ : ∃ r < ρ, ∀ q, ‖CR.rep ξ₀ q‖ ≤ r)
    (hzero : equation Φ J₀ ξ₀ = 0) {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (e : TR.StripSections d p ≃L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) × K)
    (he : ∀ ζ, (e ζ).1 = TR.linearisation Φ J₀ ξ₀ ζ) :
    ∃ δ > 0, ∃ η : ι → TR.StripSections d p, Tendsto η l (𝓝 ξ₀) ∧ ∀ᶠ i in l,
      equation Φ (J i) (η i) = 0 ∧ (e (η i)).2 = (e ξ₀).2 ∧
        InjOn (fun ζ => (equation Φ (J i) ζ, (e ζ).2)) (closedBall ξ₀ δ) := by
  have hclose := fun ε (hε : (0 : ℝ) < ε) => exists_deriv_close hp hp' h hJ hJ₀ ht hξ₀ hε
  have hlim := tendsto_equation hp hp' h hJ hJ₀ ht hξ₀
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  let π : TR.StripSections d p →L[ℝ] K :=
    (ContinuousLinearMap.snd ℝ _ K).comp
      (e : TR.StripSections d p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) × K)
  obtain ⟨δ, hδ, η, hη, hev⟩ := exists_zero_of_close e
    (N := fun i w => (equation Φ (J i) (ξ₀ + w), π w)) (l := l)
    (fun ε hε => (hclose ε hε).imp fun t ht' => ⟨ht'.1, ht'.2.mono fun i hi w hw => by
      obtain ⟨T, hT, hTe⟩ := hi w (mem_closedBall_zero_iff.1 hw)
      exact exists_augmented_deriv e he hT hTe⟩)
    (by
      rw [show (0 : Lp (Fin d → ℂ) p (volume.restrict strip) × K) = (0, 0) from rfl]
      simp only [add_zero, map_zero]
      exact (hzero ▸ hlim).prodMk_nhds tendsto_const_nhds)
  refine ⟨δ, hδ, fun i => ξ₀ + η i, by simpa using hη.const_add ξ₀, ?_⟩
  filter_upwards [hev] with i hi
  obtain ⟨h₁, h₂⟩ := hi
  obtain ⟨h₃, h₄⟩ := Prod.mk_eq_zero.1 h₁
  refine ⟨h₃, ?_, fun ζ hζ ζ' hζ' hζζ => ?_⟩
  · rw [map_add, Prod.snd_add]
    exact add_eq_left.2 h₄
  · obtain ⟨h₅, h₆⟩ := Prod.ext_iff.1 hζζ
    have h₇ := h₂ (mem_closedBall_zero_iff.2 (mem_closedBall_iff_norm.1 hζ))
      (mem_closedBall_zero_iff.2 (mem_closedBall_iff_norm.1 hζ'))
      (Prod.ext (by simpa using h₅) (by simpa [π] using h₆))
    simpa using h₇

/-- **Convergence in the Sobolev norm.**  Zeros of the equations of converging paths whose
values converge uniformly to those of a zero with finite-dimensional kernel and closed range of
the linearisation converge in the norm. -/
theorem tendsto_of_stripMap_eq_zero (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J i))
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀) (ht : Tendsto J l (𝓝 J₀))
    {ξ₀ : TR.StripSections d p} (hξ₀ : ∃ r < ρ, ∀ q, ‖CR.rep ξ₀ q‖ ≤ r)
    (hzero : equation Φ J₀ ξ₀ = 0)
    [FiniteDimensional ℝ (TR.linearisation Φ J₀ ξ₀).ker]
    (hrange : IsClosed (Set.range (TR.linearisation Φ J₀ ξ₀)))
    {η : ι → TR.StripSections d p}
    (hsup : Tendsto (fun i => TR.repBounded hp hp' (η i)) l (𝓝 (TR.repBounded hp hp' ξ₀)))
    (hη : ∀ᶠ i in l, equation Φ (J i) (η i) = 0) : Tendsto η l (𝓝 ξ₀) := by
  obtain ⟨r, hrρ, hr⟩ := hξ₀
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 0)
  set r' := (r + ρ) / 2 with hr'
  set m₀ := (ρ - r) / 2 with hm₀
  have hm₀0 : 0 < m₀ := by rw [hm₀]; linarith
  obtain ⟨C₀, C, h0r, h0a, h0b, hC, hclose, hb⟩ := tendsto_chartCoefficients (p := p) h hJ hJ₀ ht
    (show 0 < r' by linarith) (show r' < ρ by linarith)
  obtain ⟨Jt, hinj, hJt⟩ := TR.exists_stripJets (d := d) hp hp'
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  have hval : ∀ ζ : TR.StripSections d p,
      ∀ᵐ q ∂volume.restrict strip, Jt.val ζ q = CR.rep ζ q := fun ζ => by
    filter_upwards [hJt ζ, CR.rep_ae_eq ζ] with q hq hq' using hq.1.trans hq'
  have hmargin : ∀ᵐ q ∂volume.restrict strip, ‖Jt.val ξ₀ q‖ + m₀ ≤ r' := by
    filter_upwards [hval ξ₀] with q hq
    rw [hq]
    linarith [hr q]
  obtain ⟨hin₀, h00, -, hlin⟩ := equation_facts (Φ := Φ) Jt hJt h0a h0b (ξ := ξ₀) hm₀0
    (hmargin.mono fun q hq => by rw [h0r]; exact hq)
  have : FiniteDimensional ℝ (LinearMap.ker (C₀.deriv Jt hin₀ : TR.StripSections d p →ₗ[ℝ]
      Lp (Fin d → ℂ) p (volume.restrict strip))) := by
    rw [← hlin]; infer_instance
  have hs : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)).restrict strip, q ∈ strip :=
    ae_restrict_mem CR.measurableSet_strip
  have hsup' : ∀ m > 0, ∀ᶠ i in l, ∀ᵐ q ∂volume.restrict strip,
      ‖Jt.val (η i - ξ₀) q‖ ≤ m := fun m hm => by
    filter_upwards [hsup.eventually (Metric.ball_mem_nhds _ hm)] with i hi
    filter_upwards [hval (η i - ξ₀), hs] with q hq hqs
    rw [hq]
    have h1 := (BoundedContinuousFunction.dist_coe_le_dist (⟨q, hqs⟩ : strip)).trans hi.le
    simpa [dist_eq_norm] using h1
  have h0 : Tendsto (fun i => η i - ξ₀) l (𝓝 0) := by
    refine tendsto_zero_of_op_eq_zero Jt hinj C₀ C hm₀0 hmargin (by linarith) h0r.ge
      (fun i => (hC i).1.ge) hin₀
      (h00.symm.trans hzero) (by rw [← hlin]; exact hrange)
      (fun ε hε => (hclose ε hε).mono fun i hi => hi.mono fun q hq z hz =>
        ⟨(hq z hz).1, (hq z hz).2.2⟩) hb hsup' ?_
    filter_upwards [hη, hsup' m₀ hm₀0] with i hi hi'
    rw [add_sub_cancel, TR.op_eq_stripMap Jt hJt
      (a := TR.chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J i)
      (b := TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J i)
      (c := (0 : EuclideanSpace ℝ (Fin 0))) (hC i).2.1 (hC i).2.2 ?_]
    · exact hi
    filter_upwards [hi', hmargin,
      (Jt.val.map_sub (η i) ξ₀) ▸ Lp.coeFn_sub (Jt.val (η i)) (Jt.val ξ₀)] with q h₁ h₂ h₃
    rw [h₃, Pi.sub_apply] at h₁
    rw [mem_closedBall_zero_iff, (hC i).1]
    linarith [norm_le_norm_add_norm_sub' (Jt.val (η i) q) (Jt.val ξ₀ q)]
  simpa using h0.add_const ξ₀

end Chart

end FloerAnalysis.Persistence
