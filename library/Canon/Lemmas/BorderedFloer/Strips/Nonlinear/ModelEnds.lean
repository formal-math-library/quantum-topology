/-
The coefficients of a model along a decaying field, at the ends of the strips.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Model
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PatchEnds

/-!
# A model at the ends of its strips

Beyond the height of a model the cut-off of a chart is either one, and then the centre is constant
there and fixed by the exponential map, or zero.  In the first case the term of order zero turns a
vector by `-π / 2`, the speed of the frame, in the second by `π / 2`.  So along a field that decays
with its derivative the linearised coefficients of every chart are those of a model operator.

## Main results

* `BorderedFloer.Strips.CurveModel.zero_end_of_cutoff_one`,
  `BorderedFloer.Strips.CurveModel.exists_zero_angle`: the term of order zero at an end.
* `BorderedFloer.Strips.CurveModel.isModelCoeff_lead_zero`: the linearised coefficients.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

/-- The frame turns with the speed `-π / 2`. -/
theorem hasDerivAt_frame (s : ℝ) :
    HasDerivAt frame (-(Real.pi / 2) • (Complex.I * frame s)) s := by
  have h := ((((hasDerivAt_id s).const_sub 1).const_mul (Real.pi / 2)).ofReal_comp.mul_const
    Complex.I).cexp
  refine h.congr_deriv ?_
  simp only [frame, id_eq, Complex.real_smul]
  push_cast
  ring

private theorem le_abs_mul_add_one {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (r : ℝ) :
    r ≤ |ε * (r + 1)| := by
  rw [abs_mul, show |ε| = 1 by rcases hε with rfl | rfl <;> simp, one_mul]
  linarith [le_abs_self (r + 1)]

namespace CurveModel

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) (hv : IsStripMap v Pm Pp)

include hv

/-- Beyond the height the cut-off of a chart is one or zero. -/
theorem cutoff_end (j : Fin M.cover.size) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (∀ s ∈ Icc (0 : ℝ) 1, M.cutoff j (s, ε * (M.height + 1)) = 1) ∨
      ∀ s ∈ Icc (0 : ℝ) 1, M.cutoff j (s, ε * (M.height + 1)) = 0 := by
  by_cases hi : Disjoint (M.cover.nbhd j) E
  · have hd := M.flat_data j hi
    obtain ⟨R, hR⟩ := M.cover.exists_end hv j hε
    set T := max |R| |M.height| + 1
    have hT : R < T ∧ M.height < T := by
      constructor <;> linarith [le_abs_self R, le_abs_self M.height,
        le_max_left |R| |M.height|, le_max_right |R| |M.height|]
    have hcut : ∀ s ∈ Icc (0 : ℝ) 1,
        M.cutoff j (s, ε * (M.height + 1)) = M.cutoff j (s, ε * T) := fun s hs => by
      rcases hε with rfl | rfl
      · rw [one_mul, one_mul, (hd.cutoff_static s hs).1 T hT.2]
      · rw [neg_one_mul, neg_one_mul, (hd.cutoff_static s hs).2 (-T) (by linarith [hT.2])]
    have hxR : R < ε * (ε * T) := by
      rcases hε with rfl | rfl <;> linarith [hT.1]
    refine hR.imp (fun hR s hs => ?_) fun hR s hs => ?_
    · obtain ⟨ht, h1, -⟩ := hR (s, ε * T) ⟨hs, trivial⟩ hxR
      have h := M.cutoff_one j _ ((M.cover.chart j).map_target' ht)
        (subset_tsupport _ (by rw [Function.mem_support, h1]; exact one_ne_zero))
      rw [(M.cover.chart j).right_inv' ht, ContinuousLinearEquiv.apply_symm_apply] at h
      rw [hcut s hs]
      exact h
    · rw [hcut s hs]
      exact image_eq_zero_of_notMem_tsupport fun h =>
        hR (s, ε * T) ⟨hs, trivial⟩ hxR (hd.cutoff.2.2 ⟨h, hs, trivial⟩)
  · have hd := M.east_data j hi
    exact .inr fun s _ => hd.cutoff_bounded _ (le_abs_mul_add_one hε _)

omit [BorderedRiemannSurface X] hv in
/-- Where the cut-off is one at an end the term of order zero turns by `-π / 2`, the speed of the
frame. -/
theorem zero_end_of_cutoff_one (j : Fin M.cover.size) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h1 : M.cutoff j (s, ε * (M.height + 1)) = 1)
    {z : (P × M.data.Parameter) × (Fin 1 → ℂ)} (hz : z.2 ∈ ball 0 M.radius) :
    M.zero j (s, ε * (M.height + 1)) z = -(Real.pi / 2) • Complex.I • z.2 := by
  set x : ℝ × ℝ := (s, ε * (M.height + 1)) with hx
  have hxs : x ∈ strip := ⟨hs, trivial⟩
  have hi : Disjoint (M.cover.nbhd j) E := by
    by_contra hi
    exact one_ne_zero (h1.symm.trans
      ((M.east_data j hi).cutoff_bounded x (le_abs_mul_add_one hε _)))
  have hd := M.flat_data j hi
  have hxW : x ∈ strip ∩ chartPart (M.cover.chart j) :=
    ⟨hxs, hd.cutoff.2.2 ⟨subset_tsupport _ (by rw [Function.mem_support, h1]; simp), hxs⟩⟩
  obtain ⟨a, hev⟩ : ∃ a, ∀ᶠ y in 𝓝[strip ∩ chartPart (M.cover.chart j)] x, M.map j y = a := by
    rcases hε with rfl | rfl
    · obtain ⟨a, -, ha⟩ := hd.static_top
      refine ⟨a, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const continuous_snd).mem_nhds
          (show M.height < x.2 by simp [x]))] with y hy hy'
      exact ha y hy hy'
    · obtain ⟨a, -, ha⟩ := hd.static_bot
      refine ⟨a, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_snd continuous_const).mem_nhds
          (show x.2 < -M.height by simp [x]))] with y hy hy'
      exact ha y hy hy'
  have hax : M.map j x = a := hev.self_of_nhdsWithin hxW
  obtain ⟨O, K, hA, hK, -, hE⟩ := hd.exponential
  obtain ⟨-, hdE, -, hiE⟩ := hE _ (fibreChart_mem hK hA hxW hz)
  have hfib := hasFDerivAt_fibreChart (E := M.expMap j) (A := M.map j) hdE
  have hinv : (fderiv ℝ (fibreChart (M.expMap j) (M.map j) x) z.2).IsInvertible :=
    isInvertible_fderiv_fibreChart hdE hiE
  have hdE' : DifferentiableAt ℝ (M.expMap j a) (frame s * scalarEquiv z.2) := by
    rw [← hax]
    exact hdE
  set g : ℝ → (Fin 1 → ℂ) := fun r => scalarEquiv.symm (M.expMap j a (frame r * scalarEquiv z.2))
  set u₀ : ℂ := -(Real.pi / 2) • (Complex.I * frame s) * scalarEquiv z.2
  have hg : HasDerivAt g
      (scalarEquiv.symm (fderiv ℝ (M.expMap j a) (frame s * scalarEquiv z.2) u₀)) s :=
    scalarEquiv.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (hdE'.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_frame s).mul_const _))
  have hF : fderivWithin ℝ (fun y => fibreChart (M.expMap j) (M.map j) y z.2)
      (strip ∩ chartPart (M.cover.chart j)) x =
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (scalarEquiv.symm (fderiv ℝ (M.expMap j a) (frame s * scalarEquiv z.2) u₀))).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    have hev' : (fun y => fibreChart (M.expMap j) (M.map j) y z.2)
        =ᶠ[𝓝[strip ∩ chartPart (M.cover.chart j)] x] g ∘ Prod.fst :=
      hev.mono fun y hy => by simp [fibreChart, g, hy]
    rw [hev'.fderivWithin_eq_of_mem hxW]
    exact (hg.hasFDerivAt.comp x hasFDerivAt_fst).hasFDerivWithinAt.fderivWithin
      (hd.uniqueDiffOn x hxW)
  have hzero : M.zero j x z = pullZero (strip ∩ chartPart (M.cover.chart j))
      (fibreChart (M.expMap j) (M.map j)) (equationLead (M.cover.readingChart j) J
        (chartModel M.data M.disc M.scale j)) x z := by
    simp [zero, if_pos hi, chartZero, extendZero, h1, x]
  rw [hzero, pullZero, hF, hinv.inverse_apply_eq, hfib.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul,
    map_zero, add_zero, ContinuousLinearEquiv.coe_coe, hax, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  congr 2
  simp only [u₀, x, scalarEquiv_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

/-- **The term of order zero at an end** is the multiplication by `φ i` with `φ` outside `π ℤ`. -/
theorem exists_zero_angle (j : Fin M.cover.size) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ φ : ℝ, (∀ n : ℤ, φ ≠ n * Real.pi) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ z : (P × M.data.Parameter) × (Fin 1 → ℂ), z.2 ∈ ball 0 M.radius →
        M.zero j (s, ε * (M.height + 1)) z = φ • Complex.I • z.2 := by
  have hhalf : ∀ (n : ℤ) (e : ℝ), e = 1 ∨ e = -1 → e * (Real.pi / 2) ≠ n * Real.pi := by
    intro n e he h
    have h2 : e = ((2 * n : ℤ) : ℝ) := by
      push_cast
      exact mul_right_cancel₀ (div_ne_zero Real.pi_ne_zero two_ne_zero)
        (h.trans (by ring))
    rcases he with rfl | rfl
    · have : (2 * n : ℤ) = 1 := by exact_mod_cast h2.symm
      omega
    · have : (2 * n : ℤ) = -1 := by exact_mod_cast h2.symm
      omega
  rcases M.cutoff_end hv j hε with h1 | h0
  · exact ⟨-(Real.pi / 2), fun n => by simpa using hhalf n (-1) (.inr rfl),
      fun s hs z hz => M.zero_end_of_cutoff_one j hε hs (h1 s hs) hz⟩
  · refine ⟨Real.pi / 2, fun n => by simpa using hhalf n 1 (.inl rfl), fun s hs z _ => ?_⟩
    by_cases hi : Disjoint (M.cover.nbhd j) E <;>
      simp [zero, hi, chartZero, eastZero, extendZero, h0 s hs]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The linearised coefficients.**  Along a smooth decaying field of small values, with the term
of order zero taken at a section whose derivative in `t` decays, they are coefficients of a model
operator. -/
theorem isModelCoeff_lead_zero (hp : 2 < p) (hp' : p ≠ ⊤) (j : Fin M.cover.size)
    {f : ℝ × ℝ → Fin 1 → ℂ} (hf : IsSmoothDecaying f) (hfb : ∀ x ∈ strip, ‖f x‖ < M.radius)
    {z : (P × M.data.Parameter) × TR.StripSections 1 p}
    (hz : z ∈ TR.stripDomain M.domain M.radius) {ζ : ℝ × ℝ → Fin 1 → ℂ}
    (hζc : ContinuousOn ζ strip) (hζ0 : ∀ ε > 0, ∃ T, ∀ x ∈ strip, T ≤ |x.2| → ‖ζ x‖ ≤ ε) :
    IsModelCoeff (fun x => M.lead j x (M.base, f x))
      (TR.linZero (M.lead j) (M.zero j) z ζ) := by
  have h := M.isSmoothStripCoeff j
  obtain ⟨-, hAc, -, hlim⟩ := h.linCoeff_props hp hp' hz hζc hζ0
  have hfB : MapsTo f strip (ball 0 M.radius) := fun x hx => mem_ball_zero_iff.2 (hfb x hx)
  have hsel : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => (q.1, (M.base, q.2)) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have ha : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => M.lead j q.1 (M.base, q.2))
      (strip ×ˢ ball 0 M.radius) :=
    h.contDiffOn_lead.comp hsel.contDiffOn fun q hq => ⟨hq.1, M.isOpen_domain.2, hq.2⟩
  have hJ : ContDiffOn ℝ ∞ (fun x => M.lead j x (M.base, f x)) strip :=
    ha.comp (contDiffOn_id.prodMk hf.smooth) fun x hx => ⟨hx, hfB hx⟩
  have hz1 : z.1 ∈ M.domain := hz.1
  have hend : ∀ (ε : ℝ) (L : Filter ℝ) (U : Set ℝ), (ε = 1 ∨ ε = -1) → IsOpen U → U ∈ L →
      Tendsto (fun t : ℝ => |t|) L atTop → (∀ T, ∀ᶠ t in L, T ≤ ε * t) →
      (∀ t ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ ball (0 : Fin 1 → ℂ) M.radius,
        M.lead j (s, t) (M.base, w) = M.lead j (s, ε * (M.height + 1)) (M.base, w)) →
      ∃ φ : ℝ, (∀ n : ℤ, φ ≠ n * Real.pi) ∧
        (∃ l, TendsToStatic (fun x => M.lead j x (M.base, f x)) l L) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (TR.linZero (M.lead j) (M.zero j) z ζ)
          (𝓝[Icc (0 : ℝ) 1] s ×ˢ L) (𝓝 (φ • Gauge.mulI 1)) := by
    intro ε L U hε hU hUL hL hLe hst
    obtain ⟨φ, hφ, hzero⟩ := M.exists_zero_angle hv j hε
    refine ⟨φ, hφ, ⟨_, TendsToStatic.comp (a := fun x w => M.lead j x (M.base, w)) isOpen_ball
      (mem_ball_self M.radius_pos) ha hf.smooth hfB hU hUL
      (fun s hs t ht w hw => hst t ht s hs w hw) (fun s _ => (hf.tendsto hL s).1)
      fun s _ => (hf.tendsto hL s).2⟩, fun s _ => ?_⟩
    have hder : ∀ r ∈ Icc (0 : ℝ) 1, (fderiv ℝ (M.zero j (r, ε * (M.height + 1))) (z.1, 0)).comp
        (ContinuousLinearMap.inr ℝ _ (Fin 1 → ℂ)) = φ • Gauge.mulI 1 := fun r hr => by
      have he : M.zero j (r, ε * (M.height + 1)) =ᶠ[𝓝 (z.1, 0)]
          ⇑((φ • Gauge.mulI 1).comp
            (ContinuousLinearMap.snd ℝ (P × M.data.Parameter) (Fin 1 → ℂ))) :=
        eventually_of_mem ((isOpen_ball.preimage continuous_snd).mem_nhds
          (mem_ball_self M.radius_pos)) fun w hw => by simp [hzero r hr w hw]
      rw [he.fderiv_eq, ContinuousLinearMap.fderiv]
      ext w
      simp
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    obtain ⟨T, hT⟩ := hlim ε (ε * (M.height + 1))
      (hε.imp (fun h => ⟨h, by simp [h]⟩) fun h => ⟨h, by simp [h]⟩) (δ / 2) (half_pos hδ)
    filter_upwards [prod_mem_prod (self_mem_nhdsWithin (a := s) (s := Icc (0 : ℝ) 1)) (hLe T)]
      with x hx
    rw [dist_eq_norm, ← hder x.1 hx.1]
    exact (hT x ⟨hx.1, trivial⟩ hx.2).2.trans_lt (half_lt_self hδ)
  refine ⟨hJ, hAc, fun x hx => (M.lead_base j hx (hfB hx)).1,
    fun x hx => (M.lead_base j hx (hfB hx)).2, ?_, ?_⟩
  · refine hend 1 atTop (Ioi (M.height + 1)) (.inl rfl) isOpen_Ioi (Ioi_mem_atTop _)
      tendsto_abs_atTop_atTop (fun T => (eventually_ge_atTop T).mono fun t ht => by simpa)
      fun t ht s hs w hw => ?_
    rw [one_mul]
    exact (h.static_pos s hs t (mem_Ioi.1 ht).le (M.base, w) ⟨M.isOpen_domain.2, hw⟩).1
  · refine hend (-1) atBot (Iio (-(M.height + 1))) (.inr rfl) isOpen_Iio (Iio_mem_atBot _)
      tendsto_abs_atBot_atTop
      (fun T => (eventually_le_atBot (-T)).mono fun t ht => by linarith)
      fun t ht s hs w hw => ?_
    rw [neg_one_mul]
    exact (h.static_neg s hs t (mem_Iio.1 ht).le (M.base, w) ⟨M.isOpen_domain.2, hw⟩).1

end CurveModel

end BorderedFloer.Strips
