/-
The orientation of coherently oriented crossing charts of a Riemann surface.
-/
import Canon.HeegaardFloer.Hat
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FloerAnalysis.IND.Chart
import Canon.Lemmas.FloerAnalysis.NICE.CellsChart
import Canon.Lemmas.HeegaardFloer.Degree
import Canon.Lemmas.Topology.LocalSignComp
import Canon.Lemmas.Topology.PlanarSignFamily

/-!
# The orientation of coherently oriented charts

The local sign of an embedded disc, read in a positive chart at its centre, does not depend on
the chart and is constant along a continuous family of embedded discs.  So charts that are
coherently oriented have one sign against positive charts.  For two crossing charts this sign is
the product of the signs by which their coordinates differ.

## Main results

* `FloerAnalysis.CodeOrientation.localSign_eq_mul`: the sign of a map that keeps the axes.
* `FloerAnalysis.CodeOrientation.localSign_chart_eq`: independence of the positive chart.
* `FloerAnalysis.CodeOrientation.localSign_eq_of_homotopy`: constancy along a family of discs.
* `FloerAnalysis.CodeOrientation.localSign_eq_of_areCoherentlyOriented`: one sign for all charts.
-/

noncomputable section

open Set Metric Filter Topology HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.CodeOrientation

/-! ### Maps that keep the two axes -/

/-- The linear map that multiplies the two coordinates by given factors. -/
def scaleAxes (a b : ℝ) : ℂ →L[ℝ] ℂ :=
  a • Complex.reCLM.smulRight (1 : ℂ) + b • Complex.imCLM.smulRight Complex.I

theorem scaleAxes_re (a b : ℝ) (z : ℂ) : (scaleAxes a b z).re = a * z.re := by simp [scaleAxes]

theorem scaleAxes_im (a b : ℝ) (z : ℂ) : (scaleAxes a b z).im = b * z.im := by simp [scaleAxes]

theorem det_scaleAxes (a b : ℝ) : (scaleAxes a b).det = a * b := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [scaleAxes, LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]

/-- A map that keeps the signs of both coordinates preserves orientation at the centre. -/
theorem isOrientationPreservingAt_of_signs {T : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn T (ball 0 r)) (hT0 : T 0 = 0)
    (hre : ∀ z ∈ ball (0 : ℂ) r, z.re ≠ 0 → 0 < z.re * (T z).re)
    (him : ∀ z ∈ ball (0 : ℂ) r, z.im ≠ 0 → 0 < z.im * (T z).im) :
    IsOrientationPreservingAt T 0 := by
  refine isOrientationPreservingAt_of_segment hr hc fun t ht y hy h => ?_
  rw [hT0, sub_zero, sub_zero] at h
  have hy0 : y.re ≠ 0 ∨ y.im ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hy.2 (Complex.ext h'.1 h'.2)
  have key : ∀ a b : ℝ, 0 < a * b → (1 - t) * b + t * a ≠ 0 := fun a b hab e => by
    have h1 : (1 - t) * (a * b) + t * (a * a) = 0 := by linear_combination a * e
    have ha : 0 < a * a := mul_self_pos.2 (left_ne_zero_of_mul hab.ne')
    rcases eq_or_lt_of_le ht.2 with rfl | h'
    · simp at h1
      simp [h1] at ha
    · nlinarith [mul_pos (sub_pos.2 h') hab, mul_nonneg ht.1 ha.le]
  have h2 := congrArg Complex.re h
  have h3 := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Complex.zero_re, Complex.zero_im] at h2 h3
  rcases hy0 with h' | h'
  · exact key _ _ (hre y hy.1 h') h2
  · exact key _ _ (him y hy.1 h') h3

/-- **The sign of a map that keeps the two axes** is the product of the signs of its action on
the two coordinates. -/
theorem localSign_eq_mul {T : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hc : ContinuousOn T (ball 0 r))
    (hi : InjOn T (ball 0 r)) (hT0 : T 0 = 0) {e₁ e₂ : ℤ} (h₁ : e₁ = 1 ∨ e₁ = -1)
    (h₂ : e₂ = 1 ∨ e₂ = -1)
    (hre : ∀ z ∈ ball (0 : ℂ) r, z.re ≠ 0 → 0 < (e₁ : ℝ) * (z.re * (T z).re))
    (him : ∀ z ∈ ball (0 : ℂ) r, z.im ≠ 0 → 0 < (e₂ : ℝ) * (z.im * (T z).im)) :
    Complex.localSign T 0 = (e₁ : ℝ) * e₂ := by
  set R := scaleAxes e₁ e₂ with hR
  have hdet : R.det = (e₁ : ℝ) * e₂ := det_scaleAxes _ _
  have hRi : Function.Injective R := fun z z' h => by
    have hre' := congrArg Complex.re h
    have him' := congrArg Complex.im h
    simp only [hR, scaleAxes_re, scaleAxes_im] at hre' him'
    exact Complex.ext (mul_left_cancel₀ (by rcases h₁ with rfl | rfl <;> simp) hre')
      (mul_left_cancel₀ (by rcases h₂ with rfl | rfl <;> simp) him')
  have h1 : Complex.localSign (R ∘ T) 0 = 1 := by
    rw [Complex.localSign, if_pos]
    refine isOrientationPreservingAt_of_signs hr (R.continuous.comp_continuousOn hc)
      (by simp [hT0]) (fun z hz h => ?_) fun z hz h => ?_
    · rw [Function.comp_apply, scaleAxes_re, mul_left_comm]
      exact hre z hz h
    · rw [Function.comp_apply, scaleAxes_im, mul_left_comm]
      exact him z hz h
  have h2 : Complex.localSign R (T 0) = (e₁ : ℝ) * e₂ := by
    rw [← hdet]
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp at hdet <;> rw [hdet] <;>
      first
      | exact Complex.localSign_eq_one_of_hasFDerivAt R.hasFDerivAt
          (Eventually.of_forall fun y => R.continuous.continuousAt) (by rw [hdet]; norm_num)
      | exact Complex.localSign_eq_neg_one_of_hasFDerivAt R.hasFDerivAt (by rw [hdet]; norm_num)
  rw [Complex.localSign_comp isOpen_ball hc hi isOpen_univ R.continuous.continuousOn hRi.injOn
    (mem_ball_self hr) (mem_univ _), h2] at h1
  have h3 : ((e₁ : ℝ) * e₂) * ((e₁ : ℝ) * e₂) = 1 := by
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp
  linear_combination ((e₁ : ℝ) * e₂) * h1 - Complex.localSign T 0 * h3

/-! ### Positive charts -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The oriented area of a linear map is its determinant. -/
theorem area_eq_det (L : ℂ →L[ℝ] ℂ) : Cells.area L = L.det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [Cells.area, LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  ring

/-- A positive chart has sign one against the holomorphic chart at each of its points. -/
theorem localSign_chartAt {χ : OpenPartialHomeomorph S ℂ} (hχ : Cells.IsPositive χ) {q : S}
    (hq : q ∈ χ.source) :
    Complex.localSign (χ ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) = 1 := by
  obtain ⟨L, hL, hpos⟩ := hχ q hq
  refine Complex.localSign_eq_one_of_hasFDerivAt hL ?_ (area_eq_det L ▸ hpos)
  set φ := chartAt ℂ q
  have hmem : φ q ∈ (φ.symm ≫ₕ χ).source :=
    ⟨φ.map_source (mem_chart_source ℂ q), by simpa [φ, mem_chart_source ℂ q] using hq⟩
  filter_upwards [(φ.symm ≫ₕ χ).open_source.mem_nhds hmem] with y hy
  exact (φ.symm ≫ₕ χ).continuousAt hy

/-- **The sign of an embedded disc does not depend on the positive chart.** -/
theorem localSign_chart_eq {h : ℂ → S} {r : ℝ} (hr : 0 < r) (hc : ContinuousOn h (ball 0 r))
    (hi : InjOn h (ball 0 r)) {χ χ' : OpenPartialHomeomorph S ℂ} (hχ : Cells.IsPositive χ)
    (hχ' : Cells.IsPositive χ') (hq : h 0 ∈ χ.source) (hq' : h 0 ∈ χ'.source) :
    Complex.localSign (χ' ∘ h) 0 = Complex.localSign (χ ∘ h) 0 := by
  set φ := chartAt ℂ (h 0) with hφ
  -- the transition to a positive chart `ψ` from the chart at the point
  have hstep : ∀ ψ : OpenPartialHomeomorph S ℂ, Cells.IsPositive ψ → h 0 ∈ ψ.source →
      Complex.localSign (ψ ∘ h) 0 = Complex.localSign (φ ∘ h) 0 := by
    intro ψ hψ hqψ
    have hopen := (hc.isOpen_inter_preimage isOpen_ball
      (φ.open_source.inter ψ.open_source)).mem_nhds
      ⟨mem_ball_self hr, mem_chart_source ℂ _, hqψ⟩
    obtain ⟨s, hs, hsU⟩ := Metric.mem_nhds_iff.1 hopen
    have hφh : ContinuousOn (φ ∘ h) (ball 0 s) :=
      φ.continuousOn.comp (hc.mono fun z hz => (hsU hz).1) fun z hz => (hsU hz).2.1
    have hφhi : InjOn (φ ∘ h) (ball 0 s) := fun z hz z' hz' e =>
      hi (hsU hz).1 (hsU hz').1 (φ.injOn (hsU hz).2.1 (hsU hz').2.1 e)
    set V := (φ.symm ≫ₕ ψ).source
    have hv : (φ ∘ h) 0 ∈ V :=
      ⟨φ.map_source (mem_chart_source ℂ _),
        by simpa [φ, mem_chart_source ℂ (h 0)] using hqψ⟩
    have he := Complex.localSign_comp isOpen_ball hφh hφhi (φ.symm ≫ₕ ψ).open_source
      (φ.symm ≫ₕ ψ).continuousOn (φ.symm ≫ₕ ψ).injOn (mem_ball_self hs) hv
    have h1 : Complex.localSign (φ.symm ≫ₕ ψ) (φ (h 0)) = 1 := localSign_chartAt hψ hqψ
    rw [Function.comp_apply, h1, one_mul] at he
    rw [← he]
    refine Complex.localSign_congr ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) hs] with z hz
    simp [φ.left_inv (hsU hz).2.1]
  rw [hstep χ' hχ' hq', hstep χ hχ hq]

variable [RiemannSurface S]

/-- The chart of the atlas at a point is positive. -/
theorem isPositive_chartAt (q : S) : Cells.IsPositive (chartAt ℂ q) := by
  intro y hy
  have hd := ChartChange.hasStrictDerivAt (IsManifold.chart_mem_maximalAtlas y)
    (IsManifold.chart_mem_maximalAtlas q) (mem_chart_source ℂ y) hy
  exact ⟨_, hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ,
    Cells.area_mul_pos (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas y)
      (IsManifold.chart_mem_maximalAtlas q) (mem_chart_source ℂ y) hy)⟩

/-- **The sign of an embedded disc is constant along a continuous family of embedded discs.** -/
theorem localSign_eq_of_homotopy {h : ℝ → ℂ → S}
    (hc : ContinuousOn (Function.uncurry h) (Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1))
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (h t) (ball 0 1)) :
    Complex.localSign (chartAt ℂ (h 1 0) ∘ h 1) 0 =
      Complex.localSign (chartAt ℂ (h 0 0) ∘ h 0) 0 := by
  set F : unitInterval → ℝ := fun t => Complex.localSign (chartAt ℂ (h t 0) ∘ h t) 0
  suffices hF : IsLocallyConstant F by
    simpa [F] using hF.apply_eq_of_isPreconnected isPreconnected_univ
      (x := (1 : unitInterval)) (y := 0) (mem_univ _) (mem_univ _)
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
  set χ := chartAt ℂ (h t₀ 0)
  have hK : ContinuousOn (fun q : unitInterval × ℂ => h q.1 q.2) (univ ×ˢ ball (0 : ℂ) 1) :=
    hc.comp (f := fun q : unitInterval × ℂ => ((q.1 : ℝ), q.2)) (by fun_prop)
      fun q hq => ⟨q.1.2, hq.2⟩
  have hopen := (hK.isOpen_inter_preimage (isOpen_univ.prod isOpen_ball)
    χ.open_source).mem_nhds (x := (t₀, 0))
    ⟨⟨mem_univ _, mem_ball_self one_pos⟩, mem_chart_source ℂ _⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hopen
  rw [← ball_prod_same] at hsub
  filter_upwards [ball_mem_nhds t₀ hδ] with t ht
  have hin : ∀ z ∈ ball (0 : ℂ) (min δ 1), ∀ s ∈ ball t₀ δ, h s z ∈ χ.source :=
    fun z hz s hs => (hsub (mk_mem_prod hs (ball_subset_ball (min_le_left _ _) hz))).2
  have hcs : ∀ s : unitInterval, ContinuousOn (h s) (ball 0 1) := fun s =>
    hc.comp (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨s.2, hz⟩
  have hR : 0 < min δ 1 := lt_min hδ one_pos
  have hchart : ∀ s ∈ ball t₀ δ, F s = Complex.localSign (χ ∘ h s) 0 := fun s hs =>
    localSign_chart_eq hR ((hcs s).mono (ball_subset_ball (min_le_right _ _)))
      ((hi s s.2).mono (ball_subset_ball (min_le_right _ _))) (isPositive_chartAt _)
      (isPositive_chartAt _) (hin 0 (mem_ball_self hR) s hs) (mem_chart_source ℂ _)
  rw [hchart t ht, hchart t₀ (mem_ball_self hδ)]
  refine Complex.localSign_eq_of_mem_ball (K := fun s => χ ∘ h s) hR ht ?_ fun s hs => ?_
  · exact χ.continuousOn.comp
      (hK.mono (prod_mono (subset_univ _) (ball_subset_ball (min_le_right _ _))))
      fun q hq => hin _ hq.2 _ hq.1
  · exact fun z hz z' hz' e => hi s s.2 (ball_subset_ball (min_le_right _ _) hz)
      (ball_subset_ball (min_le_right _ _) hz')
      (χ.injOn (hin z hz s hs) (hin z' hz' s hs) e)

/-- **Coherently oriented charts have one sign against positive charts.** -/
theorem localSign_eq_of_areCoherentlyOriented {m : ℕ}
    {c : Fin m → OpenPartialHomeomorph (univ : Set S) ℂ} (hco : AreCoherentlyOriented c)
    {χ : Fin m → OpenPartialHomeomorph S ℂ}
    (hχ : ∀ p, Cells.IsPositive (χ p)) (hmem : ∀ p, ((c p).symm 0 : S) ∈ (χ p).source)
    (p q : Fin m) :
    Complex.localSign (fun z => χ p ((c p).symm z : S)) 0 =
      Complex.localSign (fun z => χ q ((c q).symm z : S)) 0 := by
  obtain ⟨h, hc, hprop, h01⟩ := hco p q
  have hend : ∀ (t : ℝ) (j : Fin m), t ∈ Icc (0 : ℝ) 1 →
      (∀ z ∈ ball (0 : ℂ) 1, h t z = ((c j).symm z : S)) →
      Complex.localSign (fun z => χ j ((c j).symm z : S)) 0 =
        Complex.localSign (chartAt ℂ (h t 0) ∘ h t) 0 := fun t j ht he => by
    have hct : ContinuousOn (h t) (ball 0 1) :=
      hc.comp (continuousOn_const.prodMk continuousOn_id) fun z hz => ⟨ht, hz⟩
    have h0 := he 0 (mem_ball_self one_pos)
    rw [localSign_chart_eq one_pos hct (hprop t ht).1 (hχ j) (isPositive_chartAt _)
      (h0 ▸ hmem j) (mem_chart_source ℂ _)]
    refine Complex.localSign_congr ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    simp [he z hz]
  rw [hend 0 p (left_mem_Icc.2 zero_le_one) fun z hz => (h01 z hz).1,
    hend 1 q (right_mem_Icc.2 zero_le_one) fun z hz => (h01 z hz).2]
  exact (localSign_eq_of_homotopy hc fun t ht => (hprop t ht).1).symm

end FloerAnalysis.CodeOrientation
