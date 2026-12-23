/-
An angular field at the ends of a model.
-/
import Canon.Lemmas.BorderedFloer.Strips.Index.AngularBoundary
import Canon.Lemmas.BorderedFloer.Strips.Index.EdgeLift

/-!
# The change of the field across an end

At an end the centre of a model is a crossing and the chart of the surface is flat there, so the
value of an angular field is a fixed vector in the frame, which turns by a quarter, read in the
complex structure of the end.  Its argument changes across the end by a half turn times the turn of
the field at the crossing, less the angle from the real line to it on the left, plus that on the
right.

## Main results

* `BorderedFloer.Strips.Index.exists_frameLift`: the argument of a vector in the frame.
* `BorderedFloer.Strips.IsAngularField.turnTerm_flat`: the turn in a flat chart at a crossing.
* `BorderedFloer.Strips.CurveModel.exists_topPunctures`,
  `BorderedFloer.Strips.CurveModel.exists_botPunctures`: the punctures of the ends.
* `BorderedFloer.Strips.CurveModel.exists_endAngle`: the change across an end.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter HeegaardFloer FloerAnalysis StripCover BorderedFloer.DomainFiniteness
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips

namespace Index

/-- The coordinate keeps the side of the real line. -/
theorem im_lineCoordMap (p z : ℂ) : (lineCoordMap p z).im = z.im / p.im := by
  simp [lineCoordMap, Complex.mul_im, Complex.div_im, Complex.normSq_ofReal]
  ring_nf

/-- A vector and its coordinate are never opposite. -/
theorem lineCoordMap_div_mem_slitPlane {p z : ℂ} (hp : 0 < p.im) (hz : z ≠ 0) :
    lineCoordMap p z / z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra! h
  obtain ⟨r, hr⟩ : ∃ r : ℝ, lineCoordMap p z / z = r := ⟨_, Complex.ext rfl h.2⟩
  have hr0 : r ≤ 0 := by simpa [hr] using h.1
  have he : lineCoordMap p z = r * z := by rw [← hr, div_mul_cancel₀ _ hz]
  have him := congrArg Complex.im he
  rw [im_lineCoordMap, Complex.im_ofReal_mul, div_eq_iff hp.ne'] at him
  have hzi : z.im = 0 := by
    have : z.im * (1 - r * p.im) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by nlinarith)
  have hzr : z.re = r * z.re := by
    have := congrArg Complex.re he
    simpa [lineCoordMap, hzi] using this
  have : z.re = 0 := by
    have : z.re * (1 - r) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  exact hz (Complex.ext this hzi)

/-- Between vectors on one side of the real line the argument of the quotient is the difference
of the angles from the line. -/
theorem arg_div_eq_lineAngle_sub {z w : ℂ} (h : 0 < z.im * w.im) :
    (w / z).arg = lineAngle 1 w - lineAngle 1 z := by
  have key : ∀ {z w : ℂ}, 0 < z.im → 0 < w.im → (w / z).arg = w.arg - z.arg := fun {z w} hz hw => by
    have hz0 : z ≠ 0 := fun e => by simp [e] at hz
    have hw0 : w ≠ 0 := fun e => by simp [e] at hw
    have h1 := Complex.arg_lt_pi_iff.2 (Or.inr hz.ne')
    have h2 := Complex.arg_lt_pi_iff.2 (Or.inr hw.ne')
    have h3 := Complex.arg_nonneg_iff.2 hz.le
    have h4 := Complex.arg_nonneg_iff.2 hw.le
    have he : w / z = ((‖w‖ / ‖z‖ : ℝ) : ℂ) *
      Complex.exp (((w.arg - z.arg : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w, ← Complex.norm_mul_exp_arg_mul_I z]
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_div, mul_div_mul_comm]
    rw [he, Complex.arg_real_mul _ (div_pos (norm_pos_iff.2 hw0) (norm_pos_iff.2 hz0)),
      Complex.arg_exp_mul_I, (toIocMod_eq_self _).2 ⟨by linarith, by linarith⟩]
  simp only [lineAngle, div_one]
  rcases lt_or_gt_of_ne (show z.im ≠ 0 from fun e => by simp [e] at h) with hz | hz
  · have hw : w.im < 0 := by nlinarith
    rw [if_neg (not_lt.2 hz.le), if_neg (not_lt.2 hw.le), ← neg_div_neg_eq w z]
    exact key (by simpa using hz) (by simpa using hw)
  · have hw : 0 < w.im := by nlinarith
    rw [if_pos hz, if_pos hw]
    exact key hz hw

/-- A quarter turn back moves the angle from the real line. -/
theorem lineAngle_quarter {c : ℂ} (hre : c.re ≠ 0) (him : c.im ≠ 0) :
    π / 2 + lineAngle 1 (-Complex.I * c) - lineAngle 1 c = if 0 < c.re * c.im then π else 0 := by
  have hc : c ≠ 0 := fun e => hre (by simp [e])
  have hquo : -Complex.I * c / c = -Complex.I := mul_div_cancel_right₀ _ hc
  have h := FloerAnalysis.Index.lineAngle_add_lineAngle_sub (v := 1) (a := c) (b := -Complex.I * c)
    (by simpa using him) (by simpa using hre) (by rw [hquo]; simp)
  have hI : lineAngle c (-Complex.I * c) = π / 2 := by
    rw [lineAngle, hquo, if_neg (by simp), neg_neg, Complex.arg_I]
  have hn : 0 < c.re * c.re + c.im * c.im := add_pos (mul_self_pos.2 hre) (mul_self_pos.2 him)
  rw [hI, if_congr (Q := c.re * c.im < 0) ?_ rfl rfl] at h
  · rcases (mul_ne_zero hre him).lt_or_gt with hs | hs
    · rw [if_pos hs] at h; rw [if_neg hs.not_gt]; linarith
    · rw [if_neg hs.not_gt] at h; rw [if_pos hs]; linarith
  · simp [Complex.mul_im]
    rw [show (-(c.im * c.im) + -(c.re * c.re)) * c.im * c.re =
      -((c.re * c.re + c.im * c.im) * (c.re * c.im)) by ring, neg_pos]
    exact ⟨fun hlt => neg_of_mul_neg_right hlt hn.le, fun hlt => mul_neg_of_pos_of_neg hn hlt⟩

/-- **The argument of a vector in the frame.**  The coordinate of a fixed vector, off both axes, in
the turning frame has over the unit interval an argument with the change described. -/
theorem exists_frameLift {p : ℝ → ℂ} (hp : ContinuousOn p (Icc 0 1))
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (p s).im) {c : ℂ} (hre : c.re ≠ 0) (him : c.im ≠ 0) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, lineCoordMap (p s) ((frame s)⁻¹ * c) = Complex.exp (L s)) ∧
      (L 1).im - (L 0).im = (if 0 < c.re * c.im then π else 0) -
        lineAngle 1 (lineCoordMap (p 0) ((frame 0)⁻¹ * c)) +
        lineAngle 1 (lineCoordMap (p 1) ((frame 1)⁻¹ * c)) := by
  have hc : c ≠ 0 := fun e => hre (by simp [e])
  set z : ℝ → ℂ := fun s => (frame s)⁻¹ * c
  set W : ℝ → ℂ := fun s => lineCoordMap (p s) (z s)
  have hz : ∀ s, z s ≠ 0 := fun s => mul_ne_zero (inv_ne_zero (frame_ne_zero s)) hc
  have hzc : Continuous z := (contDiff_frame.continuous.inv₀ frame_ne_zero).mul continuous_const
  have hslit : ∀ s ∈ Icc (0 : ℝ) 1, W s / z s ∈ Complex.slitPlane := fun s hs =>
    lineCoordMap_div_mem_slitPlane (hpos s hs) (hz s)
  have hWc : ContinuousOn W (Icc 0 1) :=
    ((continuousOn_lineCoordMap.comp hp fun s hs => (hpos s hs).ne').clm_apply hzc.continuousOn)
  refine ⟨fun s => Complex.log (W s / z s) + (Complex.log c -
      (((π / 2 * (1 - s) : ℝ) : ℂ) * Complex.I)),
    ((hWc.div hzc.continuousOn fun s _ => hz s).clog hslit).add (by fun_prop), fun s hs => ?_, ?_⟩
  · rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hslit s hs)), Complex.exp_sub,
      Complex.exp_log hc]
    show W s = W s / z s * (c / frame s)
    rw [show c / frame s = z s by simp [z, div_eq_inv_mul], div_mul_cancel₀ _ (hz s)]
  · have hside : ∀ s ∈ Icc (0 : ℝ) 1, (z s).im ≠ 0 →
        0 < (z s).im * (W s).im := fun s hs h0 => by
      simp only [W, im_lineCoordMap]
      rw [mul_div_assoc']
      exact div_pos (mul_self_pos.2 h0) (hpos s hs)
    have h0z : z 0 = -Complex.I * c := by simp [z, frame_zero]
    have h1z : z 1 = c := by simp [z, frame_one]
    have h0 := arg_div_eq_lineAngle_sub (hside 0 (left_mem_Icc.2 zero_le_one)
      (by rw [h0z]; simpa [Complex.mul_im] using hre))
    have h1 := arg_div_eq_lineAngle_sub (hside 1 (right_mem_Icc.2 zero_le_one)
      (by rw [h1z]; exact him))
    simp only [Complex.add_im, Complex.sub_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, h0, h1,
        sub_self, sub_zero]
    rw [h0z, h1z]
    show _ = (if 0 < c.re * c.im then π else 0) - lineAngle 1 (W 0) + lineAngle 1 (W 1)
    linarith [lineAngle_quarter hre him]

end Index

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {F : H.Surface → ℂ}

/-- **The turn in a flat chart at a crossing.**  The component of the field lies off both axes, and
it is in the first or third quarter exactly if the turn is one. -/
theorem IsAngularField.turnTerm_flat (hF : IsAngularField H F)
    {r : OpenPartialHomeomorph H.Surface ℂ} (hr : IsFlatChart H r)
    (hor : ∀ q ∈ r.source, 0 < CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) r q)) {a : H.Surface}
    (ha : a ∈ r.source) (hα : a ∈ H.alphaSet) (hβ : a ∈ H.betaSet) :
    let c := fderiv ℝ (r ∘ (chartAt ℂ a).symm) (chartAt ℂ a a) (F a)
    c.re ≠ 0 ∧ c.im ≠ 0 ∧ Adjunction.turnTerm H F a = if 0 < c.re * c.im then 1 else 0 := by
  intro c
  have hne : a ≠ H.puncture := fun e => hr.puncture_notMem (e ▸ ha)
  obtain ⟨i, s, hs, hxa, hla⟩ := hF.exists_alpha_velocity hα hne
  obtain ⟨j, t, ht, hxb, hlb⟩ := hF.exists_beta_velocity hβ
  set L := fderiv ℝ (r ∘ (chartAt ℂ a).symm) (chartAt ℂ a a)
  set va := velocity (alphaCurve H i) s
  set vb := velocity (H.beta j) t
  have hia : (L va).im = 0 := hla r hr ha
  have hib : (L vb).re = 0 := hlb r hr ha
  have hdet : 0 < (conj (L 1) * L Complex.I).im := by
    have h := hor a ha
    have hm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) r a :=
      (hr.smooth.contMDiffAt (r.open_source.mem_nhds ha)).mdifferentiableAt (by simp)
    rw [hm.mfderiv] at h
    simp only [writtenInExtChartAt, extChartAt, mfld_simps, chartAt_self_eq,
      fderivWithin_univ] at h
    simp only [CPT.planeDet] at h
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    simp only [L]
    linarith
  have key : ∀ x y : ℂ,
      (conj (L x) * L y).im = (conj (L 1) * L Complex.I).im * (conj x * y).im := fun x y => by
    have hx : ∀ x : ℂ, L x = (x.re : ℂ) * L 1 + (x.im : ℂ) * L Complex.I := fun x => by
      conv_lhs => rw [← Complex.re_add_im x]
      rw [show (x.re : ℂ) + x.im * Complex.I = x.re • (1 : ℂ) + x.im • Complex.I by
        simp [Complex.real_smul], map_add, map_smul, map_smul]
      simp [Complex.real_smul]
    rw [hx x, hx y]
    simp [Complex.mul_im]
    ring
  set D := (conj (L 1) * L Complex.I).im
  have hFa : (conj (F a) * va).im ≠ 0 := fun e => hxa (by simp [Complex.mul_im] at e ⊢; linarith)
  have hFb : (conj (F a) * vb).im ≠ 0 := fun e => hxb (by simp [Complex.mul_im] at e ⊢; linarith)
  have h1 : -c.im * (L va).re = D * (conj (F a) * va).im := by
    rw [← key]
    simp [c, L, Complex.mul_im, hia]
  have h2 : c.re * (L vb).im = D * (conj (F a) * vb).im := by
    rw [← key]
    simp [c, L, Complex.mul_im, hib]
  have h3 : (L va).re * (L vb).im = D * (conj va * vb).im := by
    rw [← key]
    simp [Complex.mul_im, hia, hib]
  have hA : (L va).re ≠ 0 := fun e => by
    rw [e, mul_zero] at h1; exact mul_ne_zero hdet.ne' hFa h1.symm
  have hB : (L vb).im ≠ 0 := fun e => by
    rw [e, mul_zero] at h2; exact mul_ne_zero hdet.ne' hFb h2.symm
  refine ⟨fun e => ?_, fun e => ?_, ?_⟩
  · rw [e, zero_mul] at h2; exact mul_ne_zero hdet.ne' hFb h2.symm
  · rw [e, neg_zero, zero_mul] at h1; exact mul_ne_zero hdet.ne' hFa h1.symm
  rw [Adjunction.turnTerm_eq F hne hs ht]
  refine if_congr ?_ rfl rfl
  have hprod : D ^ 3 * ((conj va * vb).im * (conj (F a) * va).im * (conj (F a) * vb).im) =
      -((L va).re * (L vb).im) ^ 2 * (c.re * c.im) := by
    calc _ = D * (conj va * vb).im * (D * (conj (F a) * va).im) * (D * (conj (F a) * vb).im) := by
          ring
      _ = (L va).re * (L vb).im * (-c.im * (L va).re) * (c.re * (L vb).im) := by rw [h1, h2, h3]
      _ = _ := by ring
  have hsq : 0 < ((L va).re * (L vb).im) ^ 2 := by positivity
  have hD : 0 < D ^ 3 := pow_pos hdet 3
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra! h'
    nlinarith [mul_neg_of_pos_of_neg hD h]
  · by_contra! h'
    nlinarith [mul_nonneg hD.le h', mul_pos hsq h]

namespace CurveModel

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {ϑ : X → ℝ}

/-- **The change across an end.**  Where along the whole interval the centre is one crossing and the
structure does not depend on the height, neither does the value, and its argument changes by one
amount, which with the angles from the real line on the two sides makes half a turn times the turn
of the field. -/
theorem exists_endAngle (hF : IsAngularField H F)
    (hϑ0 : ∀ q, M.centre q ∉ H.endChart.source → ϑ q = 0) {i : Fin M.cover.size}
    (hi : Disjoint (M.cover.nbhd i) E) {a : H.Surface} (hα : a ∈ H.alphaSet) (hβ : a ∈ H.betaSet)
    {A : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ A)
    (hA : ∀ t ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, equivRealProdCLM.symm (s, t) ∈ (M.cover.chart i).target ∧
      M.centre ((M.cover.chart i).invFun (equivRealProdCLM.symm (s, t))) = a ∧
      M.rawLead i (s, t) (M.base, 0) = M.rawLead i (s, t₀) (M.base, 0)) :
    ∃ r : ℝ, (∀ t ∈ A, (∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1,
        M.fieldValue F ϑ i (equivRealProdCLM.symm (s, t)) = Complex.exp (L s)) ∧
        (L 1).im - (L 0).im = r) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, M.fieldValue F 0 i (equivRealProdCLM.symm (s, t)) =
          M.fieldValue F 0 i (equivRealProdCLM.symm (s, t₀))) ∧
      r + lineAngle 1 (M.fieldValue F 0 i (equivRealProdCLM.symm (0, t₀))) -
          lineAngle 1 (M.fieldValue F 0 i (equivRealProdCLM.symm (1, t₀))) =
        π * Adjunction.turnTerm H F a := by
  have hnot : a ∉ H.endChart.source := by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hβ
    exact disjoint_left.1 (H.circle_spec.1 j).2 hj
  have hne : a ≠ H.puncture := fun e => hnot (e ▸ H.endChart_spec.1)
  have ha : a ∈ (M.cover.readingChart i).source := by
    obtain ⟨h1, h2, -⟩ := hA t₀ ht₀ 0 (left_mem_Icc.2 zero_le_one)
    exact h2 ▸ (centre_mem ((M.cover.chart i).map_target' h1)).1
  obtain ⟨hre, him, hturn⟩ := hF.turnTerm_flat (M.cover.isFlatChart_readingChart hi)
    (M.cover.oriented_readingChart hi) ha hα hβ
  set c := fderiv ℝ (M.cover.readingChart i ∘ (chartAt ℂ a).symm) (chartAt ℂ a a) (F a)
  set p : ℝ → ℂ := fun s => M.rawLead i (s, t₀) (M.base, 0) (fun _ => 1) 0
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (s, t₀) ∈ HeegaardFloer.strip ∩ chartPart (M.cover.chart i) :=
    fun s hs => (M.preimage_target i).subset (hA t₀ ht₀ s hs).1
  have hpc : ContinuousOn p (Icc 0 1) :=
    (continuous_apply 0).comp_continuousOn ((((M.contDiffOn_rawLead_base i).continuousOn).comp
      (Continuous.continuousOn (by fun_prop)) hmem).clm_apply continuousOn_const)
  obtain ⟨L, hL, hLe, hLr⟩ := Index.exists_frameLift hpc
    (fun s hs => (M.rawLead_facts (hmem s hs) (Metric.mem_ball_self M.radius_pos)).2) hre him
  have hval : ∀ η : X → ℝ, (∀ q, M.centre q ∉ H.endChart.source → η q = 0) → ∀ t ∈ A,
      ∀ s ∈ Icc (0 : ℝ) 1, M.fieldValue F η i (equivRealProdCLM.symm (s, t)) =
        Index.lineCoordMap (p s) ((frame s)⁻¹ * c) := fun η hη t ht s hs => by
    obtain ⟨h1, h2, h3⟩ := hA t ht s hs
    set q := (M.cover.chart i).invFun (equivRealProdCLM.symm (s, t))
    have hqE : q ∉ E := fun e => hne (by rw [← h2, (M.isCentre.eq_puncture_iff q).2 e])
    rw [fieldValue, if_neg hqE, hη q (h2.symm ▸ hnot), Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_mul, ContinuousLinearEquiv.apply_symm_apply, h3,
      Index.lineCoord_eq_lineCoordMap, fieldVector, SourceCover.readingFactor, if_pos hi]
    rw [show ((M.cover.chart i).toFun q).re = s by
      rw [(M.cover.chart i).right_inv' h1]; simp [Complex.equivRealProdCLM_symm_apply]]
    rw [show M.centre q = a from h2]
    simp [p, c, scalarEquiv_symm_apply]
  refine ⟨(L 1).im - (L 0).im, fun t ht => ⟨⟨L, hL, fun s hs => ?_, rfl⟩, fun s hs => ?_⟩, ?_⟩
  · rw [hval ϑ hϑ0 t ht s hs, hLe s hs]
  · rw [hval 0 (fun _ _ => rfl) t ht s hs, hval 0 (fun _ _ => rfl) t₀ ht₀ s hs]
  · rw [hval 0 (fun _ _ => rfl) t₀ ht₀ 0 (left_mem_Icc.2 zero_le_one),
      hval 0 (fun _ _ => rfl) t₀ ht₀ 1 (right_mem_Icc.2 zero_le_one), hLr, hturn]
    split_ifs <;> push_cast <;> ring

variable [BorderedRiemannSurface X] {g : ℕ}
  {S S' : Linear.GluingSystem (Fin M.cover.size) 1} {B : Index.BranchedSystem X g S S'}
  (hproj : B.proj = v) (hbot : B.bot = Pm) (htop : B.top = Pp)
  (hpsi : B.psi = fun i => ⇑(M.cover.psi i)) (hg : Pm.ncard = g)
include hproj hbot htop hpsi hg

/-- **The punctures of the upper ends.**  Each end chart reaches one, different ones for different
ends, and high up the centre is the value of the curve there. -/
theorem exists_topPunctures [CompactSpace X] :
    ∃ σ : Fin g → X, BijOn σ univ Pp ∧ ∀ j, σ j ∈ M.cover.nbhd (B.endTop j) ∧
      ∀ᶠ T in atTop, ∀ w ∈ closedStrip, T ≤ w.im →
        M.centre ((M.cover.chart (B.endTop j)).invFun w) = u (σ j) := by
  have hv : IsStripMap v Pm Pp := by
    have := B.isStripMap
    rwa [hproj, hbot, htop] at this
  obtain ⟨T, hT⟩ := ((M.cover.eventually_end_covers hv).and ((eventually_all.2 fun i =>
    show ∀ᶠ T in atTop, ∀ p ∈ Pp ∩ M.cover.nbhd i, ∀ w ∈ closedStrip, T ≤ w.im →
        M.cover.psi i ((M.cover.chart i).invFun w) = 1 by
      by_cases hi : (Pp ∩ M.cover.nbhd i).Nonempty
      · obtain ⟨p, hp, hpi⟩ := hi
        exact (M.cover.eventually_end_top hv hp hpi).mono fun T h _ _ w hw hwT => (h w hw hwT).2.1
      · exact .of_forall fun T p hp =>
          absurd ⟨p, hp⟩ hi).and (eventually_ge_atTop B.height))).exists
  obtain ⟨hcov, hone, hTB⟩ := hT
  have hw : (T * Complex.I : ℂ) ∈ closedStrip := by simp [closedStrip]
  have hwim : T ≤ (T * Complex.I : ℂ).im := by simp
  have hex : ∀ j, ∃ p ∈ Pp, p ∈ M.cover.nbhd (B.endTop j) := fun j => by
    obtain ⟨h1, -, h3⟩ := B.end_top j (T * Complex.I) hw (hTB.trans hwim)
    set q := (B.chart (B.endTop j)).invFun (T * Complex.I)
    have hq : q ∉ Pm ∪ Pp := by
      have := disjoint_left.1 (B.disjoint_punctures _) ((B.chart _).map_target' h1)
      rwa [hbot, htop] at this
    have hvq : v q = T * Complex.I := by
      rw [← hproj, ← B.proj_eq _ (B.end_unbranched j).1 ((B.chart _).map_target' h1)]
      exact (B.chart _).right_inv' h1
    obtain ⟨i, ⟨p, hp, hpi⟩, hqi⟩ := (hcov q hq).1 (by rw [hvq]; exact hwim)
    refine ⟨p, hp, ?_⟩
    suffices i = B.endTop j from this ▸ hpi
    by_contra hne
    have hco : (M.cover.chart i).invFun (T * Complex.I) = q := by
      rw [← hvq, ← M.cover.coord_eq i ⟨p, hpi, hv.subset_boundary (.inr hp)⟩ hqi]
      exact (M.cover.chart i).left_inv' hqi
    have h0 : B.psi i q = 0 := image_eq_zero_of_notMem_tsupport fun h => h3 i hne (Or.inl h)
    have h0' : M.cover.psi i q = 0 := by rw [← h0, hpsi]
    have hq1 := hone i p ⟨hp, hpi⟩ _ hw hwim
    rw [hco, h0'] at hq1
    exact zero_ne_one hq1
  choose σ hσ hσn using hex
  have hinj : Function.Injective σ := fun a b hab => B.end_injective.1
    (M.cover.puncture_unique _ (.inl (.inr (hσ a))) _ _ (hσn a) (hab ▸ hσn b))
  obtain ⟨d, hdm, hdp, -⟩ := hv.exists_degree
  refine ⟨σ, ⟨fun j _ => hσ j, hinj.injOn, ?_⟩, fun j => ⟨hσn j, ?_⟩⟩
  · rw [SurjOn, image_univ, Set.eq_of_subset_of_ncard_le (range_subset_iff.2 hσ) (by
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin,
        hdp, ← hdm, hg]) (hv.finite.subset subset_union_right)]
  · obtain ⟨R, hR⟩ := exists_high_top hv (hσ j) (M.cover.chart (B.endTop j))
      (M.cover.insert_source_mem_nhds (.inr (hσ j)) (hσn j))
      (M.cover.coord_eq _ ⟨σ j, hσn j, hv.subset_boundary (.inr (hσ j))⟩)
      (M.isCentre.eventually_const (σ j) (.inr (hσ j)))
    filter_upwards [eventually_gt_atTop R] with T hT w hw hwT using
      (hR w hw (hT.trans_le hwT)).2

/-- So at the lower ends. -/
theorem exists_botPunctures [CompactSpace X] :
    ∃ σ : Fin g → X, BijOn σ univ Pm ∧ ∀ j, σ j ∈ M.cover.nbhd (B.endBot j) ∧
      ∀ᶠ T in atTop, ∀ w ∈ closedStrip, w.im ≤ -T →
        M.centre ((M.cover.chart (B.endBot j)).invFun w) = u (σ j) := by
  have hv : IsStripMap v Pm Pp := by
    have := B.isStripMap
    rwa [hproj, hbot, htop] at this
  obtain ⟨T, hT⟩ := ((M.cover.eventually_end_covers hv).and ((eventually_all.2 fun i =>
    show ∀ᶠ T in atTop, ∀ p ∈ Pm ∩ M.cover.nbhd i, ∀ w ∈ closedStrip, w.im ≤ -T →
        M.cover.psi i ((M.cover.chart i).invFun w) = 1 by
      by_cases hi : (Pm ∩ M.cover.nbhd i).Nonempty
      · obtain ⟨p, hp, hpi⟩ := hi
        exact (M.cover.eventually_end_bot hv hp hpi).mono fun T h _ _ w hw hwT => (h w hw hwT).2.1
      · exact .of_forall fun T p hp =>
          absurd ⟨p, hp⟩ hi).and (eventually_ge_atTop B.height))).exists
  obtain ⟨hcov, hone, hTB⟩ := hT
  set w₀ : ℂ := ((-T : ℝ) : ℂ) * Complex.I
  have hw : w₀ ∈ closedStrip := by simp [w₀, closedStrip]
  have hwim : w₀.im ≤ -T := by simp [w₀]
  have hex : ∀ j, ∃ p ∈ Pm, p ∈ M.cover.nbhd (B.endBot j) := fun j => by
    obtain ⟨h1, -, h3⟩ := B.end_bot j w₀ hw (by linarith)
    set q := (B.chart (B.endBot j)).invFun w₀
    have hq : q ∉ Pm ∪ Pp := by
      have := disjoint_left.1 (B.disjoint_punctures _) ((B.chart _).map_target' h1)
      rwa [hbot, htop] at this
    have hvq : v q = w₀ := by
      rw [← hproj, ← B.proj_eq _ (B.end_unbranched j).2 ((B.chart _).map_target' h1)]
      exact (B.chart _).right_inv' h1
    obtain ⟨i, ⟨p, hp, hpi⟩, hqi⟩ := (hcov q hq).2 (by rw [hvq]; exact hwim)
    refine ⟨p, hp, ?_⟩
    suffices i = B.endBot j from this ▸ hpi
    by_contra hne
    have hco : (M.cover.chart i).invFun w₀ = q := by
      rw [← hvq, ← M.cover.coord_eq i ⟨p, hpi, hv.subset_boundary (.inl hp)⟩ hqi]
      exact (M.cover.chart i).left_inv' hqi
    have h0 : B.psi i q = 0 := image_eq_zero_of_notMem_tsupport fun h => h3 i hne (Or.inl h)
    have h0' : M.cover.psi i q = 0 := by rw [← h0, hpsi]
    have hq1 := hone i p ⟨hp, hpi⟩ _ hw hwim
    rw [hco, h0'] at hq1
    exact zero_ne_one hq1
  choose σ hσ hσn using hex
  have hinj : Function.Injective σ := fun a b hab => B.end_injective.2
    (M.cover.puncture_unique _ (.inl (.inl (hσ a))) _ _ (hσn a) (hab ▸ hσn b))
  refine ⟨σ, ⟨fun j _ => hσ j, hinj.injOn, ?_⟩, fun j => ⟨hσn j, ?_⟩⟩
  · rw [SurjOn, image_univ, Set.eq_of_subset_of_ncard_le (range_subset_iff.2 hσ) (by
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin, hg])
      (hv.finite.subset subset_union_left)]
  · obtain ⟨R, hR⟩ := exists_high_bot hv (hσ j) (M.cover.chart (B.endBot j))
      (M.cover.insert_source_mem_nhds (.inl (hσ j)) (hσn j))
      (M.cover.coord_eq _ ⟨σ j, hσn j, hv.subset_boundary (.inl (hσ j))⟩)
      (M.isCentre.eventually_const (σ j) (.inl (hσ j)))
    filter_upwards [eventually_gt_atTop (-R)] with T hT w hw hwT using
      (hR w hw (by linarith)).2

end CurveModel

end BorderedFloer.Strips
