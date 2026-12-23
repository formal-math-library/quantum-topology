/-
The coordinates of the four ends of a family over rectangles with moved vertices.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartFrame
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCornerPaths
import Canon.Lemmas.FloerAnalysis.TRI.RectangleMovedEnds
import Canon.Lemmas.FloerAnalysis.TRI.StripEndFields

/-!
# The ends of a family over rectangles at a fixed height

In each of the four ends of the strip of a rectangle of height `h`, in its coordinate, a family
with moved coordinates is the path of the vertex at the abscissa plus a function of the abscissa
and `e^{πt}`, resp. `e^{-πt}`, smooth up to zero and zero there.  So the four coordinates are ends
in the sense of `IsStripEnd`, and a chart family along the rectangle is static in them.

## Main results

* `FloerAnalysis.IsStripEnd.of_deep`: an end whose angle is a smooth function of the abscissa and
  an exponential.
* `FloerAnalysis.exists_rectangleEnd_main`, `FloerAnalysis.exists_rectangleEnd_corner`: the four
  ends.
* `FloerAnalysis.IsRectangleChart.isStaticChart`: a chart family is static in them.
-/

open Complex Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

/-! ### An angle asymptotic to the abscissa -/

/-- A smooth function of the abscissa and `e^{ct}` that is zero for `e^{ct} = 0` tends to zero with
its derivative where `e^{ct}` tends to zero. -/
theorem tendsto_comp_exp {F : ℝ × ℝ → ℝ} {c s : ℝ} {l : Filter ℝ}
    (hl : Tendsto (fun t => Real.exp (c * t)) l (𝓝 0))
    (hF : ContDiffAt ℝ ∞ F (s, 0)) (h0 : ∀ a, F (a, 0) = 0) :
    Tendsto (fun w : ℝ × ℝ => F (w.1, Real.exp (c * w.2))) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0) ∧
      Tendsto (fderivWithin ℝ (fun w : ℝ × ℝ => F (w.1, Real.exp (c * w.2))) strip)
        ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0) := by
  set L := (𝓝[Icc (0 : ℝ) 1] s) ×ˢ l
  set q : ℝ × ℝ → ℝ × ℝ := fun w => (w.1, Real.exp (c * w.2))
  have hq : Tendsto q L (𝓝 (s, 0)) :=
    (tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk_nhds (hl.comp tendsto_snd)
  refine ⟨by simpa [h0 s, Function.comp_def] using hF.continuousAt.tendsto.comp hq, ?_⟩
  have hF1 : ContDiffAt ℝ 1 F (s, 0) := hF.of_le (by exact_mod_cast le_top)
  obtain ⟨u, hu, hFu⟩ := hF1.contDiffOn le_rfl (by simp)
  obtain ⟨v, hvu, hv, hsv⟩ := _root_.mem_nhds_iff.1 hu
  set A : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun w => (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((Real.exp (c * w.2) * c) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hA : Tendsto A L (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0)) := by
    refine Gauge.tendsto_clm_prod tendsto_const_nhds ?_
    simpa using ((hl.comp tendsto_snd).mul_const c).smul_const
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (f := fun w : ℝ × ℝ => Real.exp (c * w.2) * c)
  have hD : Tendsto (fun w => fderiv ℝ F (q w)) L (𝓝 (fderiv ℝ F (s, 0))) :=
    (((hFu.mono hvu).continuousOn_fderiv_of_isOpen hv le_rfl).continuousAt
      (hv.mem_nhds hsv)).tendsto.comp hq
  have hval : (fderiv ℝ F (s, 0)).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0) = 0 := by
    have h1 : HasDerivAt (fun a : ℝ => F (a, 0)) (fderiv ℝ F (s, 0) (1, 0)) s :=
      (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun a : ℝ => (a, (0 : ℝ))) s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s 0))
    simp only [h0] at h1
    have h2 := h1.unique (hasDerivAt_const s 0)
    refine ContinuousLinearMap.ext fun e => ?_
    have he : ((e.1, 0) : ℝ × ℝ) = e.1 • ((1 : ℝ), (0 : ℝ)) := by simp
    show fderiv ℝ F (s, 0) (e.1, 0) = 0
    rw [he, map_smul, h2, smul_zero]
  rw [← hval]
  have hc : Continuous fun p : (ℝ × ℝ →L[ℝ] ℝ) × (ℝ × ℝ →L[ℝ] ℝ × ℝ) => p.1.comp p.2 :=
    continuous_fst.clm_comp continuous_snd
  refine ((hc.tendsto _).comp (hD.prodMk_nhds hA)).congr' ?_
  filter_upwards [hq.eventually (hv.mem_nhds hsv),
    (eventually_mem_nhdsWithin (a := s) (s := Icc (0 : ℝ) 1)).prod_inl l] with w hw hw1
  have hd : HasFDerivAt q (A w) w := by
    refine hasFDerivAt_fst.prodMk ((((hasFDerivAt_snd).const_mul c).exp).congr_fderiv ?_)
    refine ContinuousLinearMap.ext fun e => ?_
    simp [mul_assoc]
  have hFd : DifferentiableAt ℝ F (q w) :=
    ((hFu.mono hvu).differentiableOn (by simp)).differentiableAt (hv.mem_nhds hw)
  exact ((hFd.hasFDerivAt.comp w hd).hasFDerivWithinAt.fderivWithin
    (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) w ⟨hw1, trivial⟩)).symm

/-- **An end with a deep angle:** the angle is the abscissa plus a smooth function of it and
`e^{ct}` that is zero for `e^{ct} = 0`. -/
theorem IsStripEnd.of_deep {α : Type*} {Dom : Set (ℝ × ℝ)} {J : ℝ × ℝ → α} {Je : ℝ → α}
    {l : Filter ℝ} {U : Set ℝ} {W : ℝ × ℝ → ℝ × ℝ} {κ : ℝ × ℝ → ℂ} {F : ℝ × ℝ → ℝ} {c : ℝ}
    (hsub : Dom ⊆ triangleStrip) (hnhds : ∀ p ∈ Dom, Dom ∈ 𝓝[triangleStrip] p) (hU : IsOpen U)
    (hUl : U ∈ l)
    (hpt : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U,
      W w ∈ Dom ∧ (w.1 = 0 ∨ w.1 = 1 → (W w).1 = 0 ∨ (W w).1 = 1))
    (hW : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, HasFDerivAt W (planeMul (κ w)) w ∧ κ w ≠ 0)
    (hWs : ContDiffOn ℝ ∞ W (Icc (0 : ℝ) 1 ×ˢ U) ∧ ContDiffOn ℝ ∞ κ (Icc (0 : ℝ) 1 ×ˢ U))
    (hl : Tendsto (fun t => Real.exp (c * t)) l (𝓝 0))
    (hF : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, ContDiffAt ℝ ∞ F (w.1, Real.exp (c * w.2)))
    (hF0 : ∀ a, F (a, 0) = 0) (hFs : ∀ a ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ F (a, 0))
    (hJ : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, J (W w) = Je (w.1 + F (w.1, Real.exp (c * w.2))) ∧
      w.1 + F (w.1, Real.exp (c * w.2)) ∈ Icc (0 : ℝ) 1) :
    IsStripEnd Dom J Je l U W κ fun w => w.1 + F (w.1, Real.exp (c * w.2)) where
  subset_strip := hsub
  mem_nhdsWithin := hnhds
  isOpen := hU
  mem := hUl
  point := hpt
  hasFDerivAt := hW
  contDiffOn := hWs
  family := hJ
  differentiable w hw := by
    simp only [add_sub_cancel_left]
    exact (((hF w hw).differentiableAt (by simp)).comp w
      (differentiableAt_fst.prodMk (differentiableAt_snd.const_mul c).exp)).differentiableWithinAt
  tendsto s hs := by
    simp only [add_sub_cancel_left]
    exact tendsto_comp_exp hl (hFs s hs) hF0

/-! ### The moved abscissas in the four ends -/

/-- Without a change the deep abscissa is the abscissa. -/
theorem deepAbscissa_zero (τ a : ℝ) : deepAbscissa τ a 0 = a := by
  simp [deepAbscissa, show (2 : ℂ) = ((2 : ℝ) : ℂ) by simp, arg_ofReal_of_nonneg zero_le_two,
    -ofReal_ofNat]

/-- Low in the strip the coordinate moved by `σ` is a deep abscissa. -/
theorem vertexCoordinate_trianglePoint_low {σ s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hw : |2 * σ + 1 - 1| * Real.exp (π * t) ≤ 1) :
    vertexCoordinate σ (trianglePoint (s, t)) = deepAbscissa (2 * σ + 1) s (Real.exp (π * t)) := by
  set w : ℂ := (s : ℂ) + t * I with hw_def
  have hre : w.re = s := by simp [hw_def]
  have him : w.im = t := by simp [hw_def]
  have hd : IsEndDeep σ w := by rw [IsEndDeep, him]; exact hw
  obtain ⟨hm, -⟩ := endTranslate_mem (hre ▸ hs) hd
  have heq : (endTranslate σ w).re = (cornerShift (2 * σ + 1) w).re := by
    simp only [endTranslate, add_re, mul_re, ofReal_re, I_re, ofReal_im, I_im]
    ring
  rw [show trianglePoint (s, t) = stripMap w from rfl, vertexCoordinate,
    halfPlanePoint_stripMap (exp_pi_I_mul_add_I_ne_zero (hre ▸ hs).1 (hre ▸ hs).2),
    ← cexp_endTranslate hd, arg_exp_pi_I_mul (lt_of_lt_of_le (by norm_num) hm.1) hm.2,
    mul_div_cancel_left₀ _ Real.pi_ne_zero, heq, ← deepAbscissa_eq, hre, him]

/-- Reflecting the strip reflects the disc. -/
theorem neg_trianglePoint {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    -trianglePoint (s, t) = trianglePoint (1 - s, -t) := by
  have hre : ((s : ℂ) + t * I).re ∈ Icc (0 : ℝ) 1 := by simpa using hs
  show -stripMap ((s : ℂ) + t * I) = stripMap (((1 - s : ℝ) : ℂ) + (-t : ℝ) * I)
  rw [← StripDisc.stripMap_one_sub (exp_pi_I_mul_add_I_ne_zero hre.1 hre.2)]
  congr 1
  push_cast
  ring

/-- The derivative of the inverse coordinate at the puncture of height `c`. -/
theorem hasFDerivAt_cornerInv_height (c : ℝ) {w : ℝ × ℝ} (ht : w.2 < 0) :
    HasFDerivAt (holoMap (cornerInv c))
      (planeMul (cornerDeriv c (equivRealProdCLM.symm (holoMap (cornerInv c) w)))⁻¹) w := by
  have e : cornerDeriv c (equivRealProdCLM.symm (holoMap (cornerInv c) w)) =
      cornerDeriv 0 (equivRealProdCLM.symm (holoMap (cornerInv 0) w)) := by
    rw [holoMap_cornerInv_eq c w, map_add]
    simp only [cornerDeriv, cornerExp, equivRealProdCLM_symm_apply]
    congr 1 <;> push_cast <;> ring_nf
  rw [e, funext (holoMap_cornerInv_eq c)]
  exact (hasFDerivAt_cornerInv_point ht).add_const _

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields S d} {h : ℝ}

/-- Points of the strip near a point of the line are sent near its image. -/
theorem exists_near_heightPoint {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    ∃ η > 0, ∀ p : ℝ × ℝ, ‖p + (0, -c)‖ < η → ‖trianglePoint p - (heightPoint c : ℂ)‖ < ε := by
  have hval : trianglePoint (0, c) = (heightPoint c : ℂ) := by
    rw [heightPoint_eq_stripShift, show ((0 : ℝ), c) = (0 : ℝ × ℝ) + (0, c) by simp,
      ← stripShift_trianglePoint c (x := (0 : ℝ × ℝ)) ⟨by simp, trivial⟩]
    simp [trianglePoint, stripMap_zero_eq]
  obtain ⟨η, hη, hc⟩ := Metric.continuousAt_iff.1
    (continuousAt_trianglePoint (q := (0, c)) (by simp)) ε hε
  refine ⟨η, hη, fun p hp => ?_⟩
  rw [← dist_eq_norm, ← hval]
  refine hc ?_
  rw [dist_eq_norm]
  simpa [Prod.ext_iff, sub_eq_add_neg] using hp

/-- The strip of the rectangle is relatively open in that without the origin. -/
theorem rectangleStrip_mem_nhdsWithin {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h) :
    rectangleStrip h ∈ 𝓝[triangleStrip] p := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    ((toFinite ({0, (0, h)} : Set (ℝ × ℝ))).isClosed.isOpen_compl.mem_nhds hp.2)] with y hy hy'
  exact ⟨hy.1, hy'⟩

/-- **The two ends of the strip** of a family over rectangles at the height `h`. -/
theorem exists_rectangleEnd_main (hh : 0 < h) (hJ : IsMovedRectangleFamily V g P σ J) (T : ℝ) :
    ∃ M, T ≤ M ∧ h + 1 ≤ M ∧
      (∃ θ, IsStripEnd (rectangleStrip h) (fun p => J (h, trianglePoint p)) (P 3) atTop (Ioi M)
        id (fun _ => 1) θ) ∧
      (∃ θ, IsStripEnd (rectangleStrip h) (fun p => J (h, trianglePoint p)) (P 0) atBot (Iio (-M))
        id (fun _ => 1) θ) ∧
      ∀ U : Set ℝ, U = Ioi M ∨ U = Iio (-M) → ∀ s : ℝ, ∀ t ∈ U, ∀ t' ∈ U,
        RectangleEndEquiv h T (s, t) (s, t') := by
  obtain ⟨ε, hε, hcor⟩ := hJ.corners h h hh
  obtain ⟨M₁, hM₁⟩ := exists_trianglePoint_near_ends hε
  set τ : Fin 4 → ℝ := fun k => 2 * σ k h + 1
  set M := |T| + |M₁| + |τ 0 - 1| + |τ 3 - 1| + h + 1 with hM
  have hbd : T ≤ M ∧ h + 1 ≤ M ∧ M₁ ≤ M ∧ |τ 0 - 1| ≤ M ∧ |τ 3 - 1| ≤ M := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [le_abs_self T, abs_nonneg T, le_abs_self M₁, abs_nonneg M₁,
        abs_nonneg (τ 0 - 1), abs_nonneg (τ 3 - 1)]
  obtain ⟨hT, hh1, hM₁', hτ0, hτ3⟩ := hbd
  have hdeep : ∀ b ≤ M, 0 ≤ b → ∀ t : ℝ, t < -M → b * Real.exp (π * t) ≤ 1 := by
    intro b hb hb0 t ht
    have h1 : b ≤ Real.exp (-(π * t)) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      nlinarith [Real.pi_gt_three]
    calc b * Real.exp (π * t) ≤ Real.exp (-(π * t)) * Real.exp (π * t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hmem : ∀ w : ℝ × ℝ, w.1 ∈ Icc (0 : ℝ) 1 → (M < w.2 ∨ w.2 < -M) → w ∈ rectangleStrip h :=
    fun w hw ht => mem_rectangleStrip.2 ⟨hw, fun _ => by
      rcases ht with ht | ht <;> constructor <;> intro e <;> linarith⟩
  have hdom : ∀ w : ℝ × ℝ, w ∈ rectangleStrip h → (h, trianglePoint w) ∈ rectangleDomain :=
    fun w hw => ⟨hh, stripMap_mem_of_mem_rectangleStrip hw⟩
  have hhI : h ∈ Icc h h := ⟨le_rfl, le_rfl⟩
  have hjs : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (1 : ℂ)) := contDiff_const
  refine ⟨M, hT, hh1, ⟨_, IsStripEnd.of_deep (c := -π)
      (F := fun q : ℝ × ℝ => 1 - deepAbscissa (τ 3) (1 - q.1) q.2 - q.1)
      (fun p hp => (mem_triangleStrip_of_rectangleStrip hp).1)
      (fun p hp => rectangleStrip_mem_nhdsWithin hp) isOpen_Ioi (Ioi_mem_atTop M)
      (fun w hw => ⟨hmem w hw.1 (Or.inl hw.2), fun e => e⟩)
      (fun w _ => ⟨IsTriangleEnd.hasFDerivAt_planeMul_one w, one_ne_zero⟩)
      ⟨contDiffOn_id, hjs.contDiffOn⟩ ?_ (fun w hw => ?_)
      (fun a => by simp [deepAbscissa_zero]) (fun a _ => ?_) fun w hw => ?_⟩,
    ⟨_, IsStripEnd.of_deep (c := π)
      (F := fun q : ℝ × ℝ => deepAbscissa (τ 0) q.1 q.2 - q.1)
      (fun p hp => (mem_triangleStrip_of_rectangleStrip hp).1)
      (fun p hp => rectangleStrip_mem_nhdsWithin hp) isOpen_Iio (Iio_mem_atBot _)
      (fun w hw => ⟨hmem w hw.1 (Or.inr hw.2), fun e => e⟩)
      (fun w _ => ⟨IsTriangleEnd.hasFDerivAt_planeMul_one w, one_ne_zero⟩)
      ⟨contDiffOn_id, hjs.contDiffOn⟩
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot Real.pi_pos)) (fun w hw => ?_)
      (fun a => by simp [deepAbscissa_zero]) (fun a _ => ?_) fun w hw => ?_⟩, ?_⟩
  · exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos Real.pi_pos))
  · have hb : |τ 3 - 1| * |Real.exp (-π * w.2)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _), neg_mul, ← mul_neg]
      exact hdeep _ hτ3 (abs_nonneg _) _ (neg_lt_neg (mem_Ioi.1 hw.2))
    exact (contDiffAt_const.sub ((contDiffAt_deepAbscissa
      (q := (τ 3, 1 - w.1, Real.exp (-π * w.2))) hb).comp
        (f := fun q : ℝ × ℝ => (τ 3, 1 - q.1, q.2)) (w.1, Real.exp (-π * w.2))
        (contDiffAt_const.prodMk ((contDiffAt_const.sub contDiffAt_fst).prodMk
          contDiffAt_snd)))).sub contDiffAt_fst
  · exact (contDiffAt_const.sub ((contDiffAt_deepAbscissa (q := (τ 3, 1 - a, 0)) (by simp)).comp
      (f := fun q : ℝ × ℝ => (τ 3, 1 - q.1, q.2)) (a, 0)
      (contDiffAt_const.prodMk ((contDiffAt_const.sub contDiffAt_fst).prodMk
        contDiffAt_snd)))).sub contDiffAt_fst
  · obtain ⟨s, t⟩ := w
    have ht : M < t := hw.2
    have hs' : (1 - s) ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hw.1.2, sub_le_self _ hw.1.1⟩
    have hw' := hmem (s, t) hw.1 (Or.inl ht)
    have hd : |τ 3 - 1| * Real.exp (π * -t) ≤ 1 := hdeep _ hτ3 (abs_nonneg _) _ (neg_lt_neg ht)
    have heq : movedAbscissa σ h 3 (trianglePoint (s, t)) =
        1 - deepAbscissa (τ 3) (1 - s) (Real.exp (π * -t)) := by
      show 1 - vertexCoordinate (σ 3 h) (-trianglePoint (s, t)) = _
      rw [neg_trianglePoint hw.1, vertexCoordinate_trianglePoint_low hs' hd]
    have hv := hcor h hhI 3 _ (hdom _ hw') (by
      simpa [rectangleCorner] using (hM₁ (s, t) hw.1).2 (by simp only; exact hM₁'.trans_lt ht))
    have hmem' := deepAbscissa_mem hs' (Real.exp_pos _).le hd
    refine ⟨?_, ?_⟩
    · show J (h, trianglePoint (s, t)) = _
      rw [hv, heq]
      congr 1
      simp
    · simp only [neg_mul, mul_neg] at hmem' ⊢
      constructor <;> linarith [hmem'.1, hmem'.2]
  · have hb : |τ 0 - 1| * |Real.exp (π * w.2)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact hdeep _ hτ0 (abs_nonneg _) _ hw.2
    exact ((contDiffAt_deepAbscissa (q := (τ 0, w.1, Real.exp (π * w.2))) hb).comp
        (f := fun q : ℝ × ℝ => (τ 0, q.1, q.2)) (w.1, Real.exp (π * w.2))
        (contDiffAt_const.prodMk (contDiffAt_fst.prodMk contDiffAt_snd))).sub contDiffAt_fst
  · exact ((contDiffAt_deepAbscissa (q := (τ 0, a, 0)) (by simp)).comp
      (f := fun q : ℝ × ℝ => (τ 0, q.1, q.2)) (a, 0)
      (contDiffAt_const.prodMk (contDiffAt_fst.prodMk contDiffAt_snd))).sub contDiffAt_fst
  · obtain ⟨s, t⟩ := w
    have hw' := hmem (s, t) hw.1 (Or.inr hw.2)
    have hd : |τ 0 - 1| * Real.exp (π * t) ≤ 1 := hdeep _ hτ0 (abs_nonneg _) _ hw.2
    have heq : movedAbscissa σ h 0 (trianglePoint (s, t)) =
        deepAbscissa (τ 0) s (Real.exp (π * t)) :=
      vertexCoordinate_trianglePoint_low hw.1 hd
    have hv := hcor h hhI 0 _ (hdom _ hw') (by
      simpa [rectangleCorner] using (hM₁ (s, t) hw.1).1
        (by simp only; exact (mem_Iio.1 hw.2).trans_le (neg_le_neg hM₁')))
    refine ⟨?_, by simpa using deepAbscissa_mem hw.1 (Real.exp_pos _).le hd⟩
    show J (h, trianglePoint (s, t)) = _
    rw [hv, heq]
    congr 1
    simp
  · intro U hU s t ht t' ht'
    refine rectangleEndEquiv_iff.2 ?_
    rcases hU with rfl | rfl
    · exact ⟨3, show -t ≤ -T from neg_le_neg (hT.trans (mem_Ioi.1 ht).le),
        show -t' ≤ -T from neg_le_neg (hT.trans (mem_Ioi.1 ht').le), rfl⟩
    · exact ⟨0, show t ≤ -T from (mem_Iio.1 ht).le.trans (neg_le_neg hT),
        show t' ≤ -T from (mem_Iio.1 ht').le.trans (neg_le_neg hT), rfl⟩

/-- **The ends at the two punctures** of a family over rectangles at the height `h`. -/
theorem exists_rectangleEnd_corner (hh : 0 < h) (hJ : IsMovedRectangleFamily V g P σ J) (T : ℝ)
    {c : ℝ} {k : Fin 4} (hck : c = 0 ∧ k = 1 ∨ c = h ∧ k = 2) :
    ∃ M, T ≤ M ∧ 0 < M ∧
      (∃ θ, IsStripEnd (rectangleStrip h) (fun p => J (h, trianglePoint p)) (P k) atBot
        (Iio (-M)) (holoMap (cornerInv c))
        (fun w => (cornerDeriv c (equivRealProdCLM.symm (holoMap (cornerInv c) w)))⁻¹) θ) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Iio (-M), ∀ t' ∈ Iio (-M),
        RectangleEndEquiv h T (holoMap (cornerInv c) (s, t)) (holoMap (cornerInv c) (s, t')) := by
  obtain ⟨ε, hε, hcor⟩ := hJ.corners h h hh
  have hhI : h ∈ Icc h h := ⟨le_rfl, le_rfl⟩
  obtain ⟨η, hη, hnear⟩ := exists_near_heightPoint hε c
  obtain ⟨R₀, hR₀, hsep⟩ := exists_end_separation hh hη
  obtain ⟨R₁, hR₁, hinv⟩ := exists_cornerInv_rectangle hh
  set τ := σ k h
  set M := |T| + R₀ + R₁ + |τ - 1| with hM
  have hbd : T ≤ M ∧ 0 < M ∧ R₀ ≤ M ∧ R₁ ≤ M ∧ |τ - 1| ≤ M := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [le_abs_self T, abs_nonneg T, abs_nonneg (τ - 1)]
  obtain ⟨hT, hM0, hMR₀, hMR₁, hτ⟩ := hbd
  have hdeep : ∀ t : ℝ, t < -M → |τ - 1| * Real.exp (π * t) ≤ 1 := by
    intro t ht
    have h1 : |τ - 1| ≤ Real.exp (-(π * t)) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      nlinarith [Real.pi_gt_three]
    calc |τ - 1| * Real.exp (π * t) ≤ Real.exp (-(π * t)) * Real.exp (π * t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hpt : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Iio (-M), holoMap (cornerInv c) w ∈ rectangleStrip h ∧
      rectangleEndCoord h k (holoMap (cornerInv c) w) = w ∧
      ContDiffAt ℝ ∞ (holoMap (cornerInv c)) w ∧
      holoMap (cornerInv c) w + (0, -c) ∈ triangleStrip ∧
      cornerCoord (holoMap (cornerInv c) w + (0, -c)) = w := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    obtain ⟨i0, ih⟩ := hinv s hs t ((mem_Iio.1 ht).le.trans (neg_le_neg hMR₁))
    rcases hck with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i0.1, i0.2.1, i0.2.2,
        by simpa [Prod.mk_zero_zero] using (mem_triangleStrip_of_rectangleStrip i0.1).1,
        by simpa [Prod.mk_zero_zero] using i0.2.1⟩
    · exact ⟨ih.1, ih.2.1, ih.2.2, (mem_triangleStrip_of_rectangleStrip ih.1).2, ih.2.1⟩
  have hneg : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Iio (-M), w.2 < 0 := fun w hw => by
    linarith [mem_Iio.1 hw.2]
  refine ⟨M, hT, hM0, ⟨_, IsStripEnd.of_deep (c := π)
      (F := fun q : ℝ × ℝ => deepAbscissa τ q.1 q.2 - q.1)
      (fun p hp => (mem_triangleStrip_of_rectangleStrip hp).1)
      (fun p hp => rectangleStrip_mem_nhdsWithin hp) isOpen_Iio (Iio_mem_atBot _)
      (fun w hw => ⟨(hpt w hw).1, fun he => ?_⟩)
      (fun w hw => ⟨hasFDerivAt_cornerInv_height c (hneg w hw), ?_⟩)
      ⟨fun w hw => (hpt w hw).2.2.1.contDiffWithinAt,
        fun w hw => (((contDiff_cornerDeriv_inv c).contDiffAt).comp w
          (hpt w hw).2.2.1).contDiffWithinAt⟩
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot Real.pi_pos)) (fun w hw => ?_)
      (fun a => by simp [deepAbscissa_zero]) (fun a _ => ?_) fun w hw => ?_⟩,
    fun s hs t ht t' ht' => ?_⟩
  · have h1 := (re_cornerInv (c := c) (w := equivRealProdCLM.symm w)
      (by simpa [equivRealProdCLM_symm_apply] using hw.1)).2
      (by simpa [equivRealProdCLM_symm_apply] using he)
    simpa [holoMap, equivRealProdCLM_apply] using h1
  · refine inv_ne_zero (div_ne_zero (exp_ne_zero _) (sub_ne_zero.2 fun e => ?_))
    have hs := (hpt w hw).1
    rw [rectangleStrip_eq] at hs
    exact hs.2 c (by rcases hck with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp) (by simp [cornerSize, ← e])
  · have hb : |τ - 1| * |Real.exp (π * w.2)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact hdeep _ hw.2
    exact ((contDiffAt_deepAbscissa (q := (τ, w.1, Real.exp (π * w.2))) hb).comp
        (f := fun q : ℝ × ℝ => (τ, q.1, q.2)) (w.1, Real.exp (π * w.2))
        (contDiffAt_const.prodMk (contDiffAt_fst.prodMk contDiffAt_snd))).sub contDiffAt_fst
  · exact ((contDiffAt_deepAbscissa (q := (τ, a, 0)) (by simp)).comp
      (f := fun q : ℝ × ℝ => (τ, q.1, q.2)) (a, 0)
      (contDiffAt_const.prodMk (contDiffAt_fst.prodMk contDiffAt_snd))).sub contDiffAt_fst
  · obtain ⟨hm, -, -, hm', he⟩ := hpt w hw
    set p := holoMap (cornerInv c) w
    have hd := hdeep _ hw.2
    have hv0 : vertexCoordinate τ (I * trianglePoint (p + (0, -c))) =
        deepAbscissa τ w.1 (Real.exp (π * w.2)) := by
      rw [vertexCoordinate_trianglePoint hm' (by rwa [he]), he]
    have hlt : (cornerCoord (p + (0, -c))).2 ≤ -R₀ := by
      rw [he]; exact (mem_Iio.1 hw.2).le.trans (neg_le_neg hMR₀)
    have hclose : ‖trianglePoint p - rectangleCorner h k‖ < ε ∧
        movedAbscissa σ h k (trianglePoint p) =
          vertexCoordinate τ (I * trianglePoint (p + (0, -c))) := by
      rcases hck with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hn := hnear p (by simpa [Prod.mk_zero_zero] using
          ((hsep p hm).1 (by simpa [Prod.mk_zero_zero] using hlt)).1)
        rw [heightPoint_eq_stripShift, stripShift_zero] at hn
        refine ⟨by simpa [rectangleCorner] using hn, ?_⟩
        simp [movedAbscissa, τ, ← Prod.zero_eq_mk]
      · refine ⟨hnear p ((hsep p hm).2 hlt).1, ?_⟩
        show vertexCoordinate (σ 2 _) (I * stripShift (-c) (trianglePoint p)) = _
        rw [stripShift_trianglePoint _ hm.1]
    have hv := hcor h hhI k _
      (show (h, trianglePoint p) ∈ rectangleDomain from
        ⟨hh, stripMap_mem_of_mem_rectangleStrip hm⟩) hclose.1
    refine ⟨?_, by simpa using deepAbscissa_mem hw.1 (Real.exp_pos _).le hd⟩
    show J (h, trianglePoint p) = _
    rw [hv, hclose.2, hv0]
    congr 1
    simp
  · refine rectangleEndEquiv_iff.2 ⟨k, ?_, ?_, ?_⟩
    · rw [(hpt (s, t) ⟨hs, ht⟩).2.1]; simp only; exact (mem_Iio.1 ht).le.trans (neg_le_neg hT)
    · rw [(hpt (s, t') ⟨hs, ht'⟩).2.1]; simp only; linarith [mem_Iio.1 ht']
    · rw [(hpt (s, t) ⟨hs, ht⟩).2.1, (hpt (s, t') ⟨hs, ht'⟩).2.1]

omit [Nonempty S] in
/-- A chart family along a rectangle is static in every coordinate in which deep points of one
abscissa are in one class of an end. -/
theorem IsRectangleChart.isStaticChart {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] {Ta Tb Tc Td : Set X} {x y z v : X}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₀ : Set ((ℝ × ℝ) × X)} {ρ R R' : ℝ}
    (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V₀ W₀ ρ R) (hR : R < R') {U : Set ℝ}
    {W : ℝ × ℝ → ℝ × ℝ} (hW : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, W w ∈ rectangleStrip h)
    (hequiv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ U, ∀ t' ∈ U,
      RectangleEndEquiv h R' (W (s, t)) (W (s, t'))) :
    IsStaticChart Φ V₀ ρ (rectangleStrip h) U W where
  radius_pos := H.radius_pos
  isOpen_source := H.isOpen_source
  subset_source := H.subset_source
  contMDiffOn := H.contMDiffOn
  isInvertible := H.isInvertible
  static s hs t ht t' ht' _ hv :=
    have h1 := H.endEquiv_static hR (hW (s, t) ⟨hs, ht⟩) (hW (s, t') ⟨hs, ht'⟩)
      (hequiv s hs t ht t' ht') hv
    ⟨h1.1, h1.2.1⟩

end FloerAnalysis
