/-
Transferred curves over two merging sheets as maps like curves.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleTransfer
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.NearbySection
import Canon.Lemmas.BorderedFloer.DomainFiniteness

/-!
# Transferred curves are like curves

Late continuations of transferred curves over the discs of two merging sheets are maps like curves
over the projection, and near each puncture at east infinity their readings are holomorphic and
tend to zero.

## Main results

* `BorderedFloer.Strips.East.DoublePair.eventually_small_transferValue`: the small logarithms.
* `BorderedFloer.Strips.East.DoublePair.eventually_isCurveLikeAt`: they are like curves.
* `BorderedFloer.Strips.East.DoublePair.hasEastReadings_transferMap`: their readings.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis SectorPuncture

noncomputable section

namespace BorderedFloer.Strips.East.DoublePair

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} {D : DoublePair M t₀}

/-- A positive multiple of a point of a ray of the α-curves is one. -/
private theorem symm_mem_alphaSet {z : ℂ} {c : ℝ} (hc : 0 < c) (hz : z ∈ ball (0 : ℂ) 1)
    (hz0 : z ≠ 0) (hcz : (c : ℂ) * z ∈ ball (0 : ℂ) 1)
    (h : H.endChart.symm z ∈ H.alphaSet) : H.endChart.symm ((c : ℂ) * z) ∈ H.alphaSet := by
  obtain ⟨q, hq⟩ := (DomainFiniteness.symm_mem_curves_iff H hz hz0).1 (.inl h)
  refine Or.inr (mem_iUnion.2 ⟨Z.matching q, (H.arc_rays _ _ hcz).2 (.inr ⟨q, rfl, ?_⟩)⟩)
  conv_lhs => rw [hq]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, Complex.ofReal_mul, mul_assoc]

/-- The point `w` of a sheet is a puncture only at the centre. -/
theorem sheet_mem_iff (k : Bool) {w : ℂ} (hw : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}) :
    D.sheet k w ∈ E ↔ w = 0 := by
  refine (((D.spec k).east _ (planePoint_mem hw)).1).trans ?_
  rw [planePoint, edgeCoord_eastPoint]

/-- In a disc the coordinate is that of the level of its puncture. -/
theorem coordOf_eq_levelCoord (k : Bool) {a : X} (ha : a ∈ D.disc k) :
    D.coordOf k a = levelCoord v (v (D.puncture k)) a := by
  obtain ⟨hw, he⟩ := D.exists_sheet_eq k ha
  conv_rhs => rw [← he]
  rw [levelCoord, (D.sheet_spec k hw).2.2, (D.spec k).puncture.2.2, eastPoint,
    add_sub_cancel_left, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

variable [CompactSpace X] [BorderedRiemannSurface X] {Js : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {b : ℕ → M.data.Parameter} {β : ℕ → ℝ} {s : ℕ → ℝ × ℝ} {η : ℕ → Bool → ℂ → ℂ}
  {Jn : ℕ → H.StructureFamily} {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
  {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ} {xn yn : ℕ → H.Generator}
  {ρn : ℕ → List (Finset (Fin (4 * k) × Fin (4 * k)))} {Φ : ∀ n, X → Xn n}
  (h : IsSimpleCurve H Js x y ρs Pm Pp E u v) (hs : Tendsto s atTop (𝓝 0))
  (hT : ∀ᶠ n in atTop,
    D.IsTransfer (b n) (β n) (s n) (η n) (un n) (vn n) (Pmn n) (Ppn n) (En n) (Φ n))
  (hlim : ∀ a ∈ D.far D.gluingRadius,
    Tendsto (fun x : ℕ × X => un x.1 (Φ x.1 x.2)) (atTop ×ˢ 𝓝 a) (𝓝 (u a)))
include h hs hT hlim

omit [CompactSpace X] [BorderedRiemannSurface X] in
/-- **Late logarithms are small** on each smaller half disc. -/
theorem eventually_small_transferValue {r : ℝ} (hr : r < D.radius) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ n in atTop, ∀ k, ∀ w ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im},
      ‖D.transferValue (s n) (η n) k w‖ < m :=
  eventually_all.2 fun k => (Metric.tendstoUniformlyOn_iff.1
    (tendsto_transferValue h.continuous.1 hs hT hlim k hr) m hm).mono fun n hn w hw => by
      simpa using hn w hw

omit [CompactSpace X] [BorderedRiemannSurface X] in
/-- In a disc a late continuation is the centre times a small exponential. -/
theorem eventually_endChart_transferMap {r : ℝ} (hr : r < D.radius) :
    ∀ᶠ n in atTop, ∀ k, ∀ a ∈ D.disc k, ‖D.coordOf k a‖ ≤ r →
      let f := D.transferMap (s n) (η n) (fun y => un n (Φ n y))
      H.endChart (M.centre a) * Complex.exp (D.transferValue (s n) (η n) k (D.coordOf k a)) ∈
          ball (0 : ℂ) 1 ∧ f a ∈ H.endChart.source ∧
        H.endChart (f a) = H.endChart (M.centre a) *
          Complex.exp (D.transferValue (s n) (η n) k (D.coordOf k a)) := by
  filter_upwards [eventually_small_transferValue h hs hT hlim hr M.radius_pos]
    with n hn k a ha hle f
  obtain ⟨hce, -, hsize⟩ := centre_of_mem_disc ha
  have hb : H.endChart (M.centre a) *
      Complex.exp (D.transferValue (s n) (η n) k (D.coordOf k a)) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp, hce]
    refine (mul_lt_mul'' hsize (Real.exp_lt_exp.2 ?_) (norm_nonneg _)
      (Real.exp_pos _).le).trans_le M.east_spec.2.2.1.le
    exact (Complex.re_le_norm _).trans_lt
      (hn k _ ⟨mem_closedBall_zero_iff.2 hle, (D.exists_sheet_eq k ha).1.2⟩)
  have ht := H.endChart_spec.2.2.1.symm ▸ hb
  simp only [f, transferMap_of_mem _ ha]
  exact ⟨hb, H.endChart.map_target ht, H.endChart.right_inv ht⟩

/-- **Late continuations are like curves.** -/
theorem eventually_isCurveLikeAt
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hJn : ∀ n, (Jn n : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hn : ∀ n, IsSimpleCurve H (Jn n) (xn n) (yn n) (ρn n) (Pmn n) (Ppn n) (En n) (un n) (vn n))
    (hb : Tendsto b atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ q, IsCurveLikeAt v Pm Pp E
      (D.transferMap (s n) (η n) (fun y => un n (Φ n y))) q := by
  have : T2Space X := BorderedRiemannSurface.toT2Space
  have hv := h.isStripMap
  obtain ⟨r, hr, hrR⟩ := exists_between D.cut_lt
  obtain ⟨hρ0, hρ3, -⟩ := D.gluingRadius_spec
  filter_upwards [hT, eventually_endChart_transferMap h hs hT hlim hrR,
    hb.eventually (M.data.eventually_exists_adapted hv)] with n hTn hval hada q
  set f := D.transferMap (s n) (η n) (fun y => un n (Φ n y))
  by_cases hq : q ∈ D.far D.cut.rOut
  · have hsub : D.far D.cut.rOut ⊆ D.far D.gluingRadius :=
      far_anti (by linarith [D.cut.rIn_lt_rOut])
    exact (hn n).isCurveLikeAt_of_lift (hJn n) hv M.data (hada.imp fun C hC => hC.1)
      (isOpen_far D.cut_lt) (hTn.continuousOn.mono hsub) (hTn.injOn.mono hsub)
      (fun a ha => ⟨(hTn.mem_iff a (hsub ha)).1, (hTn.mem_iff a (hsub ha)).2.1⟩)
      (fun a ha => (hTn.mem_iff a (hsub ha)).2.2) (fun a ha => hTn.boundary_iff a (hsub ha))
      (fun a ha => hTn.map a (hsub ha)) (fun a ha => hTn.transferMap_eq_of_far ha) hq
  obtain ⟨k, w, ⟨hw, hwi⟩, rfl⟩ : ∃ k, q ∈ D.sheet k '' (closedBall 0 D.cut.rOut ∩
      {w | 0 ≤ w.im}) := by
    by_contra hne
    exact hq fun k hk => hne ⟨k, hk⟩
  have hwb : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
    ⟨closedBall_subset_ball D.cut_lt hw, hwi⟩
  obtain ⟨hd, hc, hvw⟩ := D.sheet_spec k hwb
  set a := D.sheet k w with ha_def
  have hle : ‖D.coordOf k a‖ < r := by
    rw [hc]; exact (mem_closedBall_zero_iff.1 hw).trans_lt hr
  obtain ⟨hz1, hfs, hfa⟩ := hval k a hd hle.le
  obtain ⟨hce, hus, -⟩ := centre_of_mem_disc hd
  have hnP : a ∉ Pm ∪ Pp := D.sheet_notMem k hwb
  have huP : H.endChart (u a) = 0 ↔ a ∈ E := by
    rw [← h.eq_puncture_iff]
    exact ⟨fun e => H.endChart.injOn hus H.endChart_spec.1 (e.trans H.endChart_spec.2.1.symm),
      fun e => e ▸ H.endChart_spec.2.1⟩
  refine ⟨fun hnE => ?_, ?_, fun hqb => ?_, fun hP => absurd hP hnP, fun hP => absurd hP hnP⟩
  · -- smoothness
    have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
    have := h.source.1
    have := h.source.2
    have hne : ¬ Disjoint (M.cover.nbhd (D.chart k)) E :=
      not_disjoint_iff.2 ⟨_, (D.spec k).puncture.2.1, (D.spec k).puncture.1⟩
    obtain ⟨hch, hch'⟩ := M.cover.contMDiffOn_readingChart (D.chart k)
    rw [M.cover.readingChart_east hne] at hch hch'
    have hNO : ∀ᶠ b in 𝓝 a, b ∈ D.disc k ∧ ‖D.coordOf k b‖ < r :=
      Filter.Eventually.and ((D.isOpen_disc k).mem_nhds hd)
        (((D.continuousOn_coordOf k).continuousAt
          ((D.isOpen_disc k).mem_nhds hd)).norm.eventually_lt continuousAt_const hle)
    have hcoord : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (D.coordOf k) a := by
      refine ((((contDiff_const (c := -Complex.I)).mul
        (contDiff_id.sub (contDiff_const (c := v (D.puncture k))))).contMDiff.contMDiffAt).comp a
          (CurveRegularity.contMDiffAt_stripMap hv hnP)).congr_of_eventuallyEq ?_
      filter_upwards [hNO] with b hb' using coordOf_eq_levelCoord k hb'.1
    have hsr : |(s n).1| < D.cut.rIn / 8 ∧ |(s n).2| < D.cut.rIn / 8 := by
      obtain ⟨h1, h2, h3, h4⟩ := hTn.small
      rw [abs_of_pos h1, abs_of_pos h2]
      constructor <;> linarith
    have hσ : ContDiffAt ℝ ∞ (D.transferValue (s n) (η n) k) w :=
      ((contDiffAt_pairValue hsr hTn.holomorphic.1 k hwb.1).add contDiffAt_const).sub
        ((((D.spec k).holomorphic.1.contDiffOn (n := ∞) isOpen_ball).contDiffAt
          (isOpen_ball.mem_nhds hwb.1)).restrict_scalars ℝ)
    have hprod : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun b => H.endChart (u b) *
        Complex.exp (D.transferValue (s n) (η n) k (D.coordOf k b))) a := by
      have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun b => H.endChart (u b)) a :=
        (hch.contMDiffAt (H.endChart.open_source.mem_nhds hus)).comp a
          (h.contMDiffAt_surface hJ hnE)
      have h2 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞
          (fun b => Complex.exp (D.transferValue (s n) (η n) k (D.coordOf k b))) a :=
        ((Complex.contDiff_exp.contDiffAt.comp _ (hc.symm ▸ hσ)).contMDiffAt).comp a hcoord
      exact ((contDiff_fst.mul contDiff_snd).contMDiff.contMDiffAt
        (x := (H.endChart (u a), Complex.exp (D.transferValue (s n) (η n) k (D.coordOf k a))))).comp
          a (h1.prodMk_space h2)
    have ht : H.endChart (u a) * Complex.exp (D.transferValue (s n) (η n) k (D.coordOf k a)) ∈
        H.endChart.target := by
      rw [← hce, H.endChart_spec.2.2.1]
      exact hz1
    refine ((hch'.contMDiffAt (H.endChart.open_target.mem_nhds ht)).comp a
      hprod).congr_of_eventuallyEq ?_
    filter_upwards [hNO] with b hb'
    rw [Function.comp_apply]
    simp only [f, transferMap_of_mem _ hb'.1, (centre_of_mem_disc hb'.1).1]
  · -- the puncture
    rw [← huP, ← hce]
    constructor
    · intro e
      rw [e, H.endChart_spec.2.1] at hfa
      exact (mul_eq_zero.1 hfa.symm).resolve_right (Complex.exp_ne_zero _)
    · intro e
      refine H.endChart.injOn hfs H.endChart_spec.1 ?_
      rw [hfa, e, zero_mul, H.endChart_spec.2.1]
  · -- the edge
    have hw1 : ‖w‖ < 1 := (mem_ball_zero_iff.1 hwb.1).trans_le (D.spec k).radius.2
    obtain ⟨hre, hua⟩ | ⟨hre, -⟩ := h.boundary a hqb
    · have hi : w.im = 0 := by
        rw [hvw, eastPoint_re] at hre
        linarith
      refine Or.inl ⟨by rw [hvw, eastPoint_re, hi, sub_zero], ?_⟩
      have hσi : (D.transferValue (s n) (η n) k (D.coordOf k a)).im = 0 := by
        rw [hc]
        obtain ⟨h1, h2, h3, h4⟩ := hTn.small
        simp [transferValue, (D.spec k).holomorphic.2 w hwb.1 hi,
          pairValue_im ⟨by rw [abs_of_pos h1]; linarith, by rw [abs_of_pos h2]; linarith⟩ k
            hTn.holomorphic.2.2 hwb.1 hi]
      set σ := D.transferValue (s n) (η n) k (D.coordOf k a) with hσdef
      have hexp : Complex.exp σ = ((Real.exp σ.re : ℝ) : ℂ) := by
        conv_lhs => rw [show σ = (σ.re : ℂ) from Complex.ext rfl (by simp [hσi])]
        exact (Complex.ofReal_exp _).symm
      have hfeq : f a = H.endChart.symm (((Real.exp σ.re : ℝ) : ℂ) * H.endChart (u a)) := by
        rw [← H.endChart.left_inv hfs, hfa, hce, hexp, mul_comm]
      rw [hfeq]
      refine symm_mem_alphaSet (Real.exp_pos _) (H.endChart_spec.2.2.1 ▸ H.endChart.map_source hus)
        (fun e => hqb.2 (.inr (huP.1 e))) ?_ (by rwa [H.endChart.left_inv hus])
      rw [mul_comm, ← hexp, ← hce]
      exact hz1
    · rw [hvw, eastPoint_re] at hre
      linarith [Complex.abs_im_le_norm w, le_abs_self w.im]

/-- **Their readings at east infinity** are holomorphic and tend to zero. -/
theorem hasEastReadings_transferMap (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hE : ∀ q ∈ E, ∃ l, M.data.centre l = v q)
    (hJn : ∀ n, (Jn n : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hn : ∀ n, IsSimpleCurve H (Jn n) (xn n) (yn n) (ρn n) (Pmn n) (Ppn n) (En n) (un n) (vn n))
    {i : Fin M.cover.size} {q : X} (hq : q ∈ E) (hqi : q ∈ M.cover.nbhd i) :
    M.HasEastReadings (fun n => D.transferMap (s n) (η n) (fun y => un n (Φ n y))) i q := by
  have : T2Space X := BorderedRiemannSurface.toT2Space
  obtain ⟨hρ0, hρ3, hρR⟩ := D.gluingRadius_spec
  have hsub : D.far D.cut.rOut ⊆ D.far D.gluingRadius :=
    far_anti (by linarith [D.cut.rIn_lt_rOut])
  by_cases hqp : ∃ k, q = D.puncture k
  swap
  · have hqO : q ∈ D.far D.cut.rOut := fun k hk => by
      obtain ⟨w, ⟨hw, hwi⟩, rfl⟩ := hk
      have hwb : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
        ⟨closedBall_subset_ball D.cut_lt hw, hwi⟩
      have hw0 := (sheet_mem_iff k hwb).1 hq
      refine hqp ⟨k, ((D.spec k).east _ (planePoint_mem hwb)).2 ?_⟩
      rw [planePoint, edgeCoord_eastPoint, hw0]
    refine M.exists_east_values (b := b) (Φ := Φ) h hV hJ hsep hE hJn hn (isOpen_far D.cut_lt)
      (hT.mono fun n hTn => ⟨hTn.continuousOn.mono hsub, hTn.injOn.mono hsub,
        fun A hA hAo => hTn.isOpen_image A (hA.trans hsub) hAo, fun a ha =>
          ⟨(hTn.mem_iff a (hsub ha)).1, (hTn.mem_iff a (hsub ha)).2.1,
            (hTn.mem_iff a (hsub ha)).2.2, hTn.map a (hsub ha)⟩⟩)
      (fun a ha => hlim a (hsub ha)) hq hqO hqi ?_
    exact hT.mono fun n hTn a ha => hTn.transferMap_eq_of_far ha
  obtain ⟨k, rfl⟩ := hqp
  obtain rfl : D.chart k = i :=
    M.cover.puncture_unique _ (.inr hq) _ _ (D.spec k).puncture.2.1 hqi
  have hv := h.isStripMap
  have hne : (M.cover.nbhd (D.chart k) ∩ E).Nonempty := ⟨_, hqi, hq⟩
  have hcv : EqOn (M.cover.chart (D.chart k)).toFun v (M.cover.chart (D.chart k)).source :=
    M.cover.coord_eq _ ⟨_, hqi, h.punctures.2.1 (.inr hq)⟩
  set G := upperReflect (D.holo k)
  have hG : DifferentiableOn ℂ G (ball 0 D.radius) :=
    differentiableOn_upperReflect isOpen_ball (fun z hz => by simpa using hz)
      ((D.spec k).holomorphic.1.continuousOn.mono inter_subset_left)
      ((D.spec k).holomorphic.1.mono inter_subset_left) (D.spec k).holomorphic.2
  refine ⟨D.cut.rIn, D.cut.rIn_pos,
    fun n w => η n k w + D.matchShift (s n) k - G w, ?_, ?_⟩
  · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1
      ((tendsto_pair h.continuous.1 hs hT hlim).2 k _ hρR) ε hε] with n hn' w hw
    have h1 := hn' w hw
    rw [dist_comm, dist_eq_norm] at h1
    rw [Pi.zero_apply, dist_zero_left]
    exact h1
  filter_upwards [hT, eventually_endChart_transferMap h hs hT hlim hρR,
    eventually_small_transferValue h hs hT hlim hρR Real.pi_pos] with n hTn hval hπ
  refine ⟨(((hTn.holomorphic.1 k).add_const _).sub hG).mono (ball_subset_ball hρR.le),
    fun z hz hi => ?_, fun a ha hlt => ?_⟩
  · have hzR := ball_subset_ball hρR.le hz
    have h1 : (η n k z).im = 0 := Complex.conj_eq_iff_im.1 (by
      rw [← hTn.holomorphic.2.2 k z hzR, Complex.conj_eq_iff_im.2 hi])
    simp [G, h1, upperReflect_of_nonneg hi.ge, (D.spec k).holomorphic.2 z hzR hi]
  have hd : a ∈ D.disc k := by
    refine ⟨ha, ?_, ?_⟩
    · simpa [closedStrip] using (((M.cover.chart (D.chart k)).mem_region ha).2).2
    · refine lt_of_eq_of_lt (congrArg norm ?_) (hlt.trans hρR)
      rw [hcv ha, levelCoord, (D.spec k).puncture.2.2, edgeCoord,
        ContinuousLinearEquiv.symm_apply_apply, sub_sub]
  obtain ⟨hw, he⟩ := D.exists_sheet_eq k hd
  have hcoord := coordOf_eq_levelCoord k hd
  rw [← hcoord] at hlt ⊢
  obtain ⟨-, hfs, hfa⟩ := hval k a hd hlt.le
  refine ⟨hfs, fun haq => ?_⟩
  have haE : a ∉ E := fun haE => haq (M.cover.puncture_single _
    ⟨.inr haE, M.cover.mem_nbhd ha⟩ ⟨.inr hq, hqi⟩)
  have hc0 : H.endChart (M.centre a) ≠ 0 := by
    rw [(centre_of_mem_disc hd).1]
    exact FlatSystem.endChart_ne_zero (centre_of_mem_disc hd).2.1
      fun e => haE ((h.eq_puncture_iff a).1 e)
  have hbig := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt
    (hπ k _ ⟨mem_closedBall_zero_iff.2 hlt.le, hw.2⟩))
  rw [M.east_spec.2.2.2.2 _ (not_disjoint_iff_nonempty_inter.2 hne) a (M.cover.mem_nbhd ha)
    (M.centre_ne_puncture haE), hfa, mul_div_cancel_left₀ _ hc0,
    Complex.log_exp hbig.1 hbig.2.le, transferValue, pairValue_of_le k hlt.le]
  simp only [G, upperReflect_of_nonneg hw.2]

end BorderedFloer.Strips.East.DoublePair
