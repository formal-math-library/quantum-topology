/-
The middle of an arch in the drawing of a graph.
-/
import Canon.DGGPR.StateSpace.Proofs.Linking.Capped
import Canon.DGGPR.Proofs.Spanning.Finger.Straight
import Canon.Lemmas.RibbonGraph.AnnulusShift
import Canon.Lemmas.RibbonGraph.EvalLaws.Reframing
import Canon.Lemmas.Analysis.SmoothClamp
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# The germ of an arch in a drawing

A graph whose figure near the end at a site is the straight ribbons and the arch is redrawn,
without a change of figure, so that one ribbon shows the middle of the arch exactly: its core
and its framing are the preimages of the arch and of the direction across it under the chart.

## Main definitions

* `FieldTheoryResults.DGGPR.withDiagram`: a graph with another drawing on the same points.
* `FieldTheoryResults.DGGPR.chartWindow`: the window of a site read in the cube.

## Main results

* `FieldTheoryResults.DGGPR.exists_archGerm`: the germ.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function Manifold
open DGGPR DGGPR.Finger

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

/-- A smooth function which vanishes near the integers `0` and `1`, repeated with period `1`. -/
theorem contDiff_comp_fract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ContDiff ℝ ∞ f) {d : ℝ} (hd : 0 < d) (h0 : ∀ s, s < d → f s = 0)
    (h1 : ∀ s, 1 - d < s → f s = 0) : ContDiff ℝ ∞ fun s => f (Int.fract s) := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  by_cases hs : Int.fract s = 0
  · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℝ) = s := ⟨⌊s⌋, by rw [Int.fract] at hs; linarith⟩
    set e := min d (1 / 2)
    have he : 0 < e := lt_min hd (by norm_num)
    filter_upwards [Ioo_mem_nhds (show s - e < s by linarith) (show s < s + e by linarith)]
      with t ht
    rcases le_or_gt s t with h | h
    · refine h0 _ ?_
      rw [show Int.fract t = t - n from Int.fract_eq_iff.2
        ⟨by linarith, by linarith [ht.2, min_le_right d (1 / 2)], n, by ring⟩]
      linarith [ht.2, min_le_left d (1 / 2)]
    · refine h1 _ ?_
      rw [show Int.fract t = t - n + 1 from Int.fract_eq_iff.2
        ⟨by linarith [ht.1, min_le_right d (1 / 2)], by linarith, n - 1, by push_cast; ring⟩]
      linarith [ht.1, min_le_left d (1 / 2)]
  · have h0' : 0 < Int.fract s := lt_of_le_of_ne (Int.fract_nonneg s) (Ne.symm hs)
    refine (hf.comp (contDiff_id.sub (contDiff_const (c := ((⌊s⌋ : ℤ) : ℝ))))).contDiffAt
      |>.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (⌊s⌋ : ℝ) < s by rw [Int.fract] at h0'; linarith)
      (show s < ⌊s⌋ + 1 from Int.lt_floor_add_one s)] with t ht
    show f (Int.fract t) = f (t - ⌊s⌋)
    rw [show Int.fract t = t - ⌊s⌋ from
      Int.fract_eq_iff.2 ⟨by linarith [ht.1], by linarith [ht.2], ⌊s⌋, by ring⟩]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S : DecoratedSurface C} {W : BordismB R.surface S.surface}

/-- A graph with another drawing which has the same points. -/
def withDiagram (G : CobordismGraph (S := R) (S' := S) W) (D : Diagram G.bottom G.top)
    (h : D.support = G.diagram.support) : CobordismGraph (S := R) (S' := S) W :=
  { G with
    diagram := D
    support_subset_nhd := h ▸ G.support_subset_nhd }

/-- A drawing with the same figure gives the same figure. -/
theorem figure_withDiagram (G : CobordismGraph (S := R) (S' := S) W) (D : Diagram G.bottom G.top)
    (h : D.support = G.diagram.support) (hf : D.figure = G.diagram.figure) :
    (withDiagram G D h).figure = G.figure := by
  show (⨆ hne, Figure.image _ (G.chart hne) ({z ∈ D.figure.1 | z.1 ∈ openCube}, D.figure.2)) = _
  rw [hf]
  rfl

variable (σ : Site S)

/-- The window of a site read in the cube through the chart of a graph. -/
def chartWindow (G : CobordismGraph (S := R) (S' := S) W) (hne : G.nhd.Nonempty) (p : E3) :
    ℝ × ℝ × ℝ :=
  invFunOn (G.chart hne) G.nhd (σ.outWindow W p)

variable {σ}

/-- Where the window meets the chart, the window in the cube is a parametrisation which reverses
the orientation of space. -/
theorem chartWindow_spec {G : CobordismGraph (S := R) (S' := S) W} {hne : G.nhd.Nonempty} {p : E3}
    (hp : 0 < p 2) {y : ℝ × ℝ × ℝ} (hy : y ∈ G.nhd) (he : G.chart hne y = σ.outWindow W p) :
    chartWindow σ G hne p = y ∧
      IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (chartWindow σ G hne) p ∧
      (Manifold.Orientation.euclidean 3).PreservesAt spaceReversed (chartWindow σ G hne) p ∧
      ∀ᶠ q in 𝓝 p, chartWindow σ G hne q ∈ G.nhd ∧
        G.chart hne (chartWindow σ G hne q) = σ.outWindow W q := by
  obtain ⟨hwl, hwp⟩ := σ.isLocalDiffeomorphAt_outWindow W hp
  have hcl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (G.chart hne) y :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (G.isOpen_nhd.mem_nhds hy) fun z hz =>
        (G.contMDiffOn_chart hne).contMDiffAt (G.isOpen_nhd.mem_nhds hz))
      (G.bijective_mfderiv_chart hne hy)
  set Φ := hcl.localInverse
  have hsrc : σ.outWindow W p ∈ Φ.source := he ▸ hcl.localInverse_mem_source
  have hΦp : Φ (σ.outWindow W p) = y := by
    rw [← he]
    exact hcl.localInverse_left_inv hcl.localInverse_mem_target
  have hΦc : ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ Φ (σ.outWindow W p) :=
    hcl.localInverse.contMDiffOn_toFun.contMDiffAt (hcl.localInverse.open_source.mem_nhds hsrc)
  have hev : ∀ᶠ q in 𝓝 p, σ.outWindow W q ∈ Φ.source ∧ 0 < q 2 ∧
      chartWindow σ G hne q = Φ (σ.outWindow W q) ∧ chartWindow σ G hne q ∈ G.nhd ∧
      G.chart hne (chartWindow σ G hne q) = σ.outWindow W q := by
    filter_upwards [hwl.contMDiffAt.continuousAt.eventually_mem
      (Φ.open_source.mem_nhds hsrc),
      (hΦc.continuousAt.comp hwl.contMDiffAt.continuousAt).eventually_mem
        (G.isOpen_nhd.mem_nhds (show Φ (σ.outWindow W p) ∈ G.nhd by rwa [hΦp])),
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.eventually_mem
        (Ioi_mem_nhds (show (0 : ℝ) < p 2 from hp))] with q hq hqN hq2
    have e : G.chart hne (Φ (σ.outWindow W q)) = σ.outWindow W q :=
      hcl.localInverse_right_inv hq
    have hj : chartWindow σ G hne q = Φ (σ.outWindow W q) :=
      G.injOn_chart hne (invFunOn_mem ⟨_, hqN, e⟩) hqN ((invFunOn_eq ⟨_, hqN, e⟩).trans e.symm)
    exact ⟨hq, hq2, hj, hj ▸ hqN, hj ▸ e⟩
  have hjp : chartWindow σ G hne p = y := hev.self_of_nhds.2.2.1.trans hΦp
  have hsm : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (chartWindow σ G hne) q := by
    filter_upwards [hev, eventually_eventually_nhds.2 hev] with q hq hqn
    refine ((hcl.localInverse.contMDiffOn_toFun.contMDiffAt
      (hcl.localInverse.open_source.mem_nhds hq.1)).comp q
        (σ.isLocalDiffeomorphAt_outWindow W hq.2.1).1.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hqn] with z hz using hz.2.2.1
  have hjd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (chartWindow σ G hne) p :=
    hsm.self_of_nhds.mdifferentiableAt (by simp)
  have hcomp : G.chart hne ∘ chartWindow σ G hne =ᶠ[𝓝 p] σ.outWindow W := by
    filter_upwards [hev] with q hq using hq.2.2.2.2
  have hor : (Manifold.Orientation.euclidean 3).PreservesAt spaceReversed
      (chartWindow σ G hne) p :=
    Manifold.Orientation.PreservesAt.of_comp_left (g := G.chart hne) (o'' := -W.orientation)
      (by rw [hjp]; exact Manifold.Orientation.PreservesAt.neg_neg (G.preservesAt_chart hne y hy))
      (hwp.congr_of_eventuallyEq hcomp.symm)
      (by rw [hjp]; exact G.mdifferentiableAt_chart hne hy) hjd
  refine ⟨hjp, Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hsm ?_, hor, hev.mono fun q hq => hq.2.2.2⟩
  obtain ⟨A, hA, -⟩ := hor
  rw [show ⇑(mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (chartWindow σ G hne) p) = A from
    funext fun v => (hA v).symm]
  exact A.bijective

/-- The middle of the arch is an inner point of a ribbon after a change of drawing. -/
theorem exists_inner_strand {G : CobordismGraph (S := R) (S' := S) W} {L : ℝ}
    (hL : arch 0 2 < L) (h : MatchesBelow W G.figure L (cleanRibbons σ W L)) :
    ∃ (T : CobordismGraph (S := R) (S' := S) W) (hne : T.nhd.Nonempty)
      (ρ : Fin T.diagram.graph.ribbons) (s : ℝ),
      T.figure = G.figure ∧ s ∈ Ioo (0 : ℝ) 1 ∧ T.diagram.colouring.ribbon ρ = σ.spot.colour ∧
        T.chart hne (T.diagram.strand ρ s) = σ.outWindow W (arch 0) := by
  obtain ⟨z, hz, hzb⟩ : ∃ z ∈ G.figure.1, z.1 = σ.outWindow W (arch 0) ∧
      z.2.2.2 = σ.spot.colour :=
    ⟨⟨σ.outWindow W (arch 0), _⟩, (h.1.ge (Or.inr ⟨0, hL, 1, one_pos, 1, one_pos, 0, rfl⟩)).1,
      rfl, rfl⟩
  obtain ⟨hne, w, ⟨ρ, s, hs, a, -, b, -, c, rfl⟩, hcube, rfl⟩ := (G.mem_figure_fst_iff z).1 hz
  have hpt : G.chart hne (G.diagram.strand ρ s) = σ.outWindow W (arch 0) := hzb.1
  have hcol : G.diagram.colouring.ribbon ρ = σ.spot.colour := hzb.2
  by_cases hin : s ∈ Ioo (0 : ℝ) 1
  · exact ⟨G, hne, ρ, s, rfl, hin, hcol, hpt⟩
  obtain ⟨e, rfl⟩ : ∃ e, s = level e := by
    simp only [mem_Ioo, not_and_or, not_lt] at hin
    rcases hin with hin | hin
    · exact ⟨false, by simp [level]; linarith [hs.1]⟩
    · exact ⟨true, by simp [level]; linarith [hs.2]⟩
  rcases G.diagram.graph.isFree_or_annular_or_mem_legs (ρ, e) with hf | ha | ⟨cp, top, hl⟩
  · obtain ⟨top, a', -, -, -, hend⟩ := G.diagram.free_end (ρ, e) hf
    have h2 : (G.diagram.strand ρ (level e)).2.2 = level top := congrArg (·.2.2) hend.1
    have h3 := (show G.diagram.strand ρ (level e) ∈ openCube from hcube).2
    rw [h2] at h3
    cases top <;> simp [level] at h3
  · have ha' : G.diagram.graph.annular ρ = true := ha
    set D := G.diagram.shiftAnnulus ρ ha' (1 / 2)
    have hfig : D.figure = G.diagram.figure := G.diagram.figure_shiftAnnulus ρ ha' _
    have hsupp : D.support = G.diagram.support := by
      rw [D.support_eq_figure, G.diagram.support_eq_figure, hfig]
    refine ⟨withDiagram G D hsupp, hne, ρ, 1 / 2, figure_withDiagram G D hsupp hfig,
      by norm_num, hcol, ?_⟩
    refine Eq.trans (congrArg (G.chart hne) ?_) hpt
    show G.diagram.strand ρ (if ρ = ρ then 1 / 2 + 1 / 2 else 1 / 2) = _
    rw [if_pos rfl, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num]
    cases e
    · simpa [level] using ((G.diagram.annular_periodic ρ ha').1 0)
    · simp [level]
  · obtain ⟨xs, -, hx, hlegs⟩ := G.diagram.legs_attached cp top
    obtain ⟨i, hi, hi'⟩ := List.getElem_of_mem hl
    have hil : i < xs.length := hlegs.length_eq ▸ hi
    have hat := hlegs.get hi hil
    simp only [List.get_eq_getElem, hi'] at hat
    have hq : (xs[i], level top) ∈ unitSquare := ⟨Ioo_subset_Icc_self (hx _ (List.getElem_mem hil)),
      by cases top <;> simp [level]⟩
    refine absurd ?_ (disjoint_left.1 (h.2 _ ((G.mem_figure_snd_iff
      (G.chart hne ∘ unitSquare.domRestrict (G.diagram.plaque cp),
        Arrow.mk (G.diagram.colouring.coupon cp))).2
          ⟨hne, _, ⟨cp, rfl⟩, rfl, IsSameCoupon.refl _⟩)) ⟨⟨_, hq⟩, rfl⟩)
    show G.chart hne (G.diagram.plaque cp (xs[i], level top)) ∈ collarBelow W L
    rw [← hat.1, hpt]
    exact (outWindow_arch_mem_iff σ).2 hL

/-- **The germ of the arch.**  A graph with the straight ribbons and the arch below height `L`
is redrawn so that near the middle the arch is one ribbon with the direction across it as
framing, at an increasing parameter along the direction of the ribbon. -/
theorem exists_archGerm {G : CobordismGraph (S := R) (S' := S) W} {L : ℝ}
    (hL : arch 0 2 < L) (h : MatchesBelow W G.figure L (cleanRibbons σ W L)) :
    ∃ (T : CobordismGraph (S := R) (S' := S) W) (hne : T.nhd.Nonempty)
      (ρ : Fin T.diagram.graph.ribbons) (κ : ℝ → ℝ) (r : ℝ),
      0 < r ∧ T.figure = G.figure ∧ T.diagram.colouring.ribbon ρ = σ.spot.colour ∧
        ContDiff ℝ ∞ κ ∧ (∀ b, 0 < outward (T.diagram.graph.dir ρ) * deriv κ b) ∧
        ∀ b : ℝ, |b| < r → κ b ∈ Ioo (0 : ℝ) 1 ∧
          T.chart hne (T.diagram.strand ρ (κ b)) = σ.outWindow W (arch b) ∧
          T.diagram.strand ρ (κ b) = chartWindow σ T hne (arch b) ∧
          T.diagram.framing ρ (κ b) =
            fderiv ℝ (chartWindow σ T hne) (arch b) acrossDir := by
  obtain ⟨G₀, hne, ρ, s₀, hfig₀, hs₀, hcol, hpt⟩ := exists_inner_strand hL h
  rw [← hfig₀] at h
  set o := outward (G₀.diagram.graph.dir ρ) with ho_def
  set γ := G₀.diagram.strand ρ
  set ν := G₀.diagram.framing ρ
  set j := chartWindow σ G₀ hne with hj
  have hpos : ∀ b, 0 < arch b 2 := fun b =>
    lt_of_lt_of_le (by norm_num) (two_thirds_le_arch_height b)
  have hγN : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ G₀.nhd := fun t ht =>
    G₀.support_subset_nhd ⟨G₀.diagram.strand_mem_support ρ (Ioo_subset_Icc_self ht),
      G₀.diagram.strand_mem_openCube ρ t (Ioo_subset_Icc_self ht) fun e _ he => by
        cases e <;> simp [level] at he <;> linarith [ht.1, ht.2]⟩
  obtain ⟨hj0, hjl, -, hjev⟩ := chartWindow_spec (G := G₀) (hne := hne) (hpos 0) (hγN s₀ hs₀) hpt
  replace hj0 : j (arch 0) = γ s₀ := hj0
  have hwinj : InjOn (σ.outWindow W) {p : E3 | 0 < p 2} :=
    (σ.injOn_outWindow W).mono fun p hp => le_of_lt (show 0 < p 2 from hp)
  obtain ⟨F, r₀, hr₀, hFs, hFinj, hFloc, hFdraw, hFaxis⟩ := exists_ribbonTube G₀.diagram ρ hs₀
  have hF0 : F 0 = γ s₀ := by
    have h' := (hFaxis 0).1
    rwa [show (!₂[0, (0 : ℝ), 0] : E3) = 0 by ext i; fin_cases i <;> simp, mul_zero,
      add_zero] at h'
  have hFN : F '' Metric.ball 0 r₀ ∈ 𝓝 (j (arch 0)) := by
    rw [hj0, ← hF0, ← (hFloc 0 (Metric.mem_ball_self hr₀)).1.map_nhds_eq']
    exact image_mem_map (Metric.ball_mem_nhds 0 hr₀)
  set κ₀ : ℝ → ℝ := fun b => s₀ + o * invFunOn F (Metric.ball 0 r₀) (j (arch b)) 1 with hκ₀
  -- near the middle the arch lies on the ribbon
  have hline : ∀ᶠ b in 𝓝 (0 : ℝ), κ₀ b ∈ Ioo (0 : ℝ) 1 ∧ γ (κ₀ b) = j (arch b) ∧
      G₀.chart hne (j (arch b)) = σ.outWindow W (arch b) ∧ arch b 2 < L ∧
      ContDiffAt ℝ ∞ κ₀ b ∧ DifferentiableAt ℝ j (arch b) := by
    have hc : Tendsto arch (𝓝 0) (𝓝 (arch 0)) := contDiff_arch.continuous.continuousAt
    filter_upwards [hc.eventually (eventually_eventually_nhds.2 hjev),
      hc.eventually (hjl.contMDiffAt.continuousAt.eventually_mem hFN),
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        contDiff_arch.continuous).continuousAt.eventually_mem
        (Iio_mem_nhds (show arch 0 2 < L from hL))] with b hb hbF hbL
    obtain ⟨hbN, hbw⟩ := hb.self_of_nhds
    obtain ⟨-, hbl, -, -⟩ := chartWindow_spec (G := G₀) (hne := hne) (hpos b) hbN hbw
    obtain ⟨y, hy, hyj⟩ := hbF
    have hy' : invFunOn F (Metric.ball 0 r₀) (j (arch b)) = y :=
      hFinj (invFunOn_mem ⟨y, hy, hyj⟩) hy ((invFunOn_eq ⟨y, hy, hyj⟩).trans hyj.symm)
    obtain ⟨hyl, -, hyc, hyp, hy1⟩ := hFloc y hy
    -- the point is on the drawing
    obtain ⟨hne', w, hw, hwc, hwz⟩ := (G₀.mem_figure_fst_iff _).1 (h.1.ge (Or.inr
      (show (⟨σ.outWindow W (arch b), _⟩ : Σ x : W.carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) ∈ _ from
        ⟨b, hbL, 1, one_pos, 1, one_pos, 0, rfl⟩))).1
    have hwj : w.1 = j (arch b) := G₀.injOn_chart hne
      (G₀.support_subset_nhd ⟨G₀.diagram.fst_mem_support_of_mem_figure hw, hwc⟩) hbN
      ((congrArg Sigma.fst hwz).trans hbw.symm)
    obtain ⟨r', t, ht, a, -, b', -, c, rfl⟩ := hw
    obtain ⟨rfl, hy0, hy2, hts⟩ := hFdraw y hy r' t ht (hwj.trans hyj.symm)
    have hκb : κ₀ b = t := by
      show s₀ + o * _ = t
      rw [hy', hts]
    refine ⟨?_, hκb ▸ hwj, hbw, hbL, ?_, mdifferentiableAt_iff_differentiableAt.1
      (hbl.mdifferentiableAt (by simp))⟩
    · show s₀ + o * _ ∈ _
      rw [hy']
      exact hy1
    · have hinv := contMDiffAt_invFunOn Metric.isOpen_ball hFinj hy hyl
      rw [hyj] at hinv
      exact contDiffAt_const.add (contDiffAt_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp b
          (contMDiffAt_iff_contDiffAt.1 (hinv.comp b
            (hbl.contMDiffAt.comp b contDiff_arch.contMDiff.contMDiffAt)))))
  -- there it has the band of the arch
  have hband : ∀ᶠ b in 𝓝 (0 : ℝ), 0 < o * deriv κ₀ b ∧ ∃ β > (0 : ℝ), ∃ c : ℝ,
      fderiv ℝ j (arch b) acrossDir = β • ν (κ₀ b) + c • deriv γ (κ₀ b) := by
    filter_upwards [hline, eventually_eventually_nhds.2 hline,
      (contDiff_arch.continuous.continuousAt (x := (0 : ℝ))).eventually
        (eventually_eventually_nhds.2 hjev)] with b hb hbn hbj
    obtain ⟨hκI, hκj, hbw, hbL, hκs, hjd⟩ := hb
    have hz := (h.1.ge (Or.inr
      (show (⟨σ.outWindow W (arch b), _⟩ : Σ x : W.carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) ∈ _ from
        ⟨b, hbL, 1, one_pos, 1, one_pos, 0, rfl⟩))).1
    obtain ⟨hne', w, ⟨r', t, ht, a, ha, β, hβ, c, rfl⟩, hwc, hwz⟩ :=
      (G₀.mem_figure_fst_iff _).1 hz
    have hjN : j (arch b) ∈ G₀.nhd := hbj.self_of_nhds.1
    have hwj : G₀.diagram.strand r' t = j (arch b) := G₀.injOn_chart hne
      (G₀.support_subset_nhd ⟨G₀.diagram.strand_mem_support r' ht, hwc⟩) hjN
      ((congrArg Sigma.fst hwz).trans hbw.symm)
    obtain ⟨rfl, hst⟩ := G₀.diagram.strand_injective r' ρ t (κ₀ b) ht
      (Ioo_subset_Icc_self hκI) (hwj.trans hκj.symm)
    obtain rfl : t = κ₀ b := hst.resolve_right fun ⟨_, h1⟩ => by
      rcases abs_cases (t - κ₀ b) with ⟨e, -⟩ | ⟨e, -⟩ <;>
        linarith [ht.1, ht.2, hκI.1, hκI.2]
    set Lc : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G₀.chart hne) (γ (κ₀ b))
    have hLi : Injective Lc := (G₀.bijective_mfderiv_chart hne (hγN _ hκI)).injective
    have hD : ∀ v : E3, Lc (fderiv ℝ j (arch b) v) =
        (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (σ.outWindow W) (arch b) v :
          EuclideanSpace ℝ (Fin (2 + 1))) := fun v => by
      have he : G₀.chart hne ∘ j =ᶠ[𝓝 (arch b)] σ.outWindow W := by
        filter_upwards [hbj] with q hq using hq.2
      rw [← he.mfderiv_eq, mfderiv_comp (arch b)
        (G₀.mdifferentiableAt_chart hne hjN) hjd.mdifferentiableAt, mfderiv_eq_fderiv]
      show mfderiv _ _ (G₀.chart hne) (γ (κ₀ b)) _ = _
      rw [hκj]
      rfl
    have hd : fderiv ℝ j (arch b) (deriv arch b) = deriv κ₀ b • deriv γ (κ₀ b) := by
      have h1 := hjd.hasFDerivAt.comp_hasDerivAt b
        (contDiff_arch.differentiable (by simp) b).hasDerivAt
      have h2 := ((G₀.diagram.strand_contDiff r').differentiable (by simp) _).hasDerivAt.scomp b
        (hκs.differentiableAt (by simp)).hasDerivAt
      refine h1.unique (h2.congr_of_eventuallyEq ?_)
      filter_upwards [hbn] with u hu using hu.2.1.symm
    have e1 := congrArg (fun z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
      TangentSpace (𝓡∂ (2 + 1)) x × C => (z.2.1 : EuclideanSpace ℝ (Fin (2 + 1)))) hwz
    have e2 := congrArg (fun z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
      TangentSpace (𝓡∂ (2 + 1)) x × C => (z.2.2.1 : EuclideanSpace ℝ (Fin (2 + 1)))) hwz
    have e1' : (a * o) • deriv γ (κ₀ b) = fderiv ℝ j (arch b) (deriv arch b) := hLi (by
      rw [hD]
      exact e1.trans (one_smul ℝ _))
    have e2' : β • ν (κ₀ b) + c • deriv γ (κ₀ b) = fderiv ℝ j (arch b) acrossDir := hLi (by
      rw [hD]
      exact e2.trans ((congrArg₂ (· + ·) (one_smul ℝ _) (zero_smul ℝ _)).trans (add_zero _)))
    refine ⟨?_, β, hβ, c, e2'.symm⟩
    have hne0 : deriv γ (κ₀ b) ≠ 0 :=
      (G₀.diagram.framing_independent r' _ ht).ne_zero (0 : Fin 2)
    rw [← smul_left_injective ℝ hne0 (e1'.trans hd)]
    have : o * o = 1 := outward_mul_outward _
    nlinarith
  obtain ⟨r₁, hr₁, hall⟩ := Metric.eventually_nhds_iff.1 (hline.and hband)
  replace hall : ∀ b : ℝ, |b| < r₁ → _ := fun b hb =>
    hall (show dist b 0 < r₁ by rwa [dist_zero_right, Real.norm_eq_abs])
  -- a parameter for every number
  obtain ⟨θ, hθ, hθd, hθid, hθb⟩ :=
    SmoothReparam.exists_clamp (half_pos hr₁) (half_lt_self hr₁)
  set κ := κ₀ ∘ θ with hκ
  have hκeq : ∀ b, |b| ≤ r₁ / 2 → κ b = κ₀ b := fun b hb => congrArg κ₀ (hθid b hb)
  have hκs : ContDiff ℝ ∞ κ := contDiff_iff_contDiffAt.2 fun b =>
    (hall _ (hθb b)).1.2.2.2.2.1.comp b hθ.contDiffAt
  have hκd : ∀ b, HasDerivAt κ (deriv κ₀ (θ b) * deriv θ b) b := fun b =>
    ((hall _ (hθb b)).1.2.2.2.2.1.differentiableAt (by simp)).hasDerivAt.comp b
      (hθ.differentiable (by simp) b).hasDerivAt
  have hκpos : ∀ b, 0 < o * deriv κ b := fun b => by
    rw [(hκd b).deriv, ← mul_assoc]
    exact mul_pos (hall _ (hθb b)).2.1 (hθd b)
  have hκ0 : κ 0 = s₀ := by
    rw [hκeq 0 (by simpa using (half_pos hr₁).le)]
    show s₀ + o * _ = s₀
    rw [hj0, ← hF0, show invFunOn F (Metric.ball 0 r₀) (F 0) = 0 from
      hFinj.leftInvOn_invFunOn (Metric.mem_ball_self hr₀)]
    simp
  -- a cut-off about the middle parameter
  obtain ⟨d, hd, hdI⟩ : ∃ d > (0 : ℝ), ∀ t, |t - s₀| ≤ 2 * d →
      t ∈ Ioo (0 : ℝ) 1 ∧ ∃ b, |b| < r₁ / 2 ∧ κ b = t := by
    have hne' : deriv κ 0 ≠ 0 := right_ne_zero_of_mul (hκpos 0).ne'
    have hmap := ((hκs.contDiffAt (x := 0)).hasStrictDerivAt (by simp)).map_nhds_eq hne'
    rw [hκ0] at hmap
    have hmem : Ioo (0 : ℝ) 1 ∩ κ '' Ioo (-(r₁ / 2)) (r₁ / 2) ∈ 𝓝 s₀ := by
      refine inter_mem (isOpen_Ioo.mem_nhds hs₀) ?_
      rw [← hmap]
      exact image_mem_map (Ioo_mem_nhds (by linarith) (by linarith))
    obtain ⟨d, hd, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hmem
    refine ⟨d / 2, half_pos hd, fun t ht => ?_⟩
    obtain ⟨h1, b, hb, hbt⟩ := hsub (show t ∈ Metric.closedBall s₀ d by
      rw [Metric.mem_closedBall, Real.dist_eq]
      linarith)
    exact ⟨h1, b, abs_lt.2 hb, hbt⟩
  obtain ⟨f, hfs, hf, hf1, hf0, -⟩ := Canon.exists_plateau (a' := s₀ - 2 * d) (a := s₀ - d)
    (b := s₀ + d) (b' := s₀ + 2 * d) (by linarith) (by linarith)
  -- the point of the window over a point of the ribbon
  set q : ℝ → E3 := fun t =>
    invFunOn (σ.outWindow W) {p | 0 < p 2} (G₀.chart hne (γ t)) with hq
  have hκpt : ∀ b, |b| < r₁ / 2 → q (κ b) = arch b ∧ γ (κ b) = j (arch b) ∧
      G₀.chart hne (γ (κ b)) = σ.outWindow W (arch b) := fun b hb => by
    obtain ⟨⟨-, hκj, hbw, -⟩, -⟩ := hall b (by linarith)
    rw [← hκeq b hb.le] at hκj
    refine ⟨?_, hκj, hκj ▸ hbw⟩
    show invFunOn _ _ (G₀.chart hne (γ (κ b))) = _
    rw [hκj, hbw]
    exact hwinj.leftInvOn_invFunOn (hpos b)
  set g : ℝ → ℝ × ℝ × ℝ := fun t => fderiv ℝ j (q t) acrossDir
  set hν : ℝ → ℝ × ℝ × ℝ := fun t => f t • (g t - ν t) with hhν
  have hsmall : ∀ t, f t ≠ 0 → |t - s₀| < 2 * d := fun t ht => by
    by_contra! hh
    refine ht (hf0 t ?_)
    rcases le_abs.1 hh with hh | hh
    exacts [Or.inr (by linarith), Or.inl (by linarith)]
  have hνs : ContDiff ℝ ∞ hν := contDiff_iff_contDiffAt.2 fun t => by
    by_cases ht : |t - s₀| ≤ 2 * d
    · obtain ⟨htI, b, hb, rfl⟩ := hdI t ht
      obtain ⟨hqb, hκj, hbw⟩ := hκpt b hb
      have hw := contMDiffAt_invFunOn (isOpen_Ioi.preimage
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
        hwinj (hpos b)
        (σ.isLocalDiffeomorphAt_outWindow W (hpos b)).1
      rw [← hbw] at hw
      have hqs : ContDiffAt ℝ ∞ q (κ b) := contMDiffAt_iff_contDiffAt.1 (hw.comp (κ b)
        (((G₀.contMDiffOn_chart hne).contMDiffAt (G₀.isOpen_nhd.mem_nhds (hγN _ htI))).comp (κ b)
          (G₀.diagram.strand_contDiff ρ).contMDiff.contMDiffAt))
      obtain ⟨-, hjl', -, -⟩ := chartWindow_spec (G := G₀) (hne := hne) (hpos b)
        (hγN _ htI) hbw
      have hjs : ContDiffAt ℝ ∞ (fun p => fderiv ℝ j p) (q (κ b)) := by
        rw [hqb]
        exact (contMDiffAt_iff_contDiffAt.1 hjl'.contMDiffAt).fderiv_right (by simp)
      exact hfs.contDiffAt.smul ((((hjs.comp (κ b) hqs).clm_apply contDiffAt_const)).sub
        (G₀.diagram.framing_contDiff ρ).contDiffAt)
    · refine (contDiffAt_const (c := (0 : ℝ × ℝ × ℝ))).congr_of_eventuallyEq ?_
      have hc : Continuous fun u : ℝ => |u - s₀| := by fun_prop
      filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds (not_le.1 ht))] with u hu
      show f u • _ = 0
      rw [show f u = 0 by by_contra hh; exact (hsmall u hh).not_gt hu, zero_smul]
  obtain ⟨e, he, he0, he1⟩ : ∃ e > (0 : ℝ), (∀ t, t < e → hν t = 0) ∧
      ∀ t, 1 - e < t → hν t = 0 := by
    have h1 := (hdI (s₀ - 2 * d) (by rw [show s₀ - 2 * d - s₀ = -(2 * d) by ring, abs_neg,
      abs_of_pos (by linarith)])).1
    have h2 := (hdI (s₀ + 2 * d) (by rw [show s₀ + 2 * d - s₀ = 2 * d by ring,
      abs_of_pos (by linarith)])).1
    refine ⟨min (s₀ - 2 * d) (1 - (s₀ + 2 * d)), lt_min h1.1 (by linarith [h2.2]),
      fun t ht => ?_, fun t ht => ?_⟩ <;> show f t • _ = 0
    · rw [hf0 t (Or.inl (by linarith [min_le_left (s₀ - 2 * d) (1 - (s₀ + 2 * d))])), zero_smul]
    · rw [hf0 t (Or.inr (by linarith [min_le_right (s₀ - 2 * d) (1 - (s₀ + 2 * d))])), zero_smul]
  have hfr : ∀ t ∈ Icc (0 : ℝ) 1, hν (Int.fract t) = hν t := fun t ht => by
    rcases ht.2.lt_or_eq with h' | rfl
    · rw [Int.fract_eq_self.2 ⟨ht.1, h'⟩]
    · rw [show Int.fract (1 : ℝ) = 0 by simp, he0 0 he, he1 1 (by linarith)]
  classical
  let Q : G₀.diagram.Reframing :=
    { framing := fun r' t => if r' = ρ then ν t + hν (Int.fract t) else G₀.diagram.framing r' t
      framing_contDiff := fun r' => by
        by_cases e' : r' = ρ
        · simp only [if_pos e']
          exact (G₀.diagram.framing_contDiff ρ).add (contDiff_comp_fract hνs he he0 he1)
        · simp only [if_neg e']
          exact G₀.diagram.framing_contDiff r'
      framing_eq := fun r' t ht => by
        by_cases e' : r' = ρ
        · subst e'
          simp only [hfr t ht]
          by_cases hft : f t = 0
          · exact ⟨1, one_pos, 0, by simp [hhν, hft, ν]⟩
          obtain ⟨-, b, hb, rfl⟩ := hdI t (hsmall t hft).le
          obtain ⟨hqb, -, -⟩ := hκpt b hb
          obtain ⟨-, β, hβ, c, hβc⟩ := (hall b (by linarith)).2
          rw [← hκeq b hb.le] at hβc
          refine ⟨1 - f (κ b) + f (κ b) * β, ?_, f (κ b) * c, ?_⟩
          · rcases (hf (κ b)).2.lt_or_eq with h' | h'
            · nlinarith [(hf (κ b)).1]
            · rw [h']
              linarith
          · show ν (κ b) + f (κ b) • (fderiv ℝ j (q (κ b)) acrossDir - ν (κ b)) = _
            rw [hqb, hβc]
            show _ = (1 - f (κ b) + f (κ b) * β) • ν (κ b) + (f (κ b) * c) • deriv γ (κ b)
            module
        · exact ⟨1, one_pos, 0, by simp [if_neg e']⟩
      periodic := fun r' hr' t => by
        by_cases e' : r' = ρ
        · subst e'
          simp only [Int.fract_add_one, ν, (G₀.diagram.annular_periodic r' hr').2 t]
        · simp only [if_neg e', (G₀.diagram.annular_periodic r' hr').2 t]
      vertical := fun ⟨r', e'⟩ _ top p v hv => by
        by_cases e'' : r' = ρ
        · subst e''
          obtain ⟨h1, h2, h3⟩ := hv
          have hlev : hν (level e') = 0 := by
            cases e' <;> simp only [level, if_true, Bool.false_eq_true, if_false]
            exacts [he0 0 he, he1 1 (by linarith)]
          have hz : ν (level e') + hν (Int.fract (level e')) = ν (level e') := by
            rw [hfr _ (by cases e' <;> simp [level]), hlev, add_zero]
          refine ⟨h1, (if_pos rfl).trans (hz.trans h2), ?_⟩
          have hev : ∀ᶠ t in 𝓝 (level e'), hν t = 0 := by
            cases e' <;> simp only [level, if_true, Bool.false_eq_true, if_false]
            · filter_upwards [Iio_mem_nhds he] with t ht using he0 t ht
            · filter_upwards [Ioi_mem_nhds (show 1 - e < 1 by linarith)] with t ht using he1 t ht
          filter_upwards [h3, nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t ht hte htI
          refine ⟨ht.1, ht.2.1, ?_⟩
          simp only [hfr t htI, hte, add_zero, hz]
          exact ht.2.2
        · simp only [if_neg e'']
          exact hv }
  have hsupp : Q.diagram.support = G₀.diagram.support := rfl
  refine ⟨withDiagram G₀ Q.diagram hsupp, hne, ρ, κ, ?_⟩
  obtain ⟨r₂, hr₂, hr₂'⟩ := Metric.continuousAt_iff.1 (hκs.continuous.continuousAt (x := 0)) d hd
  refine ⟨min r₂ (r₁ / 2), lt_min hr₂ (half_pos hr₁),
    (figure_withDiagram G₀ _ hsupp Q.figure_diagram).trans hfig₀, hcol, hκs, hκpos,
    fun b hb => ?_⟩
  have hb2 := hb.trans_le (min_le_right _ _)
  obtain ⟨⟨hI, -⟩, -⟩ := hall b (by linarith)
  obtain ⟨hqb, hκj, hbw⟩ := hκpt b hb2
  refine ⟨hκeq b hb2.le ▸ hI, hbw, hκj, ?_⟩
  have hnear : |κ b - s₀| < d := by
    have := hr₂' (show dist b 0 < r₂ by
      rw [dist_zero_right, Real.norm_eq_abs]; exact hb.trans_le (min_le_left _ _))
    rwa [hκ0, Real.dist_eq] at this
  show (if ρ = ρ then ν (κ b) + hν (Int.fract (κ b)) else _) = fderiv ℝ j (arch b) acrossDir
  rw [if_pos rfl, hfr _ (Ioo_subset_Icc_self (hκeq b hb2.le ▸ hI))]
  show ν (κ b) + f (κ b) • (fderiv ℝ j (q (κ b)) acrossDir - ν (κ b)) = _
  rw [hf1 _ ⟨by linarith [(abs_lt.1 hnear).1], by linarith [(abs_lt.1 hnear).2]⟩, hqb, one_smul,
    add_sub_cancel]

end FieldTheoryResults.DGGPR

end
