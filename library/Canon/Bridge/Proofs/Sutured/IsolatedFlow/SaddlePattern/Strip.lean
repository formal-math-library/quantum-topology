/-
Strips about the arcs into a saddle of a sheet flow, between two graphs on the rim.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Branch
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Strips about the arcs into a saddle

In the coordinates along the two arcs into a saddle a strip `|u| ≤ σ` of the plane meets the side
between the graphs of two functions `bot` and `top`, which lie on the rim.  Turned by a half turn
about the last axis the strip is one with the ends exchanged.

## Main definitions

* `Canon.Sutured.SheetFlow.stripBox`, `Canon.Sutured.SheetFlow.IsStrip`

## Main results

* `Canon.Sutured.SheetFlow.IsBranchChart.exists_isStrip`
* `Canon.Sutured.SheetFlow.IsStrip.fderiv_im_eq_zero`
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace Canon.Sutured.SheetFlow

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The closed box about the segment from `(0, b, 0)` to `(0, a, 0)`. -/
def stripBox (a b σ δ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0| ≤ σ ∧ b - δ ≤ p 1 ∧ p 1 ≤ a + δ ∧ |p 2| ≤ σ}

/-- A smaller box is in a greater one. -/
theorem stripBox_mono {a b σ δ σ' δ' : ℝ} (hσ : σ ≤ σ') (hδ : δ ≤ δ') :
    stripBox a b σ δ ⊆ stripBox a b σ' δ' := fun _ hp =>
  ⟨hp.1.trans hσ, by linarith [hp.2.1], by linarith [hp.2.2.1], hp.2.2.2.trans hσ⟩

/-- The box is compact. -/
theorem isCompact_stripBox (a b σ δ : ℝ) : IsCompact (stripBox a b σ δ) := by
  have hc : Continuous fun p : ℝ × ℝ × ℝ => point p.1 p.2.1 p.2.2 :=
    (contDiff_point (n := ∞) contDiff_fst (contDiff_fst.comp contDiff_snd)
      (contDiff_snd.comp contDiff_snd)).continuous
  refine ((isCompact_Icc (a := -σ) (b := σ)).prod ((isCompact_Icc (a := b - δ) (b := a + δ)).prod
    (isCompact_Icc (a := -σ) (b := σ)))).image hc |>.of_isClosed_subset ?_ fun p hp => ?_
  · have h0 := fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    exact (isClosed_le (h0 0).abs continuous_const).inter
        ((isClosed_le continuous_const (h0 1)).inter
      ((isClosed_le (h0 1) continuous_const).inter (isClosed_le (h0 2).abs continuous_const)))
  · exact ⟨(p 0, p 1, p 2), ⟨abs_le.1 hp.1, ⟨hp.2.1, hp.2.2.1⟩, abs_le.1 hp.2.2.2⟩, point_eta p⟩

/-- Where a function is negative along the second axis its zeros near one of them are a graph,
and the sign of the function changes there only. -/
theorem exists_zero_graph {H : EuclideanSpace ℝ (Fin 3) → ℝ} {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD : IsOpen D) (hH : ContDiffOn ℝ ∞ H D) {v₀ : ℝ} (hv₀ : point 0 v₀ 0 ∈ D)
    (h0 : H (point 0 v₀ 0) = 0) (hd : fderiv ℝ H (point 0 v₀ 0) (point 0 1 0) < 0) :
    ∃ (t : ℝ → ℝ) (δ₀ : ℝ), 0 < δ₀ ∧ t 0 = v₀ ∧ (∀ᶠ u in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ t u) ∧
      ∀ δ ∈ Ioc 0 δ₀, ∀ᶠ u in 𝓝 (0 : ℝ), |t u - v₀| < δ ∧ H (point u (t u) 0) = 0 ∧
        ∀ v, |v - v₀| ≤ δ → (0 < H (point u v 0) ↔ v < t u) ∧
          (H (point u v 0) = 0 ↔ v = t u) ∧ fderiv ℝ H (point u v 0) (point 0 1 0) < 0 := by
  set x₀ := point 0 v₀ 0
  have hHd : DifferentiableAt ℝ H x₀ :=
    (hH.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hv₀)
  set F : E3 → E3 := fun p => point (p 0) (H p) (p 2)
  have hF : ContDiffOn ℝ ∞ F D := (contDiffOn_piLp 2).2 fun i => by
    fin_cases i
    · exact ((contDiff_piLp 2).1 contDiff_id 0).contDiffOn
    · exact hH
    · exact ((contDiff_piLp 2).1 contDiff_id 2).contDiffOn
  have hbij : Bijective (fderiv ℝ F x₀) := by
    have h2 : ∀ w, fderiv ℝ (fun q : E3 => q 2) x₀ w = w 2 := fun w => by
      rw [show (fun q : E3 => q 2) = PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2 from rfl,
        ContinuousLinearMap.fderiv]
      rfl
    exact bijective_fderiv_point (g := fun q => q 2) hHd
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2).differentiableAt
      (fun x y => (h2 _).trans rfl) hd.ne ((h2 _).trans_ne (by simp))
  obtain ⟨Λ, hΛ, hΛD, hΛe, hΛi⟩ := Manifold.exists_openPartialHomeomorph_of_bijective_fderiv
    (J := 𝓡 3) (f := F) (p := x₀) hD hv₀ (contMDiffOn_iff_contDiffOn.2 hF) (by
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
        comp_id, id_eq]
      exact hbij)
  have hx₀ : Λ x₀ = point 0 0 0 := by
    rw [hΛe x₀ hΛ]
    simp [F, x₀, h0]
  set t : ℝ → ℝ := fun u => Λ.symm (point u 0 0) 1
  have hpc : ContDiff ℝ ∞ fun u : ℝ => point u 0 0 :=
    contDiff_point contDiff_id contDiff_const contDiff_const
  have hmem : ∀ᶠ u in 𝓝 (0 : ℝ), point u 0 0 ∈ Λ.target :=
    hpc.continuous.continuousAt.preimage_mem_nhds
      (Λ.open_target.mem_nhds (hx₀ ▸ Λ.map_source hΛ))
  have ht0 : t 0 = v₀ := by
    simp only [t]
    rw [← hx₀, Λ.left_inv hΛ]
    rfl
  have hts : ∀ᶠ u in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ t u := by
    filter_upwards [hmem] with u hu
    exact ((contDiff_piLp 2).1 contDiff_id 1).contDiffAt.comp u
      (((contMDiffOn_iff_contDiffOn.1 hΛi.2).contDiffAt (Λ.open_target.mem_nhds hu)).comp u
        hpc.contDiffAt)
  have hzero : ∀ᶠ u in 𝓝 (0 : ℝ), H (point u (t u) 0) = 0 := by
    filter_upwards [hmem] with u hu
    have hs := Λ.map_target hu
    have e : F (Λ.symm (point u 0 0)) = point u 0 0 := (hΛe _ hs).symm.trans (Λ.right_inv hu)
    have e0 := congrArg (fun q : E3 => q 0) e
    have e1 := congrArg (fun q : E3 => q 1) e
    have e2 := congrArg (fun q : E3 => q 2) e
    simp only [F, point_zero, point_one, point_two] at e0 e1 e2
    have : point u (t u) 0 = Λ.symm (point u 0 0) := by
      ext i
      fin_cases i
      · exact e0.symm
      · rfl
      · exact e2.symm
    rw [this]
    exact e1
  -- where the slope stays negative
  have hneg : ∀ᶠ p in 𝓝 x₀, p ∈ D ∧ fderiv ℝ H p (point 0 1 0) < 0 :=
    Filter.Eventually.and (hD.mem_nhds hv₀)
      ((((hH.continuousOn_fderiv_of_isOpen hD (by simp)).continuousAt (hD.mem_nhds hv₀)).clm_apply
        continuousAt_const).preimage_mem_nhds (Iio_mem_nhds hd))
  have hline : Continuous fun q : ℝ × ℝ => point q.1 q.2 0 :=
    (contDiff_point (n := ∞) contDiff_fst contDiff_snd contDiff_const).continuous
  obtain ⟨η, hη, hηP⟩ := Metric.eventually_nhds_iff.1
    ((hline.tendsto' (0, v₀) x₀ rfl).eventually hneg)
  refine ⟨t, η / 2, half_pos hη, ht0, hts, fun δ hδ => ?_⟩
  have hcl : ∀ᶠ u in 𝓝 (0 : ℝ), |t u - v₀| < δ :=
    (hts.self_of_nhds.continuousAt.sub continuousAt_const).abs.preimage_mem_nhds
      (Iio_mem_nhds (by simp [ht0, hδ.1]))
  filter_upwards [hcl, hzero, Metric.ball_mem_nhds (0 : ℝ) hη] with u hu hu0 huη
  refine ⟨hu, hu0, fun v hv => ?_⟩
  have hP : ∀ w, |w - v₀| ≤ δ → point u w 0 ∈ D ∧
      fderiv ℝ H (point u w 0) (point 0 1 0) < 0 := fun w hw => hηP (y := (u, w)) (by
    rw [Prod.dist_eq, Real.dist_eq w v₀]
    exact max_lt (Metric.mem_ball.1 huη) (by linarith [hδ.2]))
  set f : ℝ → ℝ := fun w => H (point u w 0)
  have hder : ∀ w, |w - v₀| ≤ δ →
      HasDerivAt f (fderiv ℝ H (point u w 0) (point 0 1 0)) w := fun w hw => by
    have hl : HasDerivAt (fun w => point u w 0) (point 0 1 0) w := by
      have hpi : HasDerivAt (fun w => ![u, w, 0]) ![0, 1, 0] w := hasDerivAt_pi.2 fun i => by
        fin_cases i
        · exact hasDerivAt_const w u
        · exact hasDerivAt_id w
        · exact hasDerivAt_const w 0
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt w hpi
    exact ((hH.differentiableOn (by simp)).differentiableAt
      (hD.mem_nhds (hP w hw).1)).hasFDerivAt.comp_hasDerivAt w hl
  have hanti : StrictAntiOn f (Icc (v₀ - δ) (v₀ + δ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun w hw => ?_) fun w hw => ?_
    · exact (hder w (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩)).continuousAt
        |>.continuousWithinAt
    · rw [interior_Icc] at hw
      rw [(hder w (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩)).deriv]
      exact (hP w (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩)).2
  have hvI : v ∈ Icc (v₀ - δ) (v₀ + δ) := by
    obtain ⟨h1, h2⟩ := abs_le.1 hv
    exact ⟨by linarith, by linarith⟩
  have htI : t u ∈ Icc (v₀ - δ) (v₀ + δ) := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hu
    exact ⟨by linarith, by linarith⟩
  have hft : f (t u) = 0 := hu0
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => h ▸ hu0⟩, (hP v hv).2⟩
  · by_contra! hle
    have := hanti.antitoneOn htI hvI hle
    simp only [f] at this hft
    linarith
  · have := hanti hvI htI h
    simp only [f] at this hft
    linarith
  · exact hanti.injOn hvI htI (h.trans hu0.symm)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {P : Piece N} {s : N → ℝ}
  {φ : N → ℂ}

/-- A strip of width `σ` about the arcs into the saddle `z`, with a margin `δ` at the ends. -/
structure IsStrip (G : SheetFlow o P.height s φ) (z : Fin G.size) (a b : ℝ)
    (Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) N) (σ δ : ℝ) (top bot : ℝ → ℝ) :
    Prop extends IsBranchChart G z a b Φ where
  /-- The width is positive. -/
  width_pos : 0 < σ
  /-- The margin is positive and small. -/
  margin : 0 < δ ∧ 2 * δ < a ∧ 2 * δ < -b
  /-- Twice the box is covered. -/
  box_subset : stripBox a b (2 * σ) (2 * δ) ⊆ Φ.source
  /-- The graphs start at the ends of the arcs. -/
  graph_zero : top 0 = a ∧ bot 0 = b
  /-- The graphs are smooth and stay in the margins. -/
  graph : ∀ u, |u| ≤ σ → ContDiffAt ℝ ∞ top u ∧ ContDiffAt ℝ ∞ bot u ∧
    |top u - a| < δ ∧ |bot u - b| < δ
  /-- The graphs are on the rim, where the field enters. -/
  graph_rim : ∀ u, |u| ≤ σ → ∀ v, v = top u ∨ v = bot u →
    P.height (Φ (point u v 0)) = 0 ∧ φ (Φ (point u v 0)) = 1 ∧ s (Φ (point u v 0)) < 0
  /-- As far as twice the margin, the open side is between them. -/
  height_iff : ∀ u v, |u| ≤ σ → b - 2 * δ ≤ v → v ≤ a + 2 * δ →
    (0 < P.height (Φ (point u v 0)) ↔ v ∈ Ioo (bot u) (top u)) ∧
      (0 ≤ P.height (Φ (point u v 0)) ↔ v ∈ Icc (bot u) (top u))
  /-- The height falls across both graphs. -/
  slope : ∀ u, |u| ≤ σ →
    fderiv ℝ (fun p => P.height (Φ p)) (point u (top u) 0) (point 0 1 0) < 0 ∧
      0 < fderiv ℝ (fun p => P.height (Φ p)) (point u (bot u) 0) (point 0 1 0)

variable {G : SheetFlow o P.height s φ} {z : Fin G.size} {a b : ℝ}
  {Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) N} {σ δ : ℝ} {top bot : ℝ → ℝ}

/-- A chart along the arcs is smooth. -/
theorem IsBranchChart.contMDiffOn (hΦ : G.IsBranchChart z a b Φ) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source :=
  contMDiffOn_symm_of_mem_maximalAtlas hΦ.mem_atlas

/-- A smooth function read along the arcs is smooth. -/
theorem IsBranchChart.contDiffOn_comp (hΦ : G.IsBranchChart z a b Φ) {g : N → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) : ContDiffOn ℝ ∞ (fun p => g (Φ p)) Φ.source :=
  contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn hΦ.contMDiffOn)

/-- The differential of a function read along the arcs. -/
theorem IsBranchChart.fderiv_comp (hΦ : G.IsBranchChart z a b Φ) {g : N → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ Φ.source)
    (w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun q => g (Φ q)) p w =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (Φ p) (mfderiv (𝓡 3) (𝓡 3) Φ p w) := by
  rw [← mfderiv_eq_fderiv, show (fun q => g (Φ q)) = g ∘ Φ from rfl,
    mfderiv_comp p ((hg _).mdifferentiableAt (by simp))
      ((hΦ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hp)).mdifferentiableAt (by simp))]
  rfl

/-- **Strips about the arcs.** -/
theorem IsBranchChart.exists_isStrip (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.height)
    (hs : Continuous s) (hΦ : G.IsBranchChart z a b Φ) :
    ∃ (δ₀ : ℝ) (top bot : ℝ → ℝ), 0 < δ₀ ∧
      ∀ δ ∈ Ioc 0 δ₀, ∀ᶠ σ in 𝓝[>] (0 : ℝ), G.IsStrip z a b Φ σ δ top bot := by
  set H := fun p => P.height (Φ p)
  have hH : ContDiffOn ℝ ∞ H Φ.source := hΦ.contDiffOn_comp hh
  have hab : b ≤ a := (hΦ.neg.trans hΦ.pos).le
  have hrate : ∀ v, v = a ∨ v = b →
      v * fderiv ℝ H (point 0 v 0) (point 0 1 0) < 0 := fun v hv => by
    have hp : point 0 v 0 ∈ Φ.source := hΦ.segment_subset v (by
      rcases hv with rfl | rfl
      · exact ⟨hab, le_rfl⟩
      · exact ⟨le_rfl, hab⟩)
    obtain ⟨h0, h1, hneg⟩ := hΦ.ends v hv
    obtain ⟨c, -, hr⟩ := G.rate_rim
    have e : fderiv ℝ H (point 0 v 0) (point 0 (-v) 0) =
        rateAlong G.field P.height (Φ (point 0 v 0)) := by
      have h2 := hΦ.field_eq _ hp rfl
      simp only [point_zero, point_one] at h2
      rw [hΦ.fderiv_comp hh hp, h2]
      rfl
    rw [(hr _ h0 h1).2, show point 0 (-v) 0 = (-v) • point 0 1 0 by
      ext i; fin_cases i <;> simp, map_smul, smul_eq_mul] at e
    nlinarith [mul_neg_of_pos_of_neg (hr _ h0 h1).1 hneg]
  -- the two graphs
  obtain ⟨top, δ₁, hδ₁, ht0, hts, htg⟩ := exists_zero_graph Φ.open_source hH
    (hΦ.segment_subset a ⟨hab, le_rfl⟩) (hΦ.ends a (Or.inl rfl)).1
    (neg_of_mul_neg_right (hrate a (Or.inl rfl)) hΦ.pos.le)
  have hbd : fderiv ℝ (fun p => -H p) (point 0 b 0) (point 0 1 0) < 0 := by
    rw [show (fun p => -H p) = -H from rfl, fderiv_neg, neg_apply, neg_lt_zero]
    exact pos_of_mul_neg_right (hrate b (Or.inr rfl)) hΦ.neg.le
  obtain ⟨bot, δ₂, hδ₂, hb0, hbs, hbg⟩ := exists_zero_graph Φ.open_source hH.neg
    (hΦ.segment_subset b ⟨le_rfl, hab⟩) (by simp [H, (hΦ.ends b (Or.inr rfl)).1]) hbd
  -- a margin within which the chart and the negative signs hold
  have hline : Continuous fun v : ℝ => point 0 v 0 :=
    (contDiff_point (n := ∞) contDiff_const contDiff_id contDiff_const).continuous
  have hmargin : ∀ v₀ ∈ Icc b a, ∀ᶠ v in 𝓝 v₀, point 0 v 0 ∈ Φ.source := fun v₀ hv₀ =>
    hline.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds (hΦ.segment_subset v₀ hv₀))
  obtain ⟨δ₃, hδ₃, hδ₃a⟩ := Metric.eventually_nhds_iff.1 (hmargin a ⟨hab, le_rfl⟩)
  obtain ⟨δ₄, hδ₄, hδ₄b⟩ := Metric.eventually_nhds_iff.1 (hmargin b ⟨le_rfl, hab⟩)
  have hp : 0 < min (min δ₁ δ₂) (min (min δ₃ δ₄) (min a (-b))) :=
    lt_min (lt_min hδ₁ hδ₂) (lt_min (lt_min hδ₃ hδ₄) (lt_min hΦ.pos (neg_pos.2 hΦ.neg)))
  refine ⟨_, top, bot, div_pos hp three_pos, fun δ hδ => ?_⟩
  obtain ⟨hδ0, hδle⟩ := hδ
  have h : ∀ x, min (min δ₁ δ₂) (min (min δ₃ δ₄) (min a (-b))) ≤ x → 2 * δ < x := fun x h1 => by
    linarith
  have h1 : 2 * δ ≤ δ₁ := (h δ₁ (by simp)).le
  have h2 : 2 * δ ≤ δ₂ := (h δ₂ (by simp)).le
  have h3 : 2 * δ < δ₃ := h _ (by simp)
  have h4 : 2 * δ < δ₄ := h _ (by simp)
  have h5 : 2 * δ < a := h _ (by simp)
  have h6 : 2 * δ < -b := h _ (by simp)
  -- what holds for all small `u`, and all small `(u, w)`
  have hbox : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)),
      ∀ v ∈ Icc (b - 2 * δ) (a + 2 * δ), point q.1 v q.2 ∈ Φ.source := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun v hv => ?_
    have hc : Continuous fun q : (ℝ × ℝ) × ℝ => point q.1.1 q.2 q.1.2 :=
      (contDiff_point (n := ∞) (contDiff_fst.comp contDiff_fst) contDiff_snd
        (contDiff_snd.comp contDiff_fst)).continuous
    refine hc.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds ?_)
    rcases le_or_gt v b with hvb | hvb
    · exact hδ₄b (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1])
    · rcases le_or_gt a v with hva | hva
      · exact hδ₃a (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv.2])
      · exact hΦ.segment_subset v ⟨hvb.le, hva.le⟩
  have hmid : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ v ∈ Icc (b + δ) (a - δ),
      0 < P.height (Φ (point u v 0)) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun v hv => ?_
    have hc : Continuous fun q : ℝ × ℝ => point q.1 q.2 0 :=
      (contDiff_point (n := ∞) contDiff_fst contDiff_snd contDiff_const).continuous
    have hvi : v ∈ Ioo b a := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    exact (ContinuousAt.comp (x := ((0 : ℝ), v)) (f := fun q : ℝ × ℝ => point q.1 q.2 0)
      (hH.continuousOn.continuousAt (Φ.open_source.mem_nhds
        (hΦ.segment_subset v (Ioo_subset_Icc_self hvi))))
        hc.continuousAt).preimage_mem_nhds (Ioi_mem_nhds (hΦ.height_pos v hvi))
  have hsneg : ∀ (g : ℝ → ℝ), (∀ᶠ u in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ g u) →
      (g 0 = a ∨ g 0 = b) → ∀ᶠ u in 𝓝 (0 : ℝ), s (Φ (point u (g u) 0)) < 0 := by
    intro g hg hg0
    have hsrc : point 0 (g 0) 0 ∈ Φ.source := hΦ.segment_subset _ (by
      rcases hg0 with e | e <;> rw [e]
      · exact ⟨hab, le_rfl⟩
      · exact ⟨le_rfl, hab⟩)
    have hc : ContinuousAt (fun u => point u (g u) 0) 0 := by
      have hp : Continuous fun q : ℝ × ℝ => point q.1 q.2 0 :=
        (contDiff_point (n := ∞) contDiff_fst contDiff_snd contDiff_const).continuous
      exact hp.continuousAt.comp (continuousAt_id.prodMk hg.self_of_nhds.continuousAt)
    exact ((hs.continuousAt.comp (Φ.continuousAt hsrc)).comp_of_eq hc rfl).preimage_mem_nhds
      (Iio_mem_nhds (hΦ.ends _ hg0).2.2)
  obtain ⟨ρ, hρ, hρall⟩ := Metric.eventually_nhds_iff.1 (hts.and (hbs.and
    ((htg δ ⟨hδ0, by linarith⟩).and ((hbg δ ⟨hδ0, by linarith⟩).and
      (((htg (2 * δ) ⟨by linarith, h1⟩).and (hbg (2 * δ) ⟨by linarith, h2⟩)).and (hmid.and
        ((hsneg top hts (Or.inl ht0)).and (hsneg bot hbs (Or.inr hb0)))))))))
  obtain ⟨ρ', hρ', hρbox⟩ := Metric.eventually_nhds_iff.1 hbox
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min ρ (ρ' / 2) from
    lt_min hρ (half_pos hρ'))] with σ hσ
  have hσρ : σ < ρ := hσ.2.trans_le (min_le_left _ _)
  have hσ' : 2 * σ < ρ' := by linarith [hσ.2.trans_le (min_le_right ρ (ρ' / 2))]
  have hu : ∀ u, |u| ≤ σ → _ := fun u hu => hρall (y := u) (by
    rw [Real.dist_eq, sub_zero]; exact hu.trans_lt hσρ)
  have hsrc : stripBox a b (2 * σ) (2 * δ) ⊆ Φ.source := fun p hp => by
    rw [← point_eta p]
    exact hρbox (y := (p 0, p 2)) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact max_lt (hp.1.trans_lt hσ') (hp.2.2.2.trans_lt hσ')) (p 1) ⟨hp.2.1, hp.2.2.1⟩
  refine ⟨hΦ, hσ.1, ⟨hδ0, h5, h6⟩, hsrc, ⟨ht0, hb0⟩, fun u huσ => ?_, fun u huσ v hv => ?_,
    fun u v huσ hv hv' => ?_, fun u huσ => ?_⟩
  · obtain ⟨t1, t2, t3, t4, -⟩ := hu u huσ
    exact ⟨t1, t2, t3.1, t4.1⟩
  · obtain ⟨-, -, t3, t4, -, -, t6, t7⟩ := hu u huσ
    have hz : P.height (Φ (point u v 0)) = 0 := by
      rcases hv with rfl | rfl
      · exact t3.2.1
      · simpa [H] using t4.2.1
    have hmem : point u v 0 ∈ stripBox a b (2 * σ) (2 * δ) := by
      refine ⟨huσ.trans (by linarith [hσ.1]), ?_, ?_, by simp [hσ.1.le]⟩ <;>
        rcases hv with rfl | rfl <;> simp only [point_one] <;>
        linarith [(abs_lt.1 t3.1).1, (abs_lt.1 t3.1).2, (abs_lt.1 t4.1).1, (abs_lt.1 t4.1).2,
          hΦ.pos, hΦ.neg]
    refine ⟨hz, (hΦ.sheet_iff _ (hsrc hmem) hz.ge).2 rfl, ?_⟩
    rcases hv with rfl | rfl
    · exact t6
    · exact t7
  · obtain ⟨-, -, ⟨tt, -⟩, ⟨bb, -⟩, ⟨⟨-, -, ttv⟩, -, -, bbv⟩, tm, -⟩ := hu u huσ
    obtain ⟨t1, t2⟩ := abs_lt.1 tt
    obtain ⟨b1, b2⟩ := abs_lt.1 bb
    rcases lt_trichotomy v (b + δ) with hlow | hlow | hlow
    · obtain ⟨e1, e2, -⟩ := bbv v (abs_le.2 ⟨by linarith, by linarith⟩)
      simp only [Left.neg_pos_iff, neg_eq_zero, H] at e1 e2
      refine ⟨⟨fun h => ⟨?_, by linarith⟩, fun h => ?_⟩, ⟨fun h => ⟨?_, by linarith⟩, fun h => ?_⟩⟩
      · by_contra! hle
        rcases hle.lt_or_eq with hlt | heq
        · linarith [e1.2 hlt]
        · linarith [e2.2 heq]
      · rcases lt_trichotomy (P.height (Φ (point u v 0))) 0 with hn | hn | hn
        · linarith [e1.1 hn, h.1]
        · linarith [e2.1 hn, h.1]
        · exact hn
      · by_contra! hle
        linarith [e1.2 hle]
      · by_contra! hle
        linarith [e1.1 hle, h.1]
    · have := tm v ⟨hlow.ge, by linarith⟩
      exact ⟨iff_of_true this ⟨by linarith, by linarith⟩,
        iff_of_true this.le ⟨by linarith, by linarith⟩⟩
    · rcases le_or_gt v (a - δ) with hhigh | hhigh
      · have := tm v ⟨hlow.le, hhigh⟩
        exact ⟨iff_of_true this ⟨by linarith, by linarith⟩,
          iff_of_true this.le ⟨by linarith, by linarith⟩⟩
      · obtain ⟨e1, e2, -⟩ := ttv v (abs_le.2 ⟨by linarith, by linarith⟩)
        simp only [H] at e1 e2
        refine ⟨⟨fun h => ⟨by linarith, e1.1 h⟩, fun h => e1.2 h.2⟩, ⟨fun h => ⟨by linarith, ?_⟩,
          fun h => ?_⟩⟩
        · rcases h.lt_or_eq with hp | hp
          · exact (e1.1 hp).le
          · exact (e2.1 hp.symm).le
        · rcases h.2.lt_or_eq with hp | hp
          · exact (e1.2 hp).le
          · exact (e2.2 hp).ge
  · obtain ⟨-, -, ⟨tt, -, ttv⟩, ⟨bb, -, bbv⟩, -⟩ := hu u huσ
    have e2 := (bbv (bot u) bb.le).2.2
    rw [show (fun p => -H p) = -H from rfl, fderiv_neg, neg_apply, neg_lt_zero] at e2
    exact ⟨(ttv (top u) tt.le).2.2, e2⟩

namespace IsStrip

variable (S : G.IsStrip z a b Φ σ δ top bot)
include S

/-- A point over the strip is in the box. -/
theorem mem_box {u v w : ℝ} (hu : |u| ≤ σ) (hv : b - δ ≤ v) (hv' : v ≤ a + δ) (hw : |w| ≤ σ) :
    point u v w ∈ Φ.source :=
  S.box_subset (stripBox_mono (by linarith [S.width_pos]) (by linarith [S.margin.1])
    (show point u v w ∈ stripBox a b σ δ from ⟨hu, hv, hv', hw⟩))

/-- On the part of the plane in the side the differential of `Im φ` kills the plane. -/
theorem fderiv_im_eq_zero (hφ : P.IsSheet φ) {u v : ℝ} (hu : |u| < σ)
    (hv : v ∈ Icc (bot u) (top u)) (x y : ℝ) :
    fderiv ℝ (fun p => (φ (Φ p)).im) (point u v 0) (point x y 0) = 0 := by
  obtain ⟨-, -, hta, hbb⟩ := S.graph u hu.le
  have hgap : bot u < top u := by
    linarith [(abs_lt.1 hta).1, (abs_lt.1 hbb).2, S.margin.2.1, S.margin.2.2, S.pos, S.neg]
  have hmem : ∀ w ∈ Icc (bot u) (top u), b - δ < w ∧ w < a + δ := fun w hw =>
    ⟨by linarith [(abs_lt.1 hbb).1, hw.1], by linarith [(abs_lt.1 hta).2, hw.2]⟩
  have hsrc : ∀ w ∈ Icc (bot u) (top u), point u w 0 ∈ Φ.source := fun w hw =>
    S.mem_box hu.le (hmem w hw).1.le (hmem w hw).2.le (by simp [S.width_pos.le])
  set J := fun p => (φ (Φ p)).im
  have hJ : ContDiffOn ℝ ∞ J Φ.source := S.toIsBranchChart.contDiffOn_comp hφ.contMDiff_im
  have hint : ∀ w ∈ Ioo (bot u) (top u), fderiv ℝ J (point u w 0) (point x y 0) = 0 := by
    intro w hw
    have hwm := hmem w (Ioo_subset_Icc_self hw)
    have hd : HasDerivAt (fun t : ℝ => point (u + x * t) (w + y * t) 0) (point x y 0) 0 := by
      have hpi : HasDerivAt (fun t => ![u + x * t, w + y * t, 0]) ![x, y, 0] 0 :=
        hasDerivAt_pi.2 fun i => by
          fin_cases i
          · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul x).const_add u
          · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul y).const_add w
          · exact hasDerivAt_const (0 : ℝ) 0
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hpi
    have hpos : ∀ᶠ p in 𝓝 (point u w 0), p ∈ Φ.source ∧ 0 < P.height (Φ p) :=
      Filter.Eventually.and (Φ.open_source.mem_nhds (hsrc w (Ioo_subset_Icc_self hw)))
        ((P.isCompactSide.contMDiff.continuous.continuousAt.comp
          (Φ.continuousAt (hsrc w (Ioo_subset_Icc_self hw)))).preimage_mem_nhds
            (Ioi_mem_nhds (((S.height_iff u w hu.le (by linarith [hwm.1, S.margin.1])
            (by linarith [hwm.2, S.margin.1])).1).2 hw)))
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), J (point (u + x * t) (w + y * t) 0) = 0 := by
      have ht0 : Tendsto (fun t : ℝ => point (u + x * t) (w + y * t) 0) (𝓝 0)
          (𝓝 (point u w 0)) := by simpa using hd.continuousAt.tendsto
      filter_upwards [ht0.eventually hpos] with t ⟨ht, ht'⟩
      simp [J, (S.sheet_iff _ ht ht'.le).2 rfl]
    exact (((hJ.differentiableOn (by simp)).differentiableAt (Φ.open_source.mem_nhds
      (hsrc w (Ioo_subset_Icc_self hw)))).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
        |>.congr_of_eventuallyEq (hev.mono fun t ht => ht.symm)).unique
          (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hc : ContinuousOn (fun w => fderiv ℝ J (point u w 0) (point x y 0))
      (Icc (bot u) (top u)) := by
    refine (((hJ.continuousOn_fderiv_of_isOpen Φ.open_source (by simp)).clm_apply
      continuousOn_const).comp (Continuous.continuousOn ?_) hsrc)
    exact (contDiff_point (n := ∞) contDiff_const contDiff_id contDiff_const).continuous
  exact Set.EqOn.of_subset_closure (g := fun _ => (0 : ℝ)) hint hc continuousOn_const
    Ioo_subset_Icc_self (closure_Ioo hgap.ne).ge hv

end IsStrip

end Canon.Sutured.SheetFlow
