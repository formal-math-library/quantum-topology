/-
Every spine has a frame.
-/
import Canon.DGGPR.SpineHandlebody
import Canon.Homfly.GraphBasis.Proofs.Spanning.FrameEnds
import Canon.Homfly.GraphBasis.Proofs.Spine.Interface
import Canon.Lemmas.SkeinStructure.GraphBasis.LateralShrink

/-!
# Frames exist

The cuts are narrower than their tubes.  The neighbourhood of a spine consists of the middles of
the columns and of the middles of the tubes, without the ends of the columns outside these and
without the shells of the tubes round the cuts.

## Main results

* `SkeinStructure.GraphBasis.exists_spineFrame`: every spine has a frame.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set Filter Metric
open TangleB (revParam_revParam)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

/-- The column of a smaller width is the shrunk one. -/
theorem framedColumn_lateralShrink (γ ν : ℝ → ℝ × ℝ × ℝ) (l w : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    framedColumn γ ν (l * w) f p = framedColumn γ ν w f (lateralShrink l p) := by
  simp only [framedColumn, Function.comp_apply, columnScale, lateralShrink]
  ring_nf

/-- Closed cylinders over the square are compact. -/
theorem isCompact_cylinder (a b : ℝ) :
    IsCompact {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ unitSquare ∧ p.2.2 ∈ Icc a b} := by
  have : {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ unitSquare ∧ p.2.2 ∈ Icc a b} =
      Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc a b) := Set.ext fun _ => and_assoc
  rw [this]
  exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

/-- The shrunk closed square is in the closed square. -/
theorem lateralShrink_mem_unitSquare {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) {p : ℝ × ℝ × ℝ}
    (hp : (p.1, p.2.1) ∈ unitSquare) : ((lateralShrink l p).1, (lateralShrink l p).2.1) ∈
      unitSquare := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [lateralShrink] <;> nlinarith

/-- The shrunk open square is the open square of size `l` about the centre. -/
theorem lateralShrink_mem_inner {l : ℝ} (hl : 0 < l) {p : ℝ × ℝ × ℝ} :
    (|(lateralShrink l p).1 - 1 / 2| < l / 2 ∧ |(lateralShrink l p).2.1 - 1 / 2| < l / 2) ↔
      (p.1, p.2.1) ∈ openSquare := by
  simp only [lateralShrink, add_sub_cancel_left, abs_mul, abs_of_pos hl, openSquare, mem_prod,
    mem_Ioo]
  have key : ∀ x : ℝ, l * |x - 1 / 2| < l / 2 ↔ 0 < x ∧ x < 1 := fun x => by
    rw [show l / 2 = l * (1 / 2) by ring, mul_lt_mul_iff_right₀ hl, abs_lt]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [key, key]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C} {M : DecoratedCobordism DecoratedSurface.empty S}

/-- The middle of a cut is in its column. -/
theorem cutCore_subset_cutBox (b : SpineCut M) : cutCore M b ⊆ cutBox M b :=
  fun _ h => ⟨⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.1.2⟩, Or.inr h.2⟩

/-- The middle of a cut is open. -/
theorem isOpen_cutCore (b : SpineCut M) : IsOpen (cutCore M b) := by
  have h : IsOpen (cutInterval M b) := by
    unfold cutInterval
    split_ifs <;> exact isOpen_Ioo
  exact ((isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_fst.prodMk continuous_snd.fst)).inter
    (h.preimage continuous_snd.snd)

/-- **Every spine has a frame.** -/
theorem exists_spineFrame (hM : M.graph.IsSpine) : Nonempty (SpineFrame M) := by
  classical
  have hlegs : ∀ c, M.graph.diagram.graph.legs c false = [] := 
    IsSpine.legs_bottom hM
  obtain ⟨K⟩ := exists_vertexRegions hlegs
  obtain ⟨f, g, ht⟩ := exists_frameTimes hlegs (δ := K.δ)
    ⟨K.δ_pos, K.δ_lt.trans (by norm_num)⟩ K.η_lt K.low_high
  obtain ⟨W, N, hW, hNo, hNinj, hNdet, hbox, happart⟩ := exists_wideCuts ht
  obtain ⟨region, regionDom, hvert, hchart, hdisj, heax, hesup, heshape⟩ := exists_edgeColumns K ht
  have hfm : ∀ b, StrictMono (f b) := fun b => strictMono_of_deriv_pos (ht.cut_smooth b).2
  -- the tubes
  set wide : SpineCut M → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun b =>
    framedColumn (orientedStrand M.graph.diagram b.1.1) (orientedFraming M.graph.diagram b.1.1)
      (W b) (f b) with hwide
  have hwc : ∀ b, Continuous (wide b) := fun b =>
    (contDiff_strandTube contDiff_orientedStrand contDiff_orientedFraming).continuous.comp
      (contDiff_columnScale (ht.cut_smooth b).1).continuous
  have hwax : ∀ b z, wide b (1 / 2, 1 / 2, z) = orientedStrand M.graph.diagram b.1.1 (f b z) :=
    fun b z => by
      show framedColumn _ _ _ _ _ = _
      rw [framedColumn, Function.comp_apply, columnScale_middle, strandTube_axis]
  have hwchart : ∀ b, IsChartInto (drawingSpace M) (cutBox M b)
      (columnScale (W b) (f b) ⁻¹' (N b ∩ strandTube (orientedStrand M.graph.diagram b.1.1)
        (orientedFraming M.graph.diagram b.1.1) ⁻¹' drawingSpace M)) (wide b) := fun b =>
    isChartInto_framedColumn contDiff_orientedStrand contDiff_orientedFraming
      (isOpen_drawingSpace M) (hNo b) (hNinj b)
      (hNdet b) (hW b) (ht.cut_smooth b).1 (ht.cut_smooth b).2
      (fun p hp => (hbox b p hp.1 (cutHeights_subset b hp.2)).1)
      fun p hp => (hbox b p hp.1 (cutHeights_subset b hp.2)).2.2 hp.2
  have hwinj : ∀ b, ∀ p q : ℝ × ℝ × ℝ, (p.1, p.2.1) ∈ unitSquare →
      p.2.2 ∈ Icc (cutEnd M b false) (cutEnd M b true) → (q.1, q.2.1) ∈ unitSquare →
      q.2.2 ∈ Icc (cutEnd M b false) (cutEnd M b true) → wide b p = wide b q → p = q :=
    fun b p q hp hp' hq hq' e => columnScale_injective (hW b).ne' (hfm b)
      (hNinj b (hbox b p hp hp').1 (hbox b q hq hq').1 e)
  set Wid : SpineCut M → Set (ℝ × ℝ × ℝ) := fun b => wide b '' cutCore M b with hWid
  have hWido : ∀ b, IsOpen (Wid b) := fun b =>
    isOpen_image_of_det3_pos (hwchart b).1 (hwchart b).2.2.1 (hwchart b).2.2.2.2.2
      (isOpen_cutCore b) ((cutCore_subset_cutBox b).trans (hwchart b).2.1)
  -- the middles of the columns
  have hmid : middleBox K.δ ⊆ column := fun p hp =>
    ⟨⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2⟩,
      by linarith [hp.2.1, K.δ_pos], by linarith [hp.2.2, K.δ_pos]⟩
  have hRinj : ∀ R R' : SpineRegion M, ∀ p ∈ column, ∀ q ∈ column,
      region R p = region R' q → R = R' ∧ p = q := fun R R' p hp q hq e => by
    have hR : R = R' := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hne) ⟨p, hp, rfl⟩ ⟨q, hq, e.symm⟩
    subst hR
    exact ⟨rfl, (hchart R).2.2.2.1 ((hchart R).2.1 hp) ((hchart R).2.1 hq) e⟩
  set Bad : Set (ℝ × ℝ × ℝ) :=
    ⋃ R : SpineRegion M, (region R '' (column \ middleBox K.δ) \ ⋃ b, Wid b) with hBad
  have hBadc : IsClosed Bad := (isCompact_iUnion fun R =>
    (((isCompact_column.diff (isOpen_middleBox _)).image_of_continuousOn
      ((hchart R).2.2.1.continuousOn.mono (sdiff_subset.trans (hchart R).2.1))).diff
        (isOpen_iUnion hWido))).isClosed
  set Good : Set (ℝ × ℝ × ℝ) :=
    ((⋃ R : SpineRegion M, region R '' middleBox K.δ) ∪ ⋃ b, Wid b) \ Bad with hGood
  have hGoodo : IsOpen Good := ((isOpen_iUnion fun R => isOpen_image_of_det3_pos (hchart R).1
    (hchart R).2.2.1 (hchart R).2.2.2.2.2 (isOpen_middleBox _)
      (hmid.trans (hchart R).2.1)).union (isOpen_iUnion hWido)).sdiff hBadc
  have hGmid : ∀ R, ∀ p ∈ middleBox K.δ, region R p ∈ Good := fun R p hp => by
    refine ⟨Or.inl (mem_iUnion.2 ⟨R, p, hp, rfl⟩), fun h => ?_⟩
    obtain ⟨R', ⟨q, ⟨hq, hqm⟩, e⟩, -⟩ := mem_iUnion.1 h
    exact hqm ((hRinj R' R q hq p (hmid hp) e).2 ▸ hp)
  have hGwid : ∀ b, ∀ x ∈ Wid b, x ∈ Good := fun b x hx =>
    ⟨Or.inr (mem_iUnion.2 ⟨b, hx⟩), fun h => by
      obtain ⟨R', -, h'⟩ := mem_iUnion.1 h
      exact h' (mem_iUnion.2 ⟨b, hx⟩)⟩
  have hlegmid : ∀ c i, ∀ t ∈ Ico 0 (K.low c i),
      ∃ p ∈ middleBox K.δ, region (.inl c) p = legPoint M c i t := fun c i t hti => by
    obtain ⟨p, hp, e⟩ := K.leg_middle c i t hti
    exact ⟨p, hp, by rw [hvert c, e]⟩
  -- the widths of the cuts
  have hlam : ∀ b : SpineCut M, ∃ l, 0 < l ∧ l ≤ 1 ∧ ∀ p : ℝ × ℝ × ℝ, (p.1, p.2.1) ∈ unitSquare →
      p.2.2 ∈ Icc (-1 : ℝ) 2 → p.2.2 ∉ cutInterval M b → wide b (lateralShrink l p) ∈ Good := by
    intro b
    have hIo : IsOpen (cutInterval M b) := by
      unfold cutInterval
      split_ifs <;> exact isOpen_Ioo
    have hCc : IsCompact ((fun z => ((1 / 2 : ℝ), (1 / 2 : ℝ), z)) ''
        (Icc (-1 : ℝ) 2 \ cutInterval M b)) :=
      (isCompact_Icc.diff hIo).image (by fun_prop)
    obtain ⟨r, hr, hsub⟩ := hCc.exists_thickening_subset_open (hGoodo.preimage (hwc b)) (by
      rintro _ ⟨z, ⟨hz, hzn⟩, rfl⟩
      rw [mem_preimage, hwax]
      rcases ht.cut_rest b z hz hzn with ⟨c, i, t, hti, e⟩ | ⟨z', hz', e⟩
      · obtain ⟨p, hp, e'⟩ := hlegmid c i t ⟨hti.1.le, hti.2⟩
        rw [e, ← e']
        exact hGmid _ p hp
      · rw [e, ← heax]
        exact hGmid _ _ ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, hz'⟩)
    refine ⟨min 1 r, lt_min one_pos hr, min_le_left _ _, fun p hp hz hzn => hsub ?_⟩
    refine mem_thickening_iff.2 ⟨(1 / 2, 1 / 2, p.2.2), ⟨p.2.2, ⟨hz, hzn⟩, rfl⟩, ?_⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    have h5 : 0 < min 1 r := lt_min one_pos hr
    have h6 := min_le_right 1 r
    simp only [lateralShrink, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, max_lt_iff,
      add_sub_cancel_left]
    refine ⟨?_, ?_, hr⟩ <;> rw [abs_lt] <;> constructor <;> nlinarith
  choose l hl hl1 hlG using hlam
  set cut : SpineCut M → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun b =>
    framedColumn (orientedStrand M.graph.diagram b.1.1) (orientedFraming M.graph.diagram b.1.1)
      (l b * W b) (f b) with hcut
  have hcw : ∀ b p, cut b p = wide b (lateralShrink (l b) p) := fun b p =>
    framedColumn_lateralShrink _ _ _ _ _ _
  have hcax : ∀ b z, cut b (1 / 2, 1 / 2, z) = orientedStrand M.graph.diagram b.1.1 (f b z) :=
    fun b z => by
      show framedColumn _ _ _ _ _ = _
      rw [framedColumn, Function.comp_apply, columnScale_middle, strandTube_axis]
  -- the shells
  set Sh : SpineCut M → Set (ℝ × ℝ × ℝ) := fun b =>
    {p | (p.1, p.2.1) ∈ unitSquare ∧ p.2.2 ∈ Icc (cutEnd M b false) (cutEnd M b true)} \
      {p | |p.1 - 1 / 2| < l b / 2 ∧ |p.2.1 - 1 / 2| < l b / 2} with hSh
  set Shell : Set (ℝ × ℝ × ℝ) := ⋃ b, wide b '' Sh b with hShell
  have hShellc : IsClosed Shell := (isCompact_iUnion fun b => ((isCompact_cylinder _ _).diff
    ((isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
      (isOpen_lt (continuous_snd.fst.sub continuous_const).abs continuous_const))).image
        (hwc b)).isClosed
  set V : Set (ℝ × ℝ × ℝ) := (drawingSpace M ∩ Good) \ Shell with hV
  have hcutV : ∀ b, ∀ p ∈ cutBox M b, cut b p ∈ V ↔ (p.1, p.2.1) ∈ openSquare := by
    intro b p hp
    have hsq := lateralShrink_mem_unitSquare (hl b).le (hl1 b) hp.1
    have hz : (lateralShrink (l b) p).2.2 ∈ Icc (cutEnd M b false) (cutEnd M b true) :=
      cutHeights_subset b hp.2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hn
      exact h.2 (mem_iUnion.2 ⟨b, lateralShrink (l b) p,
        ⟨⟨hsq, hz⟩, fun h' => hn ((lateralShrink_mem_inner (hl b)).1 h')⟩, (hcw b p).symm⟩)
    · rw [hcw]
      refine ⟨⟨(hbox b _ hsq hz).2.2 hp.2, ?_⟩, ?_⟩
      · by_cases hzI : p.2.2 ∈ cutInterval M b
        · refine hGwid b _ ⟨lateralShrink (l b) p, ⟨?_, hzI⟩, rfl⟩
          obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
          have := hl b
          have := hl1 b
          exact ⟨⟨by simp only [lateralShrink]; nlinarith, by simp only [lateralShrink]; nlinarith⟩,
            by simp only [lateralShrink]; nlinarith, by simp only [lateralShrink]; nlinarith⟩
        · rcases hp.2 with hp2 | hp2
          · exact hlG b p hp.1 hp2 hzI
          · exact absurd hp2 hzI
      · intro hS
        obtain ⟨b', q, ⟨⟨hq1, hq2⟩, hq3⟩, e⟩ := mem_iUnion.1 hS
        obtain rfl : b' = b := by
          by_contra hne
          exact happart b' b hne q _ hq1 hq2 hsq hz e
        obtain rfl := hwinj b' q _ hq1 hq2 hsq hz e
        exact hq3 ((lateralShrink_mem_inner (hl b')).2 h)
  -- a point of the neighbourhood in the middle of a tube is in the middle of the cut
  have hcore : ∀ b, ∀ x ∈ Wid b, x ∈ V → x ∈ cut b '' cutCore M b := by
    rintro b _ ⟨q, hq, rfl⟩ hx
    have hqc := cutCore_subset_cutBox b hq
    have hin : |q.1 - 1 / 2| < l b / 2 ∧ |q.2.1 - 1 / 2| < l b / 2 := by
      by_contra hn
      exact hx.2 (mem_iUnion.2 ⟨b, q, ⟨⟨hqc.1, cutHeights_subset b hqc.2⟩, hn⟩, rfl⟩)
    set p : ℝ × ℝ × ℝ :=
      (1 / 2 + (q.1 - 1 / 2) / l b, 1 / 2 + (q.2.1 - 1 / 2) / l b, q.2.2) with hp
    have hpq : lateralShrink (l b) p = q := by
      have := (hl b).ne'
      simp only [lateralShrink, hp, add_sub_cancel_left]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> field_simp <;> ring
    refine ⟨p, ⟨(lateralShrink_mem_inner (hl b)).1 (hpq.symm ▸ hin), hq.2⟩, ?_⟩
    rw [hcw, hpq]
  have hcore' : ∀ x ∈ V, (∃ R, x ∈ region R '' middleBox K.δ) ∨
      ∃ b, x ∈ cut b '' cutCore M b := fun x hx => by
    rcases hx.1.2.1 with h | h
    · exact Or.inl (mem_iUnion.1 h)
    · obtain ⟨b, hb⟩ := mem_iUnion.1 h
      exact Or.inr ⟨b, hcore b x hb hx⟩
  -- the spine is in the neighbourhood
  have hsupV : M.graph.diagram.support ∩ openCube ⊆ V := by
    rintro x ⟨hx, hcube⟩
    refine ⟨⟨⟨M.graph.support_subset_nhd ⟨hx, hcube⟩, hcube⟩, ?_⟩, fun hS => ?_⟩
    · rcases mem_support_iff_orientedStrand.1 hx with ⟨r, s, hs, rfl⟩ | ⟨c, q, hq, rfl⟩
      · rcases ht.covers r s (Or.inr hs) hcube with
          ⟨c, i, t, hti, e⟩ | ⟨b, z, hz, e⟩ | ⟨z, hz, e⟩
        · obtain ⟨p, hp, e'⟩ := hlegmid c i t hti
          rw [e, ← e']
          exact hGmid _ p hp
        · rw [e, ← hwax]
          exact hGwid b _ ⟨_, ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, hz⟩, rfl⟩
        · rw [e, ← heax]
          exact hGmid _ _ ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, hz⟩
      · rw [← K.plaque_eq c q hq, ← hvert c]
        refine hGmid _ _ ⟨⟨⟨by norm_num [RibbonDiagramB.square],
            by norm_num [RibbonDiagramB.square]⟩,
          show (0 : ℝ) < 1 / 4 + q.1 / 2 by linarith [hq.1.1],
          show 1 / 4 + q.1 / 2 < (1 : ℝ) by linarith [hq.1.2]⟩,
          show K.δ < 1 / 3 + q.2 / 3 by linarith [hq.2.1, K.δ_lt],
          show 1 / 3 + q.2 / 3 < 1 - K.δ by linarith [hq.2.2, K.δ_lt]⟩
    · obtain ⟨b, q, ⟨⟨hq1, hq2⟩, hq3⟩, rfl⟩ := mem_iUnion.1 hS
      obtain ⟨h1, h2⟩ := (hbox b q hq1 hq2).2.1 hx
      exact hq3 ⟨by rw [h1, sub_self, abs_zero]; linarith [hl b],
        by rw [h2, sub_self, abs_zero]; linarith [hl b]⟩
  -- near a free base
  have hfree : ∀ b : SpineCut M, M.graph.diagram.graph.IsFree b.1 →
      ∃ a ∈ M.graph.top.pts, ∃ c₀ > (0 : ℝ),
        orientedStrand M.graph.diagram b.1.1 (level (b.1.2 == M.graph.diagram.graph.dir b.1.1)) =
          (a.1.1, a.1.2, 1) ∧
        ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), ∀ z ∈ cutHeights M b,
          |z - if b.1.2 = M.graph.diagram.graph.dir b.1.1 then 3 else -2| < r →
            (orientedStrand M.graph.diagram b.1.1 (f b z)).1 = a.1.1 ∧
            (orientedStrand M.graph.diagram b.1.1 (f b z)).2.1 = a.1.2 ∧
            orientedFraming M.graph.diagram b.1.1 (f b z) = (a.2.1.1, a.2.1.2, 0) ∧
            (deriv (orientedStrand M.graph.diagram b.1.1) (f b z)).1 = 0 ∧
            (deriv (orientedStrand M.graph.diagram b.1.1) (f b z)).2.1 = 0 ∧
            c₀ < |(deriv (orientedStrand M.graph.diagram b.1.1) (f b z)).2.2| ∧
            1 - η < (orientedStrand M.graph.diagram b.1.1 (f b z)).2.2 := by
    intro b hb
    obtain ⟨a, ha, θ, hθ, hend, hv⟩ := exists_freeEnd hb
    have he01 : level (b.1.2 == M.graph.diagram.graph.dir b.1.1) ∈ Icc (0 : ℝ) 1 := by
      cases b.1.2 == M.graph.diagram.graph.dir b.1.1 <;> norm_num [level]
    obtain ⟨-, -, -, -, -, hne⟩ := hv _ he01 (by rw [sub_self, abs_zero]; exact hθ.le)
    refine ⟨a, ha, |(deriv (orientedStrand M.graph.diagram b.1.1)
      (level (b.1.2 == M.graph.diagram.graph.dir b.1.1))).2.2| / 2, by positivity, hend,
      fun η hη => ?_⟩
    set ze : ℝ := if b.1.2 = M.graph.diagram.graph.dir b.1.1 then 3 else -2 with hze
    have hfe : f b ze = level (b.1.2 == M.graph.diagram.graph.dir b.1.1) := ht.cut_end b hb
    have hc := (ht.cut_smooth b).1.continuous
    have hd : Continuous fun z => (deriv (orientedStrand M.graph.diagram b.1.1) (f b z)).2.2 :=
      (((contDiff_infty_iff_deriv.1 contDiff_orientedStrand).2.continuous).comp hc).snd.snd
    have hs : Continuous fun z => (orientedStrand M.graph.diagram b.1.1 (f b z)).2.2 :=
      (contDiff_orientedStrand.continuous.comp hc).snd.snd
    have hev : ∀ᶠ z in 𝓝 ze, |f b z - f b ze| < θ ∧
        |(deriv (orientedStrand M.graph.diagram b.1.1) (f b ze)).2.2| / 2 <
          |(deriv (orientedStrand M.graph.diagram b.1.1) (f b z)).2.2| ∧
        1 - η < (orientedStrand M.graph.diagram b.1.1 (f b z)).2.2 := by
      refine ((hc.sub continuous_const).abs.tendsto ze).eventually_lt_const ?_ |>.and
        (((hd.abs.tendsto ze).eventually_const_lt ?_).and ((hs.tendsto ze).eventually_const_lt ?_))
      · simpa using hθ
      · refine half_lt_self (abs_pos.2 ?_)
        rw [hfe]
        exact hne
      · rw [hfe, hend]
        linarith
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨r, hr, fun z hz hzr => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hball (show dist z ze < r from hzr)
    have hI := cutHeights_subset b hz
    have hs01 : f b z ∈ Icc (0 : ℝ) 1 := ((ht.cut_arc b).mem_strandDomain
      ⟨(hfm b).monotone hI.1, (hfm b).monotone hI.2⟩).resolve_left (by simp [hb.1])
    rw [hfe] at h1 h2
    obtain ⟨k1, k2, k3, k4, k5, -⟩ := hv _ hs01 h1.le
    exact ⟨k1, k2, k3, k4, k5, h2, h3⟩
  have hends : ∀ b : SpineCut M, M.graph.diagram.graph.IsFree b.1 → ∀ r > (0 : ℝ),
      ∃ z₀ ∈ cutInterval M b, ∀ z ∈ cutHeights M b,
        (if b.1.2 = M.graph.diagram.graph.dir b.1.1 then z₀ ≤ z else z ≤ z₀) →
          |z - if b.1.2 = M.graph.diagram.graph.dir b.1.1 then 3 else -2| < r := by
    intro b hb r hr
    unfold cutHeights cutInterval
    rw [if_pos hb]
    by_cases hd : b.1.2 = M.graph.diagram.graph.dir b.1.1
    · simp only [if_pos hd]
      refine ⟨3 - min (r / 2) 1, ⟨by linarith [min_le_right (r / 2) 1],
        by linarith [lt_min (half_pos hr) one_pos]⟩, fun z hz hz0 => abs_lt.2 ?_⟩
      have := min_le_left (r / 2) 1
      rcases hz with hz | hz <;> constructor <;> linarith [hz.1, hz.2]
    · simp only [if_neg hd]
      refine ⟨-2 + min (r / 2) 1, ⟨by linarith [lt_min (half_pos hr) one_pos],
        by linarith [min_le_right (r / 2) 1]⟩, fun z hz hz0 => abs_lt.2 ?_⟩
      have := min_le_left (r / 2) 1
      rcases hz with hz | hz <;> constructor <;> linarith [hz.1, hz.2]
  refine ⟨{
    V := V
    δ := K.δ
    cut := cut
    cutDom := fun b => columnScale (l b * W b) (f b) ⁻¹' (N b ∩ strandTube
      (orientedStrand M.graph.diagram b.1.1)
      (orientedFraming M.graph.diagram b.1.1) ⁻¹' drawingSpace M)
    region := region
    regionDom := regionDom
    legFst := K.legFst
    legSnd := K.legSnd
    legSlope := K.legSlope
    δ_pos := K.δ_pos
    δ_lt := K.δ_lt
    isOpen_V := ((isOpen_drawingSpace M).inter hGoodo).sdiff hShellc
    V_subset := fun x hx => hx.1.1
    support_subset := hsupV
    tube_end := ?_
    cut_chart := ?_
    cut_mem := hcutV
    cut_disjoint := ?_
    cut_shape := ?_
    face_limit := ?_
    region_chart := hchart
    region_disjoint := hdisj
    region_capture := ?_
    cover := ?_
    edge_shape := heshape
    cut_meets := ?_
    plaque_eq := fun c q hq => by rw [hvert c]; exact K.plaque_eq c q hq
    leg_smooth := K.leg_smooth
    leg_attached := K.leg_attached
    leg_mem := K.leg_mem
    leg_order := K.leg_order
    leg_straight := K.leg_straight
    vertex_shape := fun col c => by rw [hvert c]; exact K.vertex_shape col c }⟩
  · -- the tubes at the marks
    intro a ha
    obtain ⟨b₀, hb₀, hstr⟩ := M.graph.diagram.boundary_covered true a ha
    set b : SpineCut M := ⟨b₀, fun h => absurd (hb₀.1.symm.trans h) (by simp)⟩ with hbdef
    obtain ⟨a', ha', c₀, hc₀, hend, hnear⟩ := hfree b hb₀
    have haa : a' = a := by
      refine M.graph.top.position_injective a' ha' a ha ?_
      have e : orientedStrand M.graph.diagram b.1.1
          (level (b.1.2 == M.graph.diagram.graph.dir b.1.1)) = (a.1.1, a.1.2, 1) := by
        rw [orientedStrand, ← revParam_level, revParam_revParam]
        exact hstr.trans (by rw [show level true = 1 from if_pos rfl])
      rw [hend] at e
      simp only [Prod.mk.injEq, and_true] at e
      exact Prod.ext e.1 e.2
    subst haa
    obtain ⟨r, hr, hnear⟩ := hnear 1 one_pos
    obtain ⟨z₁, hz₁, hz₁'⟩ := hends b hb₀ r hr
    set h : ℝ → ℝ := fun z => (orientedStrand M.graph.diagram b.1.1 (f b z)).2.2 with hh
    have hhc : Continuous h :=
      (contDiff_orientedStrand.continuous.comp (ht.cut_smooth b).1.continuous).snd.snd
    have hh1 : h z₁ < 1 := (ht.cut_open b z₁ (Or.inr hz₁)).2.2
    set v := a'.2.1 with hv
    have hn : 0 < v.1 ^ 2 + v.2 ^ 2 := by
      by_contra hcon
      exact M.graph.top.framing_ne_zero a' ha' (Prod.ext
        (show v.1 = 0 by nlinarith [sq_nonneg v.1, sq_nonneg v.2])
        (show v.2 = 0 by nlinarith [sq_nonneg v.1, sq_nonneg v.2]))
    have hw : 0 < l b * W b := mul_pos (hl b) (hW b)
    refine ⟨{q | |(q.1 - a'.1.1) * v.1 + (q.2 - a'.1.2) * v.2| <
        l b * W b / 2 * (v.1 ^ 2 + v.2 ^ 2) ∧
      |-(q.1 - a'.1.1) * v.2 + (q.2 - a'.1.2) * v.1| < l b * W b / 2 * (v.1 ^ 2 + v.2 ^ 2) * c₀},
      1 - h z₁, ?_, ?_, sub_pos.2 hh1, fun q hq z hz => ?_⟩
    · have hl₁ : Continuous fun q : ℝ × ℝ =>
          |(q.1 - a'.1.1) * v.1 + (q.2 - a'.1.2) * v.2| := by fun_prop
      have hl₂ : Continuous fun q : ℝ × ℝ =>
          |-(q.1 - a'.1.1) * v.2 + (q.2 - a'.1.2) * v.1| := by fun_prop
      exact (isOpen_lt hl₁ continuous_const).inter (isOpen_lt hl₂ continuous_const)
    · refine ⟨?_, ?_⟩ <;> simp <;> positivity
    rw [sub_sub_cancel] at hz
    obtain ⟨t, htI, hte, htz⟩ : ∃ t, t ∈ cutInterval M b ∧ h t = z ∧
        (if b.1.2 = M.graph.diagram.graph.dir b.1.1 then z₁ ≤ t else t ≤ z₁) := by
      have hze : h (if b.1.2 = M.graph.diagram.graph.dir b.1.1 then 3 else -2) = 1 := by
        show (orientedStrand _ _ (f b _)).2.2 = 1
        rw [ht.cut_end b hb₀, hend]
      revert hz₁
      unfold cutInterval
      rw [if_pos hb₀]
      by_cases hd : b.1.2 = M.graph.diagram.graph.dir b.1.1
      · rw [if_pos hd] at hze
        simp only [if_pos hd]
        intro hz₁
        obtain ⟨t, htt, e⟩ := intermediate_value_Ioo hz₁.2.le hhc.continuousOn
          (show z ∈ Ioo (h z₁) (h 3) from ⟨hz.1, hze.symm ▸ hz.2⟩)
        exact ⟨t, ⟨hz₁.1.trans htt.1, htt.2⟩, e, htt.1.le⟩
      · rw [if_neg hd] at hze
        simp only [if_neg hd]
        intro hz₁
        obtain ⟨t, htt, e⟩ := intermediate_value_Ioo' hz₁.1.le hhc.continuousOn
          (show z ∈ Ioo (h z₁) (h (-2)) from ⟨hz.1, hze.symm ▸ hz.2⟩)
        exact ⟨t, ⟨htt.1, htt.2.trans hz₁.2⟩, e, htt.2.le⟩
    obtain ⟨k1, k2, k3, k4, k5, k6, -⟩ :=
      hnear t (Or.inr htI) (hz₁' t (Or.inr htI) htz)
    set c := (deriv (orientedStrand M.graph.diagram b.1.1) (f b t)).2.2 with hc
    have hc0 : c ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at k6
      linarith
    obtain ⟨hq1, hq2⟩ := hq
    set n := v.1 ^ 2 + v.2 ^ 2 with hndef
    set X := ((q.1 - a'.1.1) * v.1 + (q.2 - a'.1.2) * v.2) / n with hX
    set Y := (-(q.1 - a'.1.1) * v.2 + (q.2 - a'.1.2) * v.1) / (c * n) with hY
    have hXb : |X| < l b * W b / 2 := by
      rw [hX, abs_div, abs_of_pos hn, div_lt_iff₀ hn]
      exact hq1
    have hYb : |Y| < l b * W b / 2 := by
      rw [hY, abs_div, abs_mul, abs_of_pos hn, div_lt_iff₀ (mul_pos (abs_pos.2 hc0) hn)]
      calc _ < l b * W b / 2 * n * c₀ := hq2
        _ ≤ l b * W b / 2 * n * |c| := mul_le_mul_of_nonneg_left k6.le (by positivity)
        _ = _ := by ring
    set p : ℝ × ℝ × ℝ := (1 / 2 + X / (l b * W b), 1 / 2 + Y / (l b * W b), t) with hp
    have hpo : (p.1, p.2.1) ∈ openSquare := by
      have key : ∀ Z, |Z| < l b * W b / 2 → 1 / 2 + Z / (l b * W b) ∈ Ioo (0 : ℝ) 1 :=
          fun Z hZ => by
        have h1 : |Z / (l b * W b)| < 1 / 2 := by
          rw [abs_div, abs_of_pos hw, div_lt_iff₀ hw]
          linarith
        obtain ⟨h2, h3⟩ := abs_lt.1 h1
        constructor <;> linarith
      exact ⟨key X hXb, key Y hYb⟩
    have hpb : p ∈ cutBox M b :=
      ⟨⟨Ioo_subset_Icc_self hpo.1, Ioo_subset_Icc_self hpo.2⟩, Or.inr htI⟩
    have he : cut b p = (q.1, q.2, z) := by
      have e1 : orientedStrand M.graph.diagram b.1.1 (f b t) = (a'.1.1, a'.1.2, z) :=
        Prod.ext k1 (Prod.ext k2 hte)
      have e2 : deriv (orientedStrand M.graph.diagram b.1.1) (f b t) = (0, 0, c) :=
        Prod.ext k4 (Prod.ext k5 rfl)
      show framedColumn _ _ _ _ p = _
      simp only [framedColumn, Function.comp_apply, columnScale, strandTube, hp,
        add_sub_cancel_left, mul_div_cancel₀ _ hw.ne', e1, e2, k3, cross3, Prod.smul_mk,
        Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
      refine ⟨?_, ?_, by ring⟩ <;> rw [hX, hY] <;> field_simp <;> rw [hndef] <;> ring
    exact he ▸ (hcutV b p hpb).2 hpo
  · -- the cuts are charts
    intro b
    refine isChartInto_framedColumn contDiff_orientedStrand contDiff_orientedFraming
      (isOpen_drawingSpace M) (hNo b)
      (hNinj b) (hNdet b) (mul_pos (hl b) (hW b)) (ht.cut_smooth b).1 (ht.cut_smooth b).2
      (fun p hp => ?_) fun p hp => ?_
    · have := (hbox b _ (lateralShrink_mem_unitSquare (hl b).le (hl1 b) hp.1)
        (cutHeights_subset b hp.2)).1
      convert this using 1
      simp only [columnScale, lateralShrink]
      ring_nf
    · show cut b p ∈ _
      rw [hcw]
      exact (hbox b _ (lateralShrink_mem_unitSquare (hl b).le (hl1 b) hp.1)
        (cutHeights_subset b hp.2)).2.2 hp.2
  · -- the cuts are disjoint
    intro b b' hne
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨p', hp', e⟩ := hx'
    rw [hcw, hcw] at e
    exact happart b' b hne.symm _ _ (lateralShrink_mem_unitSquare (hl b').le (hl1 b') hp'.1)
      (cutHeights_subset b' hp'.2) (lateralShrink_mem_unitSquare (hl b).le (hl1 b) hp.1)
      (cutHeights_subset b hp.2) e
  · -- the shape at a cut
    intro col b
    refine shape_framedColumn (L := cutHeights M b) (mul_pos (hl b) (hW b)) (ht.cut_smooth b).1
      (ht.cut_smooth b).2 (fun t hti => (ht.cut_arc b).mem_strandDomain
        ⟨(hfm b).monotone (cutHeights_subset b hti).1,
          (hfm b).monotone (cutHeights_subset b hti).2⟩)
      (ht.cut_open b) (fun p hp hpz hs => ?_) col
    rw [framedColumn_lateralShrink] at hs
    obtain ⟨h1, h2⟩ := (hbox b _ (lateralShrink_mem_unitSquare (hl b).le (hl1 b) hp)
      (cutHeights_subset b hpz)).2.1 hs
    simp only [lateralShrink, add_eq_left, mul_eq_zero, (hl b).ne', false_or, sub_eq_zero] at h1 h2
    exact ⟨h1, h2⟩
  · -- a free cut tends to the face
    intro b hb η hη
    obtain ⟨a, -, c₀, -, -, hnear⟩ := hfree b hb
    obtain ⟨r, hr, hnear⟩ := hnear η hη
    obtain ⟨z₀, hz₀, hz₀'⟩ := hends b hb r hr
    refine ⟨z₀, hz₀, fun p hp hpz => ?_⟩
    obtain ⟨-, -, k3, k4, k5, -, k7⟩ := hnear _ hp.2 (hz₀' _ hp.2 hpz)
    show 1 - η < (strandTube _ _ (columnScale _ _ p)).2.2
    rw [columnScale, strandTube_height k4 k5 (by rw [k3])]
    exact k7
  · -- the columns meet the neighbourhood in middles
    intro R p hp hV
    by_cases hpm : p ∈ middleBox K.δ
    · exact Or.inl hpm
    · refine Or.inr ?_
      by_contra hn
      refine hV.1.2.2 (mem_iUnion.2 ⟨R, ⟨p, ⟨hp, hpm⟩, rfl⟩, fun h => ?_⟩)
      obtain ⟨b, hb⟩ := mem_iUnion.1 h
      exact hn ⟨b, hcore b _ hb hV⟩
  · -- everything is covered
    intro x hx
    rcases hcore' x hx with ⟨R, p, hp, rfl⟩ | h
    · exact Or.inl ⟨R, p, ⟨⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2⟩,
        by linarith [hp.2.1, K.δ_pos], by linarith [hp.2.2, K.δ_pos]⟩, rfl⟩
    · exact Or.inr h
  · -- the meetings
    intro b
    obtain ⟨t, hti, z, hz, hzd, e⟩ := ht.meets b
    exact ⟨t, hti, z, hz, hzd, by rw [hcax, heax, e]⟩

end SkeinStructure.GraphBasis

end
