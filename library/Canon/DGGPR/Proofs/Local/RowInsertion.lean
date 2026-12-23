/-
An expression inserted in a row of strands that a graph shows in the column of a chart.
-/
import Canon.DGGPR.Proofs.Local.BallStraighten
import Canon.DGGPR.Proofs.Local.BentColumn
import Canon.DGGPR.Proofs.Local.ChartDiffeo
import Canon.DGGPR.Proofs.Local.ColumnMaps
import Canon.DGGPR.Proofs.Local.Redraw
import Canon.Lemmas.RibbonGraph.InsertRow
import Canon.Lemmas.RibbonGraph.Surface.SquareTube

/-!
# Inserting an expression in a row of strands

A graph shows in the column of a chart a row of vertical strands, and the segment across the
strands at the middle height lies in the drawing.  Then every expression between two copies of
the row can be inserted: the strands are bent towards each other near the segment, the drawing
is straightened in a small box about the middle, and the expression is drawn there.

## Main definitions

* `DGGPR.Spanning.IsSegmentDrawn`: the segment across the strands lies in the drawing.

## Main results

* `DGGPR.Spanning.exists_rowInsertion`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Metric

noncomputable section

universe w v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C}

/-- Near the segment of half length `l` across the middle of the column the chart factors through
the drawing by `P`. -/
structure IsSegmentDrawn {B : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') B) (χ : ℝ × ℝ × ℝ → B.carrier) (l : ℝ)
    (P : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (V : Set (ℝ × ℝ × ℝ)) : Prop where
  /-- The map into the drawing is smooth. -/
  contDiff : ContDiff ℝ ∞ P
  /-- The neighbourhood is open. -/
  isOpen : IsOpen V
  /-- It contains the segment. -/
  segment : ∀ y ∈ Icc (1 / 2 - l) (1 / 2 + l), ((1 / 2 : ℝ), y, (1 / 2 : ℝ)) ∈ V
  /-- It lies in the slab of the column. -/
  subset_columnSlab : V ⊆ columnSlab
  /-- The map is injective there. -/
  injOn : InjOn P V
  /-- The map keeps the orientation there. -/
  det_pos : ∀ x ∈ V, 0 < det3 (fderiv ℝ P x (1, 0, 0)) (fderiv ℝ P x (0, 1, 0))
    (fderiv ℝ P x (0, 0, 1))
  /-- Its values are in the cube and the domain of the chart of the drawing. -/
  mem_nhd : ∀ x ∈ V, P x ∈ T.nhd ∧ P x ∈ openCube
  /-- The chart of the drawing after it is the chart of the column. -/
  chart_eq : ∀ (h : T.nhd.Nonempty), ∀ x ∈ V, T.chart h (P x) = χ x

/-- A thin box about a segment in an open set. -/
theorem exists_rowBox_subset {V : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V) {l : ℝ} (hl : 0 ≤ l)
    (hseg : ∀ y ∈ Icc (1 / 2 - l) (1 / 2 + l), ((1 / 2 : ℝ), y, (1 / 2 : ℝ)) ∈ V) :
    ∃ δ > (0 : ℝ), δ < 1 / 2 ∧ rowBox l δ ⊆ V := by
  have hc : IsCompact ((fun y : ℝ => ((1 / 2 : ℝ), y, (1 / 2 : ℝ))) ''
      Icc (1 / 2 - l) (1 / 2 + l)) := isCompact_Icc.image (by fun_prop)
  obtain ⟨δ₀, hδ₀, hsub⟩ := hc.exists_thickening_subset_open hV
    (image_subset_iff.2 fun y hy => hseg y hy)
  refine ⟨min δ₀ (1 / 2) / 2, by positivity, by linarith [min_le_right δ₀ (1 / 2)],
    fun x hx => hsub (mem_thickening_iff.2 ?_)⟩
  set δ := min δ₀ (1 / 2) / 2 with hδdef
  have hδ : δ < δ₀ := by linarith [min_le_left δ₀ (1 / 2), hδdef.le]
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hx
  have hδ0 : 0 < δ := by positivity
  refine ⟨(1 / 2, max (1 / 2 - l) (min x.2.1 (1 / 2 + l)), 1 / 2), ⟨_, ⟨le_max_left _ _,
    max_le (by linarith) (min_le_right _ _)⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hδ
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff, abs_le]
  refine ⟨⟨by linarith, by linarith⟩, ?_, by linarith, by linarith⟩
  rcases le_total x.2.1 (1 / 2 - l) with h | h
  · rw [min_eq_left (by linarith), max_eq_left h]
    exact ⟨by linarith, by linarith⟩
  · rcases le_total x.2.1 (1 / 2 + l) with h' | h'
    · rw [min_eq_left h', max_eq_right h]
      exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right h', max_eq_right (by linarith)]
      exact ⟨by linarith, by linarith⟩

/-- The drawing squeezed near the segment: a graph whose figure has the bent lines. -/
theorem IsSegmentDrawn.exists_squeezed {B : BordismB S.surface S'.surface}
    {T : CobordismGraph (S := S) (S' := S') B} {χ : ℝ × ℝ × ℝ → B.carrier} {l : ℝ}
    {P : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {V : Set (ℝ × ℝ × ℝ)} (hs : IsSegmentDrawn T χ l P V)
    (hplaque : ∀ w ∈ T.diagram.figure.2, ∀ q, w.1 q ∉ P '' V)
    (A' : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
    {L : Set (ℝ × ℝ × ℝ)} (hLc : IsCompact L) (hLV : L ⊆ V) (hfix : ∀ x ∉ L, A' x = x)
    (hdet : ∀ x, 0 < det3 (fderiv ℝ A' x (1, 0, 0)) (fderiv ℝ A' x (0, 1, 0))
      (fderiv ℝ A' x (0, 0, 1)))
    (H : B.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier)
    (hH : ∀ x ∈ V, H (χ x) = χ (A' x)) (hout : ∀ x ∉ χ '' L, H x = x) :
    ∃ T₂ : CobordismGraph (S := S) (S' := S') B, T₂.figure = T.figure.map H ∧
      T₂.nhd = T.nhd ∧ IsSegmentDrawn T₂ χ l P V ∧
      ∀ w ∈ T₂.diagram.figure.2, ∀ q, ∃ w₀ ∈ T.diagram.figure.2, w.1 q = w₀.1 q := by
  set Θ := relativeMap P (fun x => P (A' x)) V with hΘ
  have hA's : ContDiff ℝ ∞ A' := A'.contMDiff.contDiff
  have hA'V : MapsTo A' V V := fun x hx => by
    by_cases h : x ∈ L
    · refine hLV (by_contra fun hn => hn ?_)
      have e : A' x = x := A'.injective (hfix _ hn)
      rwa [e]
    · rwa [hfix x h]
  have hsm : ContDiff ℝ ∞ Θ :=
    (contDiff_relativeMap_space hs.contDiff hs.isOpen hs.injOn hs.det_pos hLc hLV
      (g := fun _ => ⇑A') (hA's.comp contDiff_snd) fun _ x hx => hfix x hx).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  have hinj : Function.Injective Θ :=
    relativeMap_injective_space hs.injOn hLV A'.injective hA'V hfix
  have hΘd := det3_relativeMap_pos hs.contDiff hs.isOpen hs.injOn hs.det_pos hLc hLV hfix hA's
    hA'V hsm hdet
  have hid : ∀ y ∉ P '' L, Θ y = y := fun y hy =>
    relativeMap_eq_self (fun x _ hx => by rw [hfix x hx]) hy
  have happ : ∀ x ∈ V, Θ (P x) = P (A' x) := fun x hx =>
    relativeMap_apply (Θ := fun x => P (A' x)) hs.injOn hx
  have hPL : IsCompact (P '' L) := hLc.image hs.contDiff.continuous
  have hPLc : P '' L ⊆ openCube := image_subset_iff.2 fun x hx => (hs.mem_nhd x (hLV hx)).2
  have hcube : ∀ y, Θ y ∈ openCube ↔ y ∈ openCube := fun y => by
    by_cases hy : y ∈ P '' L
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [happ x (hLV hx)]
      exact iff_of_true (hs.mem_nhd _ (hA'V (hLV hx))).2 (hs.mem_nhd x (hLV hx)).2
    · rw [hid y hy]
  have hN : ∀ y ∈ T.nhd, Θ y ∈ T.nhd := fun y hy => by
    by_cases hy' : y ∈ P '' L
    · obtain ⟨x, hx, rfl⟩ := hy'
      rw [happ x (hLV hx)]
      exact (hs.mem_nhd _ (hA'V (hLV hx))).1
    · rwa [hid y hy']
  have hface : ∃ δ > 0, ∀ p : ℝ × ℝ × ℝ, (p.2.2 ≤ δ ∨ 1 - δ ≤ p.2.2) → Θ p = p := by
    rcases (P '' L).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun p _ => hid p (h ▸ notMem_empty p)⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hPL.exists_isMinOn h continuous_snd.snd.continuousOn
      obtain ⟨x₁, hx₁, hmax⟩ := hPL.exists_isMaxOn h continuous_snd.snd.continuousOn
      refine ⟨min x₀.2.2 (1 - x₁.2.2) / 2,
        half_pos (lt_min (hPLc hx₀).2.1 (sub_pos.2 (hPLc hx₁).2.2)),
        fun p hp => hid p fun hpL => ?_⟩
      have h0 : x₀.2.2 ≤ p.2.2 := hmin hpL
      have h1 : p.2.2 ≤ x₁.2.2 := hmax hpL
      have := (hPLc hx₀).2.1
      have := (hPLc hx₁).2.2
      rcases hp with hp | hp <;>
        linarith [min_le_left x₀.2.2 (1 - x₁.2.2), min_le_right x₀.2.2 (1 - x₁.2.2)]
  have hpl : ∀ c, ∀ q ∈ unitSquare, Θ (T.diagram.plaque c q) = T.diagram.plaque c q ∧
      fderiv ℝ Θ (T.diagram.plaque c q) = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := fun c q hq => by
    have hn : T.diagram.plaque c q ∉ P '' L :=
      fun h => hplaque _ ⟨c, rfl⟩ ⟨q, hq⟩ (image_mono hLV h)
    have e : Θ =ᶠ[𝓝 (T.diagram.plaque c q)] id :=
      eventually_of_mem (hPL.isClosed.isOpen_compl.mem_nhds hn) fun y hy => hid y hy
    exact ⟨hid _ hn, by rw [e.fderiv_eq, fderiv_id]⟩
  obtain ⟨D, hD⟩ := T.diagram.exists_map hsm hinj.injOn hface (fun p _ hp => (hcube p).2 hp)
    (fun z hz => by
      obtain ⟨r, s, hs', a, ha, b, hb, c, rfl⟩ := hz
      have hli := LinearIndependent.pair_iff.1 (T.diagram.framing_independent r s hs')
      refine LinearIndependent.pair_iff.2 fun α β e => ?_
      rw [← map_smul, ← map_smul, ← map_add] at e
      have h0 := injective_of_det3_pos _ (hΘd _) (e.trans (map_zero _).symm)
      simp only [smul_add, smul_smul] at h0
      obtain ⟨h1, h2⟩ := hli (α * (a * outward (T.diagram.graph.dir r)) + β * c) (β * b)
        (by rw [add_smul]; linear_combination (norm := module) h0)
      have hβ : β = 0 := (mul_eq_zero.1 h2).resolve_right hb.ne'
      refine ⟨?_, hβ⟩
      rw [hβ, zero_mul, add_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_right (mul_ne_zero ha.ne' (outward_ne_zero _)))
    (fun c q hq => by rw [(hpl c q hq).2]; simp [det3])
    (fun c q hq => by rw [(hpl c q hq).2]; exact T.diagram.plaque_upward c q hq)
  have hcoup : ∀ w ∈ D.figure.2, ∀ q, ∃ w₀ ∈ T.diagram.figure.2, w.1 q = w₀.1 q := fun w hw q => by
    rw [hD] at hw
    obtain ⟨w₀, hw₀, rfl⟩ := hw
    obtain ⟨c, rfl⟩ := id hw₀
    exact ⟨_, hw₀, (hpl c q.1 q.2).1⟩
  have hsupp : D.support ∩ openCube ⊆ T.nhd := by
    refine CobordismGraph.support_inter_subset D (fun z hz hc => ?_) fun w hw q => ?_
    · rw [hD] at hz
      obtain ⟨z₀, hz₀, rfl⟩ := hz
      exact hN _ (T.mem_nhd_of_mem_figure hz₀ ((hcube _).1 hc))
    · obtain ⟨w₀, hw₀, e⟩ := hcoup w hw q
      exact e ▸ T.mem_nhd_of_mem_coupon hw₀ q
  refine ⟨T.redraw D hsupp, T.figure_redraw_map D hsupp hD (hsm.differentiable (by simp)) hcube hN
    H (fun h x hx => ?_), rfl,
    ⟨hs.contDiff, hs.isOpen, hs.segment, hs.subset_columnSlab, hs.injOn, hs.det_pos, hs.mem_nhd,
      hs.chart_eq⟩, hcoup⟩
  · by_cases hxV : x ∈ P '' V
    · obtain ⟨v, hv, rfl⟩ := hxV
      rw [happ v hv, hs.chart_eq h v hv, hs.chart_eq h _ (hA'V hv), hH v hv]
    · rw [hid x fun h' => hxV (image_mono hLV h'), hout]
      rintro ⟨v, hv, e⟩
      rw [← hs.chart_eq h v (hLV hv)] at e
      exact hxV ⟨v, hLV hv, T.injOn_chart h (hs.mem_nhd v (hLV hv)).1 hx e⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Numbers below all margins and distances of the points of a row. -/
theorem exists_squareWidth (X : FreeMonoidalCategory (C × Bool)) :
    ∃ w > (0 : ℝ), ∀ a ∈ (RibbonDiagramB.boundary X).pts, (w / 2 < a.1.2 ∧ a.1.2 < 1 - w / 2) ∧
      ∀ b ∈ (RibbonDiagramB.boundary X).pts, a ≠ b → w < |a.1.2 - b.1.2| := by
  have hev : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ a ∈ (RibbonDiagramB.boundary X).pts,
      (w / 2 < a.1.2 ∧ a.1.2 < 1 - w / 2) ∧
        ∀ b ∈ (RibbonDiagramB.boundary X).pts, a ≠ b → w < |a.1.2 - b.1.2| := by
    refine (RibbonDiagramB.boundary X).finite.eventually_all.2 fun a ha => ?_
    obtain ⟨h1, -, h2⟩ := RibbonDiagramB.boundary_point_shape ha
    refine (Filter.Eventually.and ?_ ?_).and
      ((RibbonDiagramB.boundary X).finite.eventually_all.2 fun b hb => ?_)
    · exact nhdsWithin_le_nhds ((isOpen_Iio.preimage (continuous_id.div_const 2)).mem_nhds
        (show (0 : ℝ) / 2 < a.1.2 by simpa using h2.1))
    · exact nhdsWithin_le_nhds ((isOpen_Ioi.preimage
        (continuous_const.sub (continuous_id.div_const 2))).mem_nhds
        (show a.1.2 < 1 - (0 : ℝ) / 2 by simpa using h2.2))
    · by_cases hab : a = b
      · exact Eventually.of_forall fun w hne => absurd hab hne
      · have hy : a.1.2 ≠ b.1.2 := fun e => hab ((RibbonDiagramB.boundary X).position_injective
          a ha b hb (Prod.ext (h1.trans (RibbonDiagramB.boundary_point_shape hb).1.symm) e))
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (abs_pos.2 (sub_ne_zero.2 hy)))]
          with w hw _ using hw
  obtain ⟨w, hw, hw'⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨w, hw', hw⟩

variable {W₀ : DecoratedCobordism S S'} {X : FreeMonoidalCategory (C × Bool)}
  {B : BordismB S.surface S'.surface} {χ : ℝ × ℝ × ℝ → B.carrier} {U : Set (ℝ × ℝ × ℝ)}
  {rest : BordismFigure C B.carrier} {n : ℤ}

/-- **An expression inserted in a row.** -/
theorem exists_rowInsertion
    (h : IsCubeFamilyIn (fun _ : Unit => W₀) (fun _ => RibbonDiagramB.id X) B χ U rest n)
    {l : ℝ} (hl : 0 ≤ l) (hl' : l < 1 / 2)
    (hlX : ∀ a ∈ (RibbonDiagramB.boundary X).pts, a.1.2 ∈ Icc (1 / 2 - l) (1 / 2 + l))
    (T : CobordismGraph (S := S) (S' := S') B)
    (hT : T.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure (RibbonDiagramB.id X)))
    {P : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {V : Set (ℝ × ℝ × ℝ)} (hs : IsSegmentDrawn T χ l P V)
    (hne : T.nhd.Nonempty) (E : RibbonDiagramB C X X) :
    ∃ (T' : CobordismGraph (S := S) (S' := S') B)
      (H : B.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier), CGP.IsBordismEquiv B B H ∧
      T'.figure = (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure E)).map H := by
  classical
  set c₀ : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 1 / 2) with hc₀
  have hU : columnSlab ⊆ U := columnSlab_subset_column.trans h.column_subset
  have hVU : V ⊆ U := hs.subset_columnSlab.trans hU
  obtain ⟨δ, hδ, hδ', hbox⟩ := exists_rowBox_subset hs.isOpen hl hs.segment
  -- no coupon of the drawing comes near the segment
  have hplaque : ∀ w ∈ T.diagram.figure.2, ∀ q, w.1 q ∉ P '' V := by
    rintro w hw q ⟨x, hx, e⟩
    have hmem : (T.chart hne ∘ w.1, w.2) ∈ T.figure.2 :=
      (T.mem_figure_snd_iff _).2 ⟨hne, w, hw, rfl, IsSameCoupon.refl _⟩
    rw [hT] at hmem
    rcases hmem with hr | ⟨v, hv, -⟩
    · refine h.rest_coupons _ hr q ⟨x, columnSlab_subset_column (hs.subset_columnSlab hx), ?_⟩
      show χ x = T.chart hne (w.1 q)
      rw [← e, hs.chart_eq hne x hx]
    · exact notMem_empty v ((congrArg Prod.snd (columnFigure_id X)).le hv)
  -- the balls
  have hc₀V : c₀ ∈ V := hs.segment (1 / 2) ⟨by linarith, by linarith⟩
  have hpl : IsClosed (⋃ c, T.diagram.plaque c '' unitSquare) :=
    (isCompact_iUnion fun c => (isCompact_Icc.prod isCompact_Icc).image
      (T.diagram.plaque_contDiff c).continuous).isClosed
  have hqpl : P c₀ ∉ ⋃ c, T.diagram.plaque c '' unitSquare := fun hm => by
    obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hm
    exact hplaque _ ⟨c, rfl⟩ ⟨q, hq⟩ ⟨c₀, hc₀V, e.symm⟩
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 (((T.isOpen_nhd.inter isOpen_openCube)).inter
    hpl.isOpen_compl) (P c₀) ⟨hs.mem_nhd c₀ hc₀V, hqpl⟩
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1
    (hs.isOpen.inter (isOpen_ball.preimage hs.contDiff.continuous)) c₀
    ⟨hc₀V, mem_ball_self hρ⟩
  set e := min (δ / 5) (r / 8) with he
  have hepos : 0 < e := lt_min (by linarith) (by linarith)
  have he4 : 4 * e < δ := by linarith [min_le_left (δ / 5) (r / 8)]
  obtain ⟨A, A', K, ⟨hK, hKs, hA, hA'⟩, ⟨hAd, hA'd⟩, hfig₁, hfig₂, hbent⟩ :=
    exists_columnSqueeze E hl hl' hlX hδ' hepos he4
  obtain ⟨H, hH, hHapp, hAU, hHout⟩ := exists_chartDiffeo h.isOpen h.contMDiffOn h.injOn
    h.preservesAt A hAd hK (hKs.trans hU) hA
  obtain ⟨H', -, hH'app, hA'U, hH'out⟩ := exists_chartDiffeo h.isOpen h.contMDiffOn h.injOn
    h.preservesAt A' hA'd (isCompact_rowBox l δ) (hbox.trans hVU) hA'
  obtain ⟨T₂, hT₂, hN₂, hs₂, hco₂⟩ := hs.exists_squeezed hplaque A' (isCompact_rowBox l δ)
    hbox hA' hA'd H' (fun x hx => hH'app x (hVU hx)) hH'out
  -- what avoids a compact part of the slab is not moved
  have hrest₁ : ∀ (L : Set (ℝ × ℝ × ℝ)), L ⊆ columnSlab →
      ∀ z ∈ rest.1, z.1 ∉ χ '' L := fun L hL z hz hm => h.rest_ribbons z hz (image_mono hL hm)
  have hrest₂ : ∀ (L : Set (ℝ × ℝ × ℝ)), L ⊆ columnSlab →
      ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' L := fun L hL w hw q hm =>
    h.rest_coupons w hw q (image_mono (hL.trans columnSlab_subset_column) hm)
  have hid₂ : (columnFigure (RibbonDiagramB.id X)).2 = ∅ := congrArg Prod.snd (columnFigure_id X)
  set N₀ := (columnFigure (RibbonDiagramB.id X)).map A' with hN₀
  have hN₀U : ∀ z ∈ N₀.1, z.1 ∈ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hA'U _ (hU hz.2)
  have hN₀2 : ∀ w, w ∉ N₀.2 := by
    rintro _ ⟨w, hw, rfl⟩
    exact notMem_empty w (hid₂ ▸ hw)
  have hfigT₂ : T₂.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ N₀ := by
    rw [hT₂, hT]
    exact map_sup_figureImage h.isOpen h.contMDiffOn (A'.contMDiff.contDiff.differentiable
      (by simp)) hA'U (isCompact_rowBox l δ) (hbox.trans hVU) H' hH'app hH'out rest
      (hrest₁ _ (hbox.trans hs.subset_columnSlab)) (hrest₂ _ (hbox.trans hs.subset_columnSlab))
      _ (fun z hz => hU hz.2) fun w hw => absurd (hid₂ ▸ hw) (notMem_empty w)
  -- straightening the drawing in a ball
  obtain ⟨g, Kg, hKg, hKgsub, hg, hgo, hgeq⟩ := exists_straighten_ball hr hρ hs.contDiff
    (hs.injOn.mono fun x hx => (hrsub hx).1) (fun x hx => hs.det_pos x (hrsub hx).1)
    fun x hx => (hrsub hx).2
  have hball : ∀ w ∈ T₂.diagram.figure.2, ∀ q, w.1 q ∉ ball (P c₀) ρ := fun w hw q hm => by
    obtain ⟨w₀, ⟨k, rfl⟩, e⟩ := hco₂ w hw q
    rw [e] at hm
    exact (hρsub hm).2 (mem_iUnion.2 ⟨k, q, q.2, rfl⟩)
  have hmove : T₂.IsDrawingMove g Kg :=
    ⟨hKg, fun x hx => (hρsub (hKgsub hx)).1.2,
      fun k q hq hm => hball _ ⟨k, rfl⟩ ⟨q, hq⟩ (hKgsub hm), hg, hgo⟩
  set T₃ := T₂.move hmove with hT₃
  have hfigT₃ : T₃.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ N₀ :=
    (CobordismGraph.figure_move hmove).trans hfigT₂
  have hD₃ : T₃.diagram.figure = T₂.diagram.figure.map g := by
    show (T₂.moveDiagram hmove).figure = _
    exact Diagram.figure_mapSpace ..
  -- the box
  set ε := ρ / r * e with hεdef
  have hε : 0 < ε := mul_pos (div_pos hρ hr) hepos
  set o := P c₀ - ε • c₀ with ho
  set O : Set (ℝ × ℝ × ℝ) := {p | ‖cubeScale e p - c₀‖ < r / 4} with hOdef
  have hOo : IsOpen O := isOpen_lt
    ((contDiff_cubeScale e).continuous.sub continuous_const).norm continuous_const
  have hcs : ∀ p, cubeScale e p - c₀ = e • (p - c₀) := fun p => by
    simp [cubeScale, hc₀]
  have hbO : ∀ p ∈ boxColumn, p ∈ O := by
    rintro p ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
    show ‖cubeScale e p - c₀‖ < r / 4
    have hp : ‖p - c₀‖ ≤ 1 := by
      simp only [hc₀, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff,
        abs_le]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    rw [hcs, norm_smul, Real.norm_eq_abs, abs_of_pos hepos]
    calc e * ‖p - c₀‖ ≤ e := mul_le_of_le_one_right hepos.le hp
      _ < r / 4 := by linarith [min_le_right (δ / 5) (r / 8)]
  have hOr : ∀ p ∈ O, cubeScale e p ∈ V ∧ P (cubeScale e p) ∈ ball (P c₀) ρ := fun p hp =>
    hrsub (mem_ball_iff_norm.2 (lt_trans (mem_ofPred_eq ▸ hp) (by linarith)))
  have hboxg : ∀ p ∈ O, boxMap o ε p = g (P (cubeScale e p)) := fun p hp => by
    rw [hgeq _ hp, hcs, smul_smul, ← hεdef, ho, boxMap, smul_sub]
    abel
  have hne₃ : T₃.nhd.Nonempty := by
    refine ⟨g (P c₀), ?_⟩
    show g.symm (g (P c₀)) ∈ T₂.nhd
    rw [g.symm_apply_apply]
    exact (hs₂.mem_nhd c₀ hc₀V).1
  have hboxN : ∀ p ∈ O, boxMap o ε p ∈ T₃.nhd ∧ boxMap o ε p ∈ openCube ∧
      T₃.chart hne₃ (boxMap o ε p) = χ (cubeScale e p) := fun p hp => by
    obtain ⟨hPn, hPc⟩ := hs₂.mem_nhd _ (hOr p hp).1
    rw [hboxg p hp]
    refine ⟨?_, (hmove.mem_openCube hPc).1, ?_⟩
    · show g.symm (g (P (cubeScale e p))) ∈ T₂.nhd
      rwa [g.symm_apply_apply]
    · show T₂.chart _ (g.symm (g (P (cubeScale e p)))) = _
      rw [g.symm_apply_apply]
      exact hs₂.chart_eq _ _ (hOr p hp).1
  have hbd : Differentiable ℝ (boxMap o ε) := contDiff_boxMap.differentiable (by simp)
  have hcd : Differentiable ℝ (cubeScale e) := (contDiff_cubeScale e).differentiable (by simp)
  have hpush : ∀ p ∈ O, ∀ (u v : ℝ × ℝ × ℝ) (k : C),
      pushPoint (T₃.chart hne₃) (boxMap o ε p, ε • u, ε • v, k) =
        pushPoint χ (cubeScale e p, e • u, e • v, k) := fun p hp u v k => by
    have h1 := pushPoint_comp (f := boxMap o ε) (p, u, v, k)
      (T₃.mdifferentiableAt_chart hne₃ (hboxN p hp).1) (hbd p)
    have h2 := pushPoint_comp (f := cubeScale e) (p, u, v, k)
      ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds (hVU (hOr p hp).1))).mdifferentiableAt
        (by simp)) (hcd p)
    simp only [fderiv_boxMap, smul_apply, ContinuousLinearMap.id_apply] at h1
    simp only [fderiv_cubeScale] at h2
    rw [← h1, ← h2]
    exact pushPoint_congr (p, u, v, k)
      (eventually_of_mem (hOo.mem_nhds hp) fun x hx => (hboxN x hx).2.2)
  have hχinj : ∀ x ∈ U,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ x) := fun x hx =>
    ((isLocalDiffeomorphAt_chart h.isOpen h.contMDiffOn h.preservesAt hx).1
      |>.mfderivToContinuousLinearEquiv (by simp)).injective
  -- the ribbons in the box
  have hpair : ∀ p ∈ boxColumn, ∀ (u v : ℝ × ℝ × ℝ) (k : C),
      (boxMap o ε p, ε • u, ε • v, k) ∈ T₃.diagram.figure.1 ↔
        (cubeScale e p, e • u, e • v, k) ∈ N₀.1 := fun p hp u v k => by
    obtain ⟨hN, hc, hch⟩ := hboxN p (hbO p hp)
    constructor
    · intro hz
      have hZ := (T₃.mem_figure_fst_iff _).2 ⟨hne₃, _, hz, hc, rfl⟩
      rw [hfigT₃, hpush p (hbO p hp)] at hZ
      rcases hZ with hZ | ⟨w, hw, hwe⟩
      · exact absurd ⟨_, hs.subset_columnSlab (hOr p (hbO p hp)).1, rfl⟩ (h.rest_ribbons _ hZ)
      · have e1 : w.1 = cubeScale e p :=
          h.injOn (hN₀U w hw) (hVU (hOr p (hbO p hp)).1) (congrArg Sigma.fst hwe)
        exact eq_of_pushPoint_eq hwe e1 (hχinj _ (hN₀U w hw)) ▸ hw
    · intro hw
      have hZ : pushPoint χ (cubeScale e p, e • u, e • v, k) ∈ T₃.figure.1 := by
        rw [hfigT₃]
        exact Or.inr ⟨_, hw, rfl⟩
      rw [← hpush p (hbO p hp)] at hZ
      obtain ⟨h₃, z, hz, hzc, hze⟩ := (T₃.mem_figure_fst_iff _).1 hZ
      exact T₃.pushPoint_inj h₃ (T₃.mem_nhd_of_mem_figure hz hzc) hN hze ▸ hz
  obtain ⟨w, hw, hwX⟩ := exists_squareWidth X
  have hrow : T₃.diagram.HasRow o ε w (RibbonDiagramB.boundary X) ∅ := by
    refine ⟨hε, hw, fun a ha => ?_, fun a ha => (hwX a ha).1, fun a ha => (hwX a ha).2,
      empty_subset _, fun p hp => (hboxN p (hbO p hp)).2.1, fun a ha => absurd ha (notMem_empty a),
      fun x hx q hq => ?_, fun z => ?_⟩
    · obtain ⟨h1, h2, -⟩ := RibbonDiagramB.boundary_point_shape ha
      exact ⟨h1, h2⟩
    · rw [hD₃] at hx
      obtain ⟨x₀, hx₀, rfl⟩ := hx
      obtain ⟨p, hp, hpe⟩ := hq
      rw [hboxg p (hbO p hp)] at hpe
      exact absurd (g.injective hpe ▸ (hOr p (hbO p hp)).2) (hball x₀ hx₀ q)
    have hsc : ∀ x y κ : ℝ, e • (ε⁻¹ • ((x, y, κ) : ℝ × ℝ × ℝ)) =
        (e / ε * x, e / ε * y, e / ε * κ) := fun x y κ => by
      simp [div_eq_mul_inv, mul_assoc]
    constructor
    · rintro ⟨hz, p, hp, hpe⟩
      obtain ⟨z₁, u, v, k⟩ := z
      obtain rfl : boxMap o ε p = z₁ := hpe
      rw [← smul_inv_smul₀ hε.ne' u, ← smul_inv_smul₀ hε.ne' v, hpair p hp] at hz
      obtain ⟨a, ha, t, ht, x, hx, y, hy, κ, heq⟩ :=
        (hbent _).1 ⟨hz, mem_image_of_mem _ hp⟩
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h1, h2, h3, rfl⟩ := heq
      obtain rfl : p = (a.1.1, a.1.2, t) := by
        have := congrArg (fun z => e⁻¹ • z) (congrArg (· - c₀) h1)
        simpa only [hcs, inv_smul_smul₀ hepos.ne', sub_left_inj] using this
      refine ⟨a, ha, t, ht, fun h' => absurd h' (notMem_empty a), ε / e * x,
        mul_pos (div_pos hε hepos) hx, ε / e * y, mul_pos (div_pos hε hepos) hy, ε / e * κ, ?_⟩
      have hk : ∀ u k : ℝ × ℝ × ℝ, e • ε⁻¹ • u = k → u = (ε / e) • k := fun u k h' => by
        rw [← h', smul_smul, smul_smul, show ε / e * e * ε⁻¹ = 1 by field_simp, one_smul]
      rw [hk u _ h2, hk v _ h3]
      simp [linePt, mul_assoc]
    · rintro ⟨a, ha, t, ht, -, x, hx, y, hy, κ, rfl⟩
      have hp : ((a.1.1, a.1.2, t) : ℝ × ℝ × ℝ) ∈ boxColumn :=
        ⟨⟨Ioo_subset_Icc_self ((RibbonDiagramB.boundary X).mem_openSquare a ha).1,
          Ioo_subset_Icc_self ((RibbonDiagramB.boundary X).mem_openSquare a ha).2⟩, ht⟩
      refine ⟨?_, mem_image_of_mem _ hp⟩
      show (boxMap o ε (a.1.1, a.1.2, t), _, _, _) ∈ _
      rw [← smul_inv_smul₀ hε.ne' ((0, 0, x * outward a.2.2.2) : ℝ × ℝ × ℝ),
        ← smul_inv_smul₀ hε.ne' ((y, 0, κ) : ℝ × ℝ × ℝ), hpair _ hp]
      refine ((hbent _).2 ⟨a, ha, t, ht, e / ε * x, mul_pos (div_pos hepos hε) hx, e / ε * y,
        mul_pos (div_pos hepos hε) hy, e / ε * κ, ?_⟩).1
      rw [hsc, hsc]
      simp [mul_assoc]
  -- the expression in the box
  obtain ⟨F, hF⟩ := RibbonDiagramB.isDrawn E
  obtain ⟨D', hD'1, hD'2⟩ := Diagram.exists_insertRow hrow F
  rw [hF] at hD'1 hD'2
  obtain ⟨η, hη, -, hmargin⟩ := exists_margin E
  have hE₁ : ∀ z ∈ E.figure.1, z.1 ∈ closedCube := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := hmargin z.1 (Or.inl ⟨z, hz, rfl⟩)
    exact ⟨⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩, h3⟩
  have hE₂ : ∀ x ∈ E.figure.2, ∀ q, x.1 q ∈ closedCube := fun x hx q => by
    obtain ⟨h1, h2, h3⟩ := hmargin _ (Or.inr ⟨x, hx, q, rfl⟩)
    exact ⟨⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩, h3⟩
  have hcO : ∀ p ∈ closedCube, p ∈ O := fun p hp => hbO p (closedCube_subset_boxColumn hp)
  have hoO : ∀ p ∈ openCube, p ∈ O := fun p hp => hcO p (Replace.openCube_subset_closedCube hp)
  have hsupp : D'.support ∩ openCube ⊆ T₃.nhd := by
    refine CobordismGraph.support_inter_subset D' (fun z hz hc => ?_) fun x hx q => ?_
    · rw [hD'1] at hz
      rcases hz with ⟨hz, -⟩ | ⟨z₀, hz₀, rfl⟩
      · exact T₃.mem_nhd_of_mem_figure hz hc
      · exact (hboxN _ (hcO _ (hE₁ z₀ hz₀))).1
    · rw [hD'2] at hx
      rcases hx with hx | ⟨x₀, hx₀, rfl⟩
      · exact T₃.mem_nhd_of_mem_coupon hx q
      · exact (hboxN _ (hcO _ (hE₂ x₀ hx₀ q))).1
  refine ⟨T₃.redraw D' hsupp, H, hH, ?_⟩
  have hgoal : (T₃.redraw D' hsupp).figure =
      rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ ((columnFigure E).map A) := by
    have hmem : ∀ p ∈ openCube, cubeScale e p ∈ columnSlab := fun p hp =>
      hs.subset_columnSlab (hOr p (hoO p hp)).1
    refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun z => ?_)
    · show _ ↔ z ∈ rest.1 ∪ pushPoint χ '' ((columnFigure E).map A).1
      rw [(T₃.redraw D' hsupp).mem_figure_fst_iff, hfig₁, image_union]
      constructor
      · rintro ⟨h₃, z₀, hz₀, hc, rfl⟩
        change z₀ ∈ D'.figure.1 at hz₀
        rw [hD'1] at hz₀
        rcases hz₀ with ⟨hz₀, hout⟩ | ⟨w₀, hw₀, rfl⟩
        · have hZ := (T₃.mem_figure_fst_iff _).2 ⟨hne₃, z₀, hz₀, hc, rfl⟩
          rw [hfigT₃] at hZ
          rcases hZ with hZ | ⟨w', hw', hwe⟩
          · exact Or.inl hZ
          refine Or.inr (Or.inl ⟨w', ⟨hw', fun ⟨p, hp, hpe⟩ => hout ⟨p, hp, ?_⟩⟩, hwe⟩)
          refine T₃.injOn_chart hne₃ (hboxN p (hoO p hp)).1 (T₃.mem_nhd_of_mem_figure hz₀ hc) ?_
          rw [(hboxN p (hoO p hp)).2.2, hpe]
          exact congrArg Sigma.fst hwe
        · refine Or.inr (Or.inr ⟨_, ⟨w₀, hw₀, rfl⟩, ?_⟩)
          simp only [fderiv_boxMap, fderiv_cubeScale, smul_apply,
            ContinuousLinearMap.id_apply]
          exact (hpush _ (hcO _ (hE₁ w₀ hw₀)) _ _ _).symm
      · rintro (hz | ⟨w', ⟨hw', hout⟩, rfl⟩ | ⟨_, ⟨w₀, hw₀, rfl⟩, rfl⟩)
        · obtain ⟨h₃, z₀, hz₀, hc, rfl⟩ :=
            (T₃.mem_figure_fst_iff z).1 (hfigT₃ ▸ Or.inl hz)
          refine ⟨h₃, z₀, hD'1 ▸ Or.inl ⟨hz₀, fun ⟨p, hp, hpe⟩ => ?_⟩, hc, rfl⟩
          refine h.rest_ribbons _ hz ⟨_, hmem p hp, ?_⟩
          show χ (cubeScale e p) = T₃.chart h₃ z₀.1
          rw [← (hboxN p (hoO p hp)).2.2, hpe]
        · have hZ : pushPoint χ w' ∈ T₃.figure.1 := by
            rw [hfigT₃]
            exact Or.inr ⟨w', hw', rfl⟩
          obtain ⟨h₃, z₀, hz₀, hc, hze⟩ := (T₃.mem_figure_fst_iff _).1 hZ
          refine ⟨h₃, z₀, hD'1 ▸ Or.inl ⟨hz₀, fun ⟨p, hp, hpe⟩ => hout ⟨p, hp, ?_⟩⟩, hc, hze⟩
          refine h.injOn (hU (hmem p hp)) (hN₀U w' hw') ?_
          rw [← (hboxN p (hoO p hp)).2.2, hpe]
          exact congrArg Sigma.fst hze
        · refine ⟨hne₃, (boxMap o ε w₀.1, fderiv ℝ (boxMap o ε) w₀.1 w₀.2.1,
            fderiv ℝ (boxMap o ε) w₀.1 w₀.2.2.1, w₀.2.2.2), hD'1 ▸ Or.inr ⟨w₀, hw₀, rfl⟩,
            (hboxN _ (hcO _ (hE₁ w₀ hw₀))).2.1, ?_⟩
          simp only [fderiv_boxMap, fderiv_cubeScale, smul_apply,
            ContinuousLinearMap.id_apply]
          exact hpush _ (hcO _ (hE₁ w₀ hw₀)) _ _ _
    · show _ ↔ z ∈ rest.2 ∪ _
      rw [(T₃.redraw D' hsupp).mem_figure_snd_iff]
      have hold : z ∈ rest.2 ↔ z ∈ T₃.figure.2 := by
        rw [hfigT₃]
        exact ⟨Or.inl, fun h' => h'.resolve_right fun ⟨w₀, hw₀, _⟩ => hN₀2 w₀ hw₀⟩
      have hcomp : ∀ x ∈ E.figure.2,
          T₃.chart hne₃ ∘ boxMap o ε ∘ x.1 = χ ∘ cubeScale e ∘ x.1 := fun x hx =>
        funext fun q => (hboxN _ (hcO _ (hE₂ x hx q))).2.2
      constructor
      · rintro ⟨h₃, x, hx, hc, hs'⟩
        change x ∈ D'.figure.2 at hx
        rw [hD'2] at hx
        rcases hx with hx | ⟨x₀, hx₀, rfl⟩
        · exact Or.inl (hold.2 ((T₃.mem_figure_snd_iff z).2 ⟨h₃, x, hx, hc, hs'⟩))
        · refine Or.inr ⟨(cubeScale e ∘ x₀.1, x₀.2), hfig₂ ▸ ⟨x₀, hx₀, rfl⟩, hc, ?_⟩
          show IsSameCoupon (χ ∘ cubeScale e ∘ x₀.1) z.1
          rw [← hcomp x₀ hx₀]
          exact hs'
      · rintro (hz | ⟨x, hx, hc, hs'⟩)
        · obtain ⟨h₃, x, hx, hc, hs'⟩ := (T₃.mem_figure_snd_iff z).1 (hold.1 hz)
          exact ⟨h₃, x, hD'2 ▸ Or.inl hx, hc, hs'⟩
        · rw [hfig₂] at hx
          obtain ⟨x₀, hx₀, rfl⟩ := hx
          refine ⟨hne₃, (boxMap o ε ∘ x₀.1, x₀.2), hD'2 ▸ Or.inr ⟨x₀, hx₀, rfl⟩, hc, ?_⟩
          show IsSameCoupon (T₃.chart hne₃ ∘ boxMap o ε ∘ x₀.1) z.1
          rw [hcomp x₀ hx₀]
          exact hs'
  rw [hgoal]
  exact (map_sup_figureImage h.isOpen h.contMDiffOn (A.contMDiff.contDiff.differentiable
    (by simp)) hAU hK (hKs.trans hU) H hHapp hHout rest (hrest₁ _ hKs) (hrest₂ _ hKs)
    (columnFigure E) (fun z hz => hU hz.2) fun x hx q => h.column_subset
      ⟨(hE₂ x hx q).1, by linarith [(hE₂ x hx q).2.1], by linarith [(hE₂ x hx q).2.2]⟩).symm

end DGGPR.Spanning

end
