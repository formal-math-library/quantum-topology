/-
The legs of a coupon of a graph in a bordism put on another profile, with the map unchanged.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Germs.Column
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.LocalReplacement
import Canon.DGGPR.Proofs.Local.ColumnMaps
import Canon.DGGPR.Proofs.Local.Redraw
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# Graphs with legs on two profiles have one map

An embedded column that lies in the drawing of a graph in a bordism shows there the drawing of a
profile, continued straight to the ends of the column.  As the value of this drawing does not
depend on the profile, the graph and the graph with the legs on another profile have one map in
every theory of a modular category.

## Main results

* `FieldTheoryResults.Orbifold.Germs.mem_drawingColumn_drawing_iff`: what the drawing of a profile shows in
  the column.
* `FieldTheoryResults.Orbifold.Germs.map_redraw_reshaped`: the two graphs have one map.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter DGGPR DGGPR.Spanning
open DefectTQFT DefectTQFT.RT
open LatticeConjectures.Skein (IsSpaceChart)

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold.Germs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The derivative of a vertical translation. -/
theorem fderiv_shift (a : ℝ) (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (shift a) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
  have h : shift a = fun p : ℝ × ℝ × ℝ => p + (0, 0, a) :=
    funext fun p => by simp [shift, Prod.ext_iff]
  rw [h]
  exact ((hasFDerivAt_id p).add_const _).fderiv

section Drawing

variable {Γ : RibbonGraphB} {c : Fin Γ.coupons} (col : Γ.Colouring C) {y : Place Γ c → ℝ} {δ : ℝ}
  {P : Place Γ c → ℝ → ℝ × ℝ × ℝ}

/-- Near heights where a profile vanishes its leg is vertical. -/
theorem placeJets_eq_cylinder (hP : IsProfile δ P) (p : Place Γ c) {t : ℝ}
    (ht : 1 / 2 ≤ |t - 1 / 2|) :
    placeJets col y P p t = {z | ∃ x > (0 : ℝ), ∃ b > (0 : ℝ), ∃ w : ℝ,
      z = ((1 / 2, y p, t), (0, 0, x * outward (Γ.upward (legAt p) (!p.1))), (b, 0, w),
        col.ribbon (legAt p).1)} := by
  have hev : profilePoint y P p =ᶠ[𝓝 t] fun s => ((1 / 2 : ℝ), y p, s) := by
    filter_upwards [continuousAt_const.eventually_lt
      ((continuous_id.sub continuous_const).abs.continuousAt)
      (show (2 / 5 : ℝ) < |id t - 1 / 2| by simp only [id_eq]; linarith)] with s hs
    simp only [Pi.sub_apply, id_eq] at hs
    simp [profilePoint, hP.eq_zero p s hs.le]
  have hd : deriv (profilePoint y P p) t = (0, 0, 1) := by
    rw [hev.deriv_eq]
    exact ((hasDerivAt_const t (1 / 2 : ℝ)).prodMk
      ((hasDerivAt_const t (y p)).prodMk (hasDerivAt_id t))).deriv
  have hz : P p t = 0 := hP.eq_zero p t (by linarith)
  ext z
  simp only [placeJets, jetSet, mem_ofPred_eq, hev.self_of_nhds, hd, profileFront, hz]
  constructor
  · rintro ⟨a, ha, b, hb, w, rfl⟩
    exact ⟨a, ha, b, hb, w, by simp⟩
  · rintro ⟨x, hx, b, hb, w, rfl⟩
    exact ⟨x, hx, b, hb, w, by simp⟩

/-- The vertical ribbons over the boundary of a profile, shifted. -/
theorem mem_cylinder_shift_iff (hy : IsSpread y δ) (top : Bool) (e : ℝ)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ ((boundary col hy top).cylinder.map (shift e)).1 ↔
      ∃ (j : Fin (Γ.legs c top).length) (t : ℝ), t - e ∈ Icc (0 : ℝ) 1 ∧
        ∃ x > (0 : ℝ), ∃ b > (0 : ℝ), ∃ w : ℝ,
        z = ((1 / 2, y ⟨top, j⟩, t),
          (0, 0, x * outward (Γ.upward (legAt (⟨top, j⟩ : Place Γ c)) (!top))), (b, 0, w),
          col.ribbon (legAt (⟨top, j⟩ : Place Γ c)).1) := by
  constructor
  · rintro ⟨_, ⟨_, ⟨j, rfl⟩, t, ht, x, hx, b, hb, w, rfl⟩, rfl⟩
    refine ⟨j, t + e, by simpa using ht, x, hx, b, hb, w, ?_⟩
    simp [fderiv_shift, shift]
  · rintro ⟨j, t, ht, x, hx, b, hb, w, rfl⟩
    refine ⟨_, ⟨_, ⟨j, rfl⟩, t - e, ht, x, hx, b, hb, w, rfl⟩, ?_⟩
    simp [fderiv_shift, shift]

/-- A ribbon of the drawing of a profile. -/
theorem jetSet_star (hP : IsProfile δ P) (i : Fin (starGraph Γ c).ribbons) (s : ℝ) :
    jetSet (starStrand y P i) (starFraming P i) (outward ((starGraph Γ c).dir i))
        (col.ribbon (legAt (placeEquiv Γ c i)).1) s =
      placeJets col y P (placeEquiv Γ c i) (rampHeight (placeEquiv Γ c i).1 s) := by
  have h := jetSet_eq_image (f := id) (γ := starStrand y P i) (ν := starFraming P i)
    (γ₀ := profilePoint y P (placeEquiv Γ c i)) (ν₀ := profileFront P (placeEquiv Γ c i))
    (s := s) (z := rampHeight (placeEquiv Γ c i).1 s) (m := 1 / 4) (β := 1) (κ := 0) (a₀ := 1 / 4)
    (ε := outward ((starGraph Γ c).dir i))
    (ε₀ := outward (Γ.upward (legAt (placeEquiv Γ c i)) (!(placeEquiv Γ c i).1)))
    (col.ribbon (legAt (placeEquiv Γ c i)).1) rfl
    (by simp [(hasDerivAt_starStrand hP i s).deriv]) (by norm_num) (by norm_num)
    (mul_comm _ _) one_pos (by simp [starFraming])
  refine h.trans ?_
  rw [show (moved id : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C → _) = id from
    funext fun z => by simp [moved], image_id]
  rfl

/-- **The drawing of a profile in the column**: the legs over the heights on the two sides. -/
theorem mem_drawingColumn_drawing_iff (hy : IsSpread y δ) (hP : IsProfile δ P)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (drawingColumn (boundary col hy false) (boundary col hy true)
        (drawing col hy hP).figure).1 ↔
      ∃ (p : Place Γ c) (t : ℝ), t ∈ Ioo (-1 : ℝ) 2 ∧
        ((p.1 = true ∧ 3 / 4 ≤ t) ∨ (p.1 = false ∧ t ≤ 1 / 4)) ∧
        z ∈ placeJets col y P p t := by
  have hpt : ∀ p t, z ∈ placeJets col y P p t → z.1 = profilePoint y P p t := by
    rintro p t ⟨a, -, b, -, w, rfl⟩
    rfl
  have hs : ∀ top e t, t - e ∈ Icc (0 : ℝ) 1 →
      (e = 1 ∧ top = true ∨ e = -1 ∧ top = false) → 1 / 2 ≤ |t - 1 / 2| ∧
        ((top = true ∧ 3 / 4 ≤ t) ∨ (top = false ∧ t ≤ 1 / 4)) := by
    rintro top e t ⟨h1, h2⟩ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨le_abs.2 (Or.inl (by linarith)), Or.inl ⟨rfl, by linarith⟩⟩
    · exact ⟨le_abs.2 (Or.inr (by linarith)), Or.inr ⟨rfl, by linarith⟩⟩
  constructor
  · rintro ⟨hz, hslab⟩
    have hcyl : ∀ top e, (e = 1 ∧ top = true ∨ e = -1 ∧ top = false) →
        z ∈ ((boundary col hy top).cylinder.map (shift e)).1 →
        ∃ (p : Place Γ c) (t : ℝ), t ∈ Ioo (-1 : ℝ) 2 ∧
          ((p.1 = true ∧ 3 / 4 ≤ t) ∨ (p.1 = false ∧ t ≤ 1 / 4)) ∧
          z ∈ placeJets col y P p t := by
      intro top e he hz
      obtain ⟨j, t, ht, x, hx, b, hb, w, rfl⟩ := (mem_cylinder_shift_iff col hy top e z).1 hz
      obtain ⟨h1, h2⟩ := hs top e t ht he
      exact ⟨⟨top, j⟩, t, hslab.2, h2,
        (placeJets_eq_cylinder col hP ⟨top, j⟩ h1).ge ⟨x, hx, b, hb, w, rfl⟩⟩
    rcases hz with (hz | hz) | hz
    · exact hcyl false (-1) (Or.inr ⟨rfl, rfl⟩) hz
    · obtain ⟨i, s, hs', hz⟩ := (drawing col hy hP).mem_figure_fst_iff.1 hz
      have hz' := (jetSet_star col hP i s).le hz
      have e := hpt _ _ hz'
      refine ⟨_, _, ?_, ?_, hz'⟩
      · have := hslab.2
        rwa [e] at this
      · have hm := rampHeight_mem (top := (placeEquiv Γ c i).1) hs'
        rcases h : (placeEquiv Γ c i).1 with - | - <;> rw [h] at hm
        · exact Or.inr ⟨rfl, (hm.2 rfl).2⟩
        · exact Or.inl ⟨rfl, (hm.1 rfl).1⟩
    · exact hcyl true 1 (Or.inl ⟨rfl, rfl⟩) hz
  · rintro ⟨p, t, ht, hside, hz⟩
    refine ⟨?_, by rw [hpt p t hz]; exact
      ⟨Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hP.point_mem hy p t), ht⟩⟩
    obtain ⟨top, j⟩ := p
    rcases hside with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rcases le_or_gt 1 t with h1 | h1
      · rw [placeJets_eq_cylinder col hP _ (le_abs.2 (Or.inl (by linarith)))] at hz
        obtain ⟨x, hx, b, hb, w, rfl⟩ := hz
        exact Or.inr ((mem_cylinder_shift_iff col hy true 1 _).2
          ⟨j, t, ⟨by linarith, by linarith [ht.2]⟩, x, hx, b, hb, w, rfl⟩)
      · refine Or.inl (Or.inr ((drawing col hy hP).mem_figure_fst_iff.2
          ⟨(placeEquiv Γ c).symm ⟨true, j⟩, 4 * t - 3, ⟨by linarith, by linarith⟩,
            (jetSet_star col hP _ _).ge ?_⟩))
        rw [Equiv.apply_symm_apply, show rampHeight true (4 * t - 3) = t by
          simp [rampHeight]; ring]
        exact hz
    · rcases le_or_gt t 0 with h1 | h1
      · rw [placeJets_eq_cylinder col hP _ (le_abs.2 (Or.inr (by linarith)))] at hz
        obtain ⟨x, hx, b, hb, w, rfl⟩ := hz
        exact Or.inl (Or.inl ((mem_cylinder_shift_iff col hy false (-1) _).2
          ⟨j, t, ⟨by linarith [ht.1], by linarith⟩, x, hx, b, hb, w, rfl⟩))
      · refine Or.inl (Or.inr ((drawing col hy hP).mem_figure_fst_iff.2
          ⟨(placeEquiv Γ c).symm ⟨false, j⟩, 4 * t, ⟨by linarith, by linarith⟩,
            (jetSet_star col hP _ _).ge ?_⟩))
        rw [Equiv.apply_symm_apply, show rampHeight false (4 * t) = t by
          simp [rampHeight]]
        exact hz

/-- The upright square lies in the column. -/
theorem upright_mem_column {q : ℝ × ℝ} (hq : q ∈ unitSquare) : upright q ∈ column := by
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hq
  exact ⟨⟨⟨by norm_num [upright], by norm_num [upright]⟩, by simp only [upright]; linarith,
    by simp only [upright]; linarith⟩, by simp only [upright]; linarith,
    by simp only [upright]; linarith⟩

end Drawing

section Graph

variable {S S' : DecoratedSurface C} {B : BordismB S.surface S'.surface} (G : CobordismGraph B)
  {c : Fin G.diagram.graph.coupons} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)}
  {y : Place G.diagram.graph c → ℝ} {δ : ℝ} {P Q : Place G.diagram.graph c → ℝ → ℝ × ℝ × ℝ}
  {ψ : Place G.diagram.graph c → ℝ → ℝ} {w : Place G.diagram.graph c → ℝ}

variable {G}

/-- The graph with the legs on another profile lies in the domain of the chart. -/
theorem IsShown.reshaped_subset_nhd (hD : IsShown G.diagram c Φ y P ψ w) (hΦ : IsColumnMap Φ U)
    (hy : IsSpread y δ) (hP : IsProfile δ P) (hQ : IsProfile δ Q) (hN : Φ '' column ⊆ G.nhd) :
    (hD.reshaped hΦ hy hP hQ).support ∩ openCube ⊆ G.nhd := by
  refine CobordismGraph.support_inter_subset _ (fun z hz hc => ?_) fun w' hw' q =>
    G.mem_nhd_of_mem_coupon hw' q
  by_cases h : z.1 ∈ Φ '' columnSlab
  · exact hN (image_mono columnSlab_subset_column h)
  · exact G.mem_nhd_of_mem_figure ((hD.figure_off hΦ hy hP hQ z h).1 hz) hc

/-- The composite of the column and the chart of a graph. -/
def columnChart (G : CobordismGraph B) (h : G.nhd.Nonempty) (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ → B.carrier :=
  G.chart h ∘ Φ

/-- The column of a graph is a chart of the bordism. -/
theorem isSpaceChart_columnChart (h : G.nhd.Nonempty) (hΦ : IsColumnMap Φ U) :
    IsSpaceChart B.orientation (columnChart G h Φ) (U ∩ Φ ⁻¹' G.nhd) where
  isOpen := hΦ.isOpen.inter (G.isOpen_nhd.preimage hΦ.smooth.continuous)
  contMDiffOn := (G.contMDiffOn_chart h).comp hΦ.smooth.contMDiff.contMDiffOn fun _ hx => hx.2
  injOn _ hx _ hy e := hΦ.injOn hx.1 hy.1 (G.injOn_chart h hx.2 hy.2 e)
  preservesAt p hp := Manifold.Orientation.PreservesAt.comp (G.preservesAt_chart h _ hp.2)
    (preservesAt_space_of_det3_pos (hΦ.det_pos p hp.1)) (G.mdifferentiableAt_chart h hp.2)
    (hΦ.smooth.differentiable (by simp) p).mdifferentiableAt

/-- The ribbons and coupons of a graph outside an embedded column. -/
def offColumn (G : CobordismGraph B) (χ : ℝ × ℝ × ℝ → B.carrier) :
    BordismFigure C B.carrier :=
  ({z ∈ G.figure.1 | z.1 ∉ χ '' columnSlab}, {z ∈ G.figure.2 | ∀ q, z.1 q ∉ χ '' column})

/-- **The figure of a graph through the column**: outside, and the drawing of the profile. -/
theorem IsShown.figure_eq (hD : IsShown G.diagram c Φ y P ψ w) (hΦ : IsColumnMap Φ U)
    (hy : IsSpread y δ) (hP : IsProfile δ P) (hN : Φ '' column ⊆ G.nhd) (h : G.nhd.Nonempty) :
    G.figure = offColumn G (columnChart G h Φ) ⊔ Figure.image (𝓡∂ (2 + 1)) (columnChart G h Φ)
      (drawingColumn (boundary G.diagram.colouring hy false)
        (boundary G.diagram.colouring hy true)
        (drawing G.diagram.colouring hy hP).figure) := by
  have hmd : ∀ x ∈ column, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (Φ x) :=
    fun x hx => G.mdifferentiableAt_chart h (hN (mem_image_of_mem Φ hx))
  have hpush : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, z.1 ∈ column →
      pushPoint (columnChart G h Φ) z = pushPoint (G.chart h) (moved Φ z) := fun z hz =>
    pushPoint_comp z (hmd _ hz) (hΦ.smooth.differentiable (by simp) _)
  have hcube : ∀ x ∈ column, Φ x ∈ openCube := hΦ.mem_openCube
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun z => ?_)
  · show z ∈ G.figure.1 ↔ z ∈ (offColumn G _).1 ∪ _
    constructor
    · intro hz
      by_cases hzs : z.1 ∈ columnChart G h Φ '' columnSlab
      · obtain ⟨h', w', hw', hc, rfl⟩ := (G.mem_figure_fst_iff z).1 hz
        obtain ⟨x, hx, e⟩ := hzs
        have e' : Φ x = w'.1 := G.injOn_chart h
          (hN (mem_image_of_mem Φ (columnSlab_subset_column hx)))
          (G.mem_nhd_of_mem_figure hw' hc) e
        obtain ⟨p, t, ht, hside, v, hv, rfl⟩ :=
          (hD.mem_figure_iff hΦ hy hP w').1 ⟨hw', ⟨x, hx, e'⟩⟩
        refine Or.inr ⟨v, (mem_drawingColumn_drawing_iff _ hy hP v).2 ⟨p, t, ht, hside, hv⟩, ?_⟩
        have hv1 : v.1 = profilePoint y P p t := by
          obtain ⟨a, -, b, -, k, rfl⟩ := hv
          rfl
        have hvc : v.1 ∈ column := hv1 ▸
          ⟨Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hP.point_mem hy p t),
            Ioo_subset_Icc_self ht⟩
        exact hpush v hvc
      · exact Or.inl ⟨hz, hzs⟩
    · rintro (⟨hz, -⟩ | ⟨v, hv, rfl⟩)
      · exact hz
      · have hvc : v.1 ∈ column := columnSlab_subset_column (drawingColumn_mem_columnSlab hv)
        obtain ⟨p, t, ht, hside, hv'⟩ := (mem_drawingColumn_drawing_iff _ hy hP v).1 hv
        have := ((hD.mem_figure_iff hΦ hy hP (moved Φ v)).2
          ⟨p, t, ht, hside, mem_image_of_mem _ hv'⟩).1
        exact (G.mem_figure_fst_iff _).2 ⟨h, _, this, hcube _ hvc, (hpush v hvc).symm⟩
  · show z ∈ G.figure.2 ↔ z ∈ (offColumn G _).2 ∪ _
    constructor
    · intro hz
      obtain ⟨h', w', ⟨c', rfl⟩, hcol, hsame⟩ := (G.mem_figure_snd_iff z).1 hz
      by_cases hc : c' = c
      · subst hc
        refine Or.inr ⟨(fun q => upright q, Arrow.mk ((starColouring (c := c')
          G.diagram.colouring).coupon (0 : Fin 1))), ⟨(0 : Fin 1), rfl⟩,
          hcol.trans (starColouring_coupon _ (0 : Fin 1)).symm, ?_⟩
        convert hsame using 1
        exact funext fun q => congrArg (G.chart h) (hD.plaque q q.2).symm
      · refine Or.inl ⟨hz, fun q hq => ?_⟩
        obtain ⟨x, hx, e⟩ := hq
        obtain ⟨q', hq'⟩ := hsame.range_eq.le (mem_range_self q)
        have e' : Φ x = G.diagram.plaque c' q' := G.injOn_chart h
          (hN (mem_image_of_mem Φ hx)) (G.mem_nhd_of_mem_coupon ⟨c', rfl⟩ q')
          (e.trans hq'.symm)
        exact hD.other c' hc q' q'.2 (e' ▸ mem_image_of_mem Φ hx)
    · rintro (⟨hz, -⟩ | ⟨_, ⟨c₀, rfl⟩, hcol, hsame⟩)
      · exact hz
      · refine (G.mem_figure_snd_iff z).2 ⟨h, _, ⟨c, rfl⟩,
          hcol.trans (starColouring_coupon _ c₀), ?_⟩
        convert hsame using 1
        exact funext fun q => congrArg (G.chart h) (hD.plaque q q.2)

/-- Outside the column the two graphs are one. -/
theorem IsShown.offColumn_eq (hD : IsShown G.diagram c Φ y P ψ w) (hΦ : IsColumnMap Φ U)
    (hy : IsSpread y δ) (hP : IsProfile δ P) (hQ : IsProfile δ Q) (hN : Φ '' column ⊆ G.nhd)
    (h : G.nhd.Nonempty) :
    offColumn (G.redraw (hD.reshaped hΦ hy hP hQ) (hD.reshaped_subset_nhd hΦ hy hP hQ hN))
        (columnChart G h Φ) = offColumn G (columnChart G h Φ) := by
  refine Prod.ext (Set.ext fun z => and_congr_left fun hz => ?_) (Set.ext fun z => and_congr_left
    fun _ => ((CobordismGraph.mem_figure_snd_iff _ z).trans (G.mem_figure_snd_iff z).symm))
  rw [CobordismGraph.mem_figure_fst_iff, CobordismGraph.mem_figure_fst_iff]
  refine exists_congr fun h' => exists_congr fun w' => ?_
  constructor <;> rintro ⟨hw, hc, rfl⟩
  · refine ⟨(hD.figure_off hΦ hy hP hQ w' fun hm => hz ?_).1 hw, hc, rfl⟩
    obtain ⟨x, hx, e⟩ := hm
    exact ⟨x, hx, congrArg (G.chart h) e⟩
  · refine ⟨(hD.figure_off hΦ hy hP hQ w' fun hm => hz ?_).2 hw, hc, rfl⟩
    obtain ⟨x, hx, e⟩ := hm
    exact ⟨x, hx, congrArg (G.chart h) e⟩

end Graph

section Map

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **Legs on another profile do not change the map** of a graph whose drawing shows them in an
embedded column. -/
theorem map_redraw_reshaped (Z : RTTheory k θ D) (hθ : TensorCat.IsModular k θ)
    (hDim : D ^ 2 = TensorCat.premodularDim k θ) {S S' : DecoratedSurface C}
    {B : BordismB S.surface S'.surface} {G : CobordismGraph B} (n : ℤ)
    {c : Fin G.diagram.graph.coupons} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)}
    {y : Place G.diagram.graph c → ℝ} {δ : ℝ}
    {P Q : Place G.diagram.graph c → ℝ → ℝ × ℝ × ℝ}
    {ψ : Place G.diagram.graph c → ℝ → ℝ} {w : Place G.diagram.graph c → ℝ}
    (hD : IsShown G.diagram c Φ y P ψ w) (hΦ : IsColumnMap Φ U) (hy : IsSpread y δ)
    (hP : IsProfile δ P) (hQ : IsProfile δ Q) (hN : Φ '' column ⊆ G.nhd) :
    Z.map ⟨B, G.redraw (hD.reshaped hΦ hy hP hQ) (hD.reshaped_subset_nhd hΦ hy hP hQ hN), n⟩ =
      Z.map ⟨B, G, n⟩ := by
  have h : G.nhd.Nonempty :=
    ⟨_, hN (mem_image_of_mem Φ (upright_mem_column (q := ((0 : ℝ), (0 : ℝ))) (by simp [unitSquare])))⟩
  have hcU : column ⊆ U ∩ Φ ⁻¹' G.nhd :=
    fun x hx => ⟨hΦ.column_subset hx, hN (mem_image_of_mem Φ hx)⟩
  have hd : ∀ {R : Place G.diagram.graph c → ℝ → ℝ × ℝ × ℝ} (hR : IsProfile δ R) c',
      ∀ q ∈ unitSquare, ((drawing G.diagram.colouring hy hR).plaque c' q).1 = 1 / 2 ∧
        ∃ s : ℝ, 0 < s ∧
          fderiv ℝ ((drawing G.diagram.colouring hy hR).plaque c') q (0, 1) = (0, 0, s) :=
    fun _ _ q _ => ⟨rfl, 1 / 2, by norm_num, by
      show fderiv ℝ upright q (0, 1) = _
      simp [fderiv_upright]⟩
  have h₁ := (hD.isShown_reshaped hΦ hy hP hQ).figure_eq
    (G := G.redraw (hD.reshaped hΦ hy hP hQ) (hD.reshaped_subset_nhd hΦ hy hP hQ hN)) hΦ hy hQ hN h
  refine Local.map_eq_of_column Z (isCentred_boundary G.diagram.colouring hy false)
    (isCentred_boundary G.diagram.colouring hy true) hθ hDim (d₀ := drawing G.diagram.colouring hy hQ)
    (d₁ := drawing G.diagram.colouring hy hP) (hd hQ) (hd hP)
    (presentedVal_drawing_eq G.diagram.colouring hθ.1.2 hy hQ hP)
    (isSpaceChart_columnChart h hΦ) hcU (rest := offColumn G (columnChart G h Φ))
    (fun z hz => hz.2) (fun w hw => hw.2) ?_ (hD.figure_eq hΦ hy hP hN h)
  rw [← hD.offColumn_eq hΦ hy hP hQ hN h]
  exact h₁

end Map

end FieldTheoryResults.Orbifold.Germs

end
