/-
The columns of a frame along the ribbons of a spine.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.FrameVertex
import Canon.Homfly.GraphBasis.Proofs.Spanning.GraphEnds

/-!
# Columns along the ribbons

The cuts of a spine have narrow tubes in the drawing space, that of a free cut up to the face of
the cube, and the rest of every ribbon has a column apart from those round the coupons.

## Main results

* `SkeinStructure.GraphBasis.exists_freeEnd`: a ribbon is vertical near a free base.
* `SkeinStructure.GraphBasis.exists_wideCuts`: the tubes of the cuts.
* `SkeinStructure.GraphBasis.exists_edgeColumns`: the columns of the ribbons.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set Filter
open TangleB (revParam revParam_revParam)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C} (M : DecoratedCobordism DecoratedSurface.empty S)

/-- A filling has no marked point below. -/
theorem bottom_empty (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : a ∉ M.graph.bottom.pts := fun ha => by
  obtain ⟨p, hp, -⟩ := M.graph.bottom_end a ha
  exact hp

/-- An open set round the whole spine that is in the drawing space inside the cube. -/
theorem exists_drawingExtension : ∃ O : Set (ℝ × ℝ × ℝ), IsOpen O ∧
    O ∩ openCube ⊆ drawingSpace M ∧ M.graph.diagram.support ⊆ O := by
  obtain ⟨O, hO, hON, hOs⟩ := exists_support_subset M.graph.isOpen_nhd M.graph.support_subset_nhd
    fun top _ ha => exists_endTube M.graph top ha
  exact ⟨O, hO, fun p hp => ⟨hON hp, hp.2⟩, hOs⟩

variable {M}

/-- **Near a free base a ribbon is vertical**, in the parameter of its direction. -/
theorem exists_freeEnd {b : Fin M.graph.diagram.graph.ribbons × Bool}
    (hb : M.graph.diagram.graph.IsFree b) :
    ∃ a ∈ M.graph.top.pts, ∃ θ > (0 : ℝ),
      orientedStrand M.graph.diagram b.1 (level (b.2 == M.graph.diagram.graph.dir b.1)) =
        (a.1.1, a.1.2, 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, |s - level (b.2 == M.graph.diagram.graph.dir b.1)| ≤ θ →
        (orientedStrand M.graph.diagram b.1 s).1 = a.1.1 ∧
        (orientedStrand M.graph.diagram b.1 s).2.1 = a.1.2 ∧
        orientedFraming M.graph.diagram b.1 s = (a.2.1.1, a.2.1.2, 0) ∧
        (deriv (orientedStrand M.graph.diagram b.1) s).1 = 0 ∧
        (deriv (orientedStrand M.graph.diagram b.1) s).2.1 = 0 ∧
        (deriv (orientedStrand M.graph.diagram b.1) s).2.2 ≠ 0 := by
  obtain ⟨top, a, ha, θ, hθ, hend, h⟩ := exists_verticalEnd hb
  cases top
  · exact absurd ha (bottom_empty M a)
  · exact ⟨a, ha, θ, hθ, by simpa [level] using hend, h⟩

/-- The heights of a cut leave out only the end at a free base. -/
theorem eq_end_of_not_mem_cutHeights {b : SpineCut M} {z : ℝ}
    (hz : z ∈ Icc (cutEnd M b false) (cutEnd M b true)) (h : z ∉ cutHeights M b) :
    M.graph.diagram.graph.IsFree b.1 ∧
      z = if b.1.2 = M.graph.diagram.graph.dir b.1.1 then 3 else -2 := by
  revert hz h
  simp only [cutEnd, cutHeights, cutInterval, Bool.false_eq_true, if_false, if_true]
  split_ifs with hF hd <;> intro hz h <;>
    simp only [mem_union, mem_Icc, mem_Ioo, not_or, not_and_or, not_le, not_lt] at hz h
  · refine ⟨hF, ?_⟩
    rcases h.1 with h1 | h1
    · linarith [hz.1]
    · rcases h.2 with h2 | h2
      · linarith
      · exact le_antisymm hz.2 h2
  · refine ⟨hF, ?_⟩
    rcases h.1 with h1 | h1
    · rcases h.2 with h2 | h2
      · exact le_antisymm h2 hz.1
      · linarith
    · linarith [hz.2]
  all_goals exfalso; rcases h.1 with h1 | h1 <;> linarith [hz.1, hz.2]

variable {δ : ℝ} {L H : ∀ c, Fin (M.graph.diagram.graph.legs c true).length → ℝ}
  {f : SpineCut M → ℝ → ℝ} {g : Fin M.graph.diagram.graph.ribbons → ℝ → ℝ}

/-- Round a cut the tube is in the drawing space, up to a free base. -/
theorem exists_drawing_nhd (ht : IsFrameTimes M δ L H f g) (b : SpineCut M) :
    ∃ P : Set (ℝ × ℝ × ℝ), IsOpen P ∧
      (∀ s ∈ Icc (f b (cutEnd M b false)) (f b (cutEnd M b true)),
        ((0 : ℝ), (0 : ℝ), s) ∈ P) ∧
      ∀ p ∈ P, ∀ z ∈ cutHeights M b, p.2.2 = f b z →
        strandTube (orientedStrand M.graph.diagram b.1.1)
          (orientedFraming M.graph.diagram b.1.1) p ∈ drawingSpace M := by
  set T := strandTube (orientedStrand M.graph.diagram b.1.1)
    (orientedFraming M.graph.diagram b.1.1) with hT
  have hTc : Continuous T :=
    (contDiff_strandTube contDiff_orientedStrand contDiff_orientedFraming).continuous
  obtain ⟨hfs, hf'⟩ := ht.cut_smooth b
  have hz : ∀ s ∈ Icc (f b (cutEnd M b false)) (f b (cutEnd M b true)),
      ∃ z ∈ Icc (cutEnd M b false) (cutEnd M b true), f b z = s := fun s hs => by
    rcases le_total (cutEnd M b false) (cutEnd M b true) with h | h
    · exact intermediate_value_Icc h hfs.continuous.continuousOn hs
    · linarith [cutEnd_false_le b, two_le_cutEnd_true b]
  by_cases hb : M.graph.diagram.graph.IsFree b.1
  case neg =>
    refine ⟨T ⁻¹' drawingSpace M, (isOpen_drawingSpace M).preimage hTc, fun s hs => ?_,
      fun p hp _ _ _ => hp⟩
    obtain ⟨z, hz', rfl⟩ := hz s hs
    rw [mem_preimage, hT, strandTube_axis]
    have hzH : z ∈ cutHeights M b := by
      by_contra h
      exact hb (eq_end_of_not_mem_cutHeights hz' h).1
    exact ⟨M.graph.support_subset_nhd ⟨orientedStrand_mem_support
      ((ht.cut_arc b).mem_strandDomain hs), ht.cut_open b z hzH⟩, ht.cut_open b z hzH⟩
  obtain ⟨O, hO, hOd, hOs⟩ := exists_drawingExtension M
  obtain ⟨a, ha, θ, hθ, hend, hvert⟩ := exists_freeEnd hb
  set e₀ := level (b.1.2 == M.graph.diagram.graph.dir b.1.1) with he₀
  refine ⟨T ⁻¹' (O ∩ {p | (p.1, p.2.1) ∈ openSquare ∧ 0 < p.2.2}) ∩
      ({p | |p.2.2 - e₀| < θ} ∪ {p | (T p).2.2 < 1}),
    ((hO.inter (((isOpen_Ioo.prod isOpen_Ioo).preimage
      (continuous_fst.prodMk continuous_snd.fst)).inter
      (isOpen_lt continuous_const continuous_snd.snd))).preimage hTc).inter
      ((isOpen_lt (continuous_snd.snd.sub continuous_const).abs continuous_const).union
        (isOpen_lt hTc.snd.snd continuous_const)), fun s hs => ?_, ?_⟩
  · obtain ⟨z, hz', rfl⟩ := hz s hs
    have hsup := hOs (orientedStrand_mem_support ((ht.cut_arc b).mem_strandDomain hs))
    by_cases hzH : z ∈ cutHeights M b
    · have hc := ht.cut_open b z hzH
      refine ⟨?_, Or.inr ?_⟩
      · rw [mem_preimage, hT, strandTube_axis]
        exact ⟨hsup, hc.1, hc.2.1⟩
      · show (T _).2.2 < 1
        rw [hT, strandTube_axis]
        exact hc.2.2
    · have he : f b z = e₀ := by
        rw [(eq_end_of_not_mem_cutHeights hz' hzH).2]
        exact ht.cut_end b hb
      refine ⟨?_, Or.inl (show |f b z - e₀| < θ by rw [he, sub_self, abs_zero]; exact hθ)⟩
      rw [mem_preimage, hT, strandTube_axis]
      refine ⟨hsup, ?_⟩
      rw [he, hend]
      exact ⟨M.graph.top.mem_openSquare a ha, one_pos⟩
  · rintro p ⟨⟨hpO, hpsq, hp0⟩, hp1⟩ z hzH hpz
    refine hOd ⟨hpO, hpsq, hp0, ?_⟩
    rcases hp1 with hp1 | hp1
    · have hs : p.2.2 ∈ Icc (0 : ℝ) 1 := by
        have hI := cutHeights_subset b hzH
        have hm : StrictMono (f b) := strictMono_of_deriv_pos hf'
        have := ((ht.cut_arc b).mem_strandDomain
          (s := f b z) ⟨hm.monotone hI.1, hm.monotone hI.2⟩).resolve_left (by simp [hb.1])
        rwa [hpz]
      obtain ⟨-, -, k3, k4, k5, -⟩ := hvert _ hs hp1.le
      show (T p).2.2 < 1
      rw [hT, show p = (p.1, p.2.1, p.2.2) from rfl, strandTube_height k4 k5 (by rw [k3]), hpz]
      exact (ht.cut_open b z hzH).2.2
    · exact hp1

/-- **Tubes of the cuts.** -/
theorem exists_wideCuts (ht : IsFrameTimes M δ L H f g) :
    ∃ (W : SpineCut M → ℝ) (N : SpineCut M → Set (ℝ × ℝ × ℝ)),
      (∀ b, 0 < W b) ∧ (∀ b, IsOpen (N b)) ∧
      (∀ b, InjOn (strandTube (orientedStrand M.graph.diagram b.1.1)
        (orientedFraming M.graph.diagram b.1.1)) (N b)) ∧
      (∀ b, ∀ p ∈ N b, 0 < det3
        (fderiv ℝ (strandTube (orientedStrand M.graph.diagram b.1.1)
          (orientedFraming M.graph.diagram b.1.1)) p (1, 0, 0))
        (fderiv ℝ (strandTube (orientedStrand M.graph.diagram b.1.1)
          (orientedFraming M.graph.diagram b.1.1)) p (0, 1, 0))
        (fderiv ℝ (strandTube (orientedStrand M.graph.diagram b.1.1)
          (orientedFraming M.graph.diagram b.1.1)) p (0, 0, 1))) ∧
      (∀ b, ∀ p : ℝ × ℝ × ℝ, (p.1, p.2.1) ∈ unitSquare →
        p.2.2 ∈ Icc (cutEnd M b false) (cutEnd M b true) →
          columnScale (W b) (f b) p ∈ N b ∧
          (framedColumn (orientedStrand M.graph.diagram b.1.1)
            (orientedFraming M.graph.diagram b.1.1) (W b) (f b) p ∈ M.graph.diagram.support →
              p.1 = 1 / 2 ∧ p.2.1 = 1 / 2) ∧
          (p.2.2 ∈ cutHeights M b → framedColumn (orientedStrand M.graph.diagram b.1.1)
            (orientedFraming M.graph.diagram b.1.1) (W b) (f b) p ∈ drawingSpace M)) ∧
      ∀ b b', b ≠ b' → ∀ p p' : ℝ × ℝ × ℝ, (p.1, p.2.1) ∈ unitSquare →
        p.2.2 ∈ Icc (cutEnd M b false) (cutEnd M b true) → (p'.1, p'.2.1) ∈ unitSquare →
        p'.2.2 ∈ Icc (cutEnd M b' false) (cutEnd M b' true) →
          framedColumn (orientedStrand M.graph.diagram b.1.1)
              (orientedFraming M.graph.diagram b.1.1) (W b) (f b) p ≠
            framedColumn (orientedStrand M.graph.diagram b'.1.1)
              (orientedFraming M.graph.diagram b'.1.1) (W b') (f b') p' := by
  obtain ⟨N', hN'o, hKN', hN'd⟩ := exists_pairwise_disjoint_open
    (K := fun b : SpineCut M => (fun z => orientedStrand M.graph.diagram b.1.1 (f b z)) ''
      Icc (cutEnd M b false) (cutEnd M b true))
    (fun b => isCompact_Icc.image
      (contDiff_orientedStrand.continuous.comp (ht.cut_smooth b).1.continuous))
    (fun b b' hne => Set.disjoint_left.2 fun p hp hp' => by
      obtain ⟨z, hz, rfl⟩ := hp
      obtain ⟨z', hz', e⟩ := hp'
      exact ht.cut_apart b b' hne z hz z' hz' e.symm)
  choose P hPo hPax hPd using exists_drawing_nhd ht
  have htube : ∀ b : SpineCut M, ∃ W₀ > (0 : ℝ), ∃ N : Set (ℝ × ℝ × ℝ), IsOpen N ∧
      N ⊆ P b ∩ strandTube (orientedStrand M.graph.diagram b.1.1)
        (orientedFraming M.graph.diagram b.1.1) ⁻¹' N' b ∧ _ := fun b =>
    exists_arc_tube (ht.cut_arc b)
      (P := P b ∩ strandTube (orientedStrand M.graph.diagram b.1.1)
        (orientedFraming M.graph.diagram b.1.1) ⁻¹' N' b)
      ((hPo b).inter ((hN'o b).preimage
        (contDiff_strandTube contDiff_orientedStrand contDiff_orientedFraming).continuous))
      (fun s hs => ⟨hPax b s hs, by
        obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc
          ((cutEnd_false_le b).trans (by linarith [two_le_cutEnd_true b]))
          (ht.cut_smooth b).1.continuous.continuousOn hs
        rw [mem_preimage, strandTube_axis]
        exact hKN' b ⟨z, hz, rfl⟩⟩)
      (fun s hs c q hq e => by
        obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc
          ((cutEnd_false_le b).trans (by linarith [two_le_cutEnd_true b]))
          (ht.cut_smooth b).1.continuous.continuousOn hs
        exact ht.cut_plaque b z hz c q hq e)
  choose W₀ hW₀ N hNo hNP hbox hinj hdet hax using htube
  have hm : ∀ b, Monotone (f b) := fun b => (strictMono_of_deriv_pos (ht.cut_smooth b).2).monotone
  have hmem : ∀ b, ∀ p : ℝ × ℝ × ℝ, (p.1, p.2.1) ∈ unitSquare →
      p.2.2 ∈ Icc (cutEnd M b false) (cutEnd M b true) →
        columnScale (2 * W₀ b) (f b) p ∈ N b := fun b p hp hz => by
    obtain ⟨h1, h2⟩ := abs_columnScale_le (w := 2 * W₀ b) (f := f b)
      (by linarith [hW₀ b]) hp
    exact hbox b _ (by linarith) (by linarith) ⟨hm b hz.1, hm b hz.2⟩
  refine ⟨fun b => 2 * W₀ b, N, fun b => by linarith [hW₀ b], hNo, hinj, hdet,
    fun b p hp hz => ⟨hmem b p hp hz, fun hs => ?_, fun hzH => ?_⟩,
    fun b b' hne p p' hp hz hp' hz' e => ?_⟩
  · obtain ⟨h1, h2⟩ := hax b _ (hmem b p hp hz) hs
    simp only [columnScale, mul_eq_zero, OfNat.ofNat_ne_zero, (hW₀ b).ne', false_or,
      sub_eq_zero] at h1 h2
    exact ⟨h1, h2⟩
  · exact hPd b _ (hNP b (hmem b p hp hz)).1 p.2.2 hzH rfl
  · refine Set.disjoint_left.1 (hN'd hne) ?_ (hNP b' (hmem b' p' hp' hz')).2
    have := (hNP b (hmem b p hp hz)).2
    rw [mem_preimage] at this
    simp only [framedColumn, Function.comp_apply] at e
    rwa [e] at this

/-- **The columns of the ribbons.** -/
theorem exists_edgeColumns (K : VertexRegions M) (ht : IsFrameTimes M K.δ K.low K.high f g) :
    ∃ (region : SpineRegion M → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
      (regionDom : SpineRegion M → Set (ℝ × ℝ × ℝ)),
      (∀ c, region (.inl c) = K.region c) ∧
      (∀ R, IsChartInto (drawingSpace M) column (regionDom R) (region R)) ∧
      (Pairwise fun R R' => Disjoint (region R '' column) (region R' '' column)) ∧
      (∀ r z, region (.inr r) (1 / 2, 1 / 2, z) = orientedStrand M.graph.diagram r (g r z)) ∧
      (∀ r, ∀ p ∈ column, region (.inr r) p ∈ M.graph.diagram.support →
        p.1 = 1 / 2 ∧ p.2.1 = 1 / 2) ∧
      ∀ (col : Fin M.graph.diagram.graph.ribbons → C) (r),
        {z ∈ shape M.graph.diagram col | z.1 ∈ region (.inr r) '' columnSlab} =
          (Figure.map (region (.inr r))
            (rowLines (.of (col r, true)) (fun a _ => a) (Ioo (-1) 2), ∅)).1 := by
  let Kc : SpineRegion M → Set (ℝ × ℝ × ℝ) := Sum.elim (fun c => K.region c '' column)
    fun r => (fun z => orientedStrand M.graph.diagram r (g r z)) '' Icc (-1 : ℝ) 2
  have hedge : ∀ c r, Disjoint (Kc (.inl c)) (Kc (.inr r)) := fun c r =>
    Set.disjoint_left.2 fun x hx hx' => by
      obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨z, hz, e⟩ := hx'
      have hs := orientedStrand_mem_support ((ht.edge_arc r).mem_strandDomain (s := g r z)
        ⟨(strictMono_of_deriv_pos (ht.edge_smooth r).2).monotone hz.1,
          (strictMono_of_deriv_pos (ht.edge_smooth r).2).monotone hz.2⟩)
      rcases (K.meet c p hp (e ▸ hs)).2 with ⟨q, hq, e'⟩ | ⟨i, t, hti, e'⟩
      · exact ht.edge_plaque r z hz c q hq (e.trans e')
      · exact ht.edge_leg r z hz c i t hti (e.trans e')
  obtain ⟨N', hN'o, hKN', hN'd⟩ := exists_pairwise_disjoint_open (K := Kc)
    (fun R => by
      rcases R with c | r
      · exact isCompact_column.image_of_continuousOn
          ((K.region_chart c).2.2.1.continuousOn.mono (K.region_chart c).2.1)
      · exact isCompact_Icc.image
          (contDiff_orientedStrand.continuous.comp (ht.edge_smooth r).1.continuous))
    (fun R R' hne => by
      rcases R with c | r <;> rcases R' with c' | r'
      · exact K.region_disjoint (fun h => hne (congrArg Sum.inl h))
      · exact hedge c r'
      · exact (hedge c' r).symm
      · refine Set.disjoint_left.2 fun x hx hx' => ?_
        obtain ⟨z, hz, rfl⟩ := hx
        obtain ⟨z', hz', e⟩ := hx'
        refine hne (congrArg Sum.inr (orientedStrand_injective ?_ ?_ e.symm).1) <;>
          refine (ht.edge_arc _).mem_strandDomain ⟨?_, ?_⟩ <;>
          refine (strictMono_of_deriv_pos (ht.edge_smooth _).2).monotone ?_ <;>
          first | exact hz.1 | exact hz.2 | exact hz'.1 | exact hz'.2)
  have htube : ∀ r, ∃ W₀ > (0 : ℝ), ∃ N : Set (ℝ × ℝ × ℝ), IsOpen N ∧
      N ⊆ strandTube (orientedStrand M.graph.diagram r) (orientedFraming M.graph.diagram r) ⁻¹'
        (drawingSpace M ∩ N' (.inr r)) ∧ _ := fun r =>
    exists_arc_tube (ht.edge_arc r)
      (P := strandTube (orientedStrand M.graph.diagram r) (orientedFraming M.graph.diagram r) ⁻¹'
        (drawingSpace M ∩ N' (.inr r)))
      (((isOpen_drawingSpace M).inter (hN'o _)).preimage
        (contDiff_strandTube contDiff_orientedStrand contDiff_orientedFraming).continuous)
      (fun s hs => by
        obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 2)
          (ht.edge_smooth r).1.continuous.continuousOn hs
        rw [mem_preimage, strandTube_axis]
        exact ⟨⟨M.graph.support_subset_nhd ⟨orientedStrand_mem_support
          ((ht.edge_arc r).mem_strandDomain hs), ht.edge_open r z hz⟩, ht.edge_open r z hz⟩,
          hKN' (.inr r) ⟨z, hz, rfl⟩⟩)
      (fun s hs c q hq e => by
        obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 2)
          (ht.edge_smooth r).1.continuous.continuousOn hs
        exact ht.edge_plaque r z hz c q hq e)
  choose W₀ hW₀ N hNo hNP hbox hinj hdet hax using htube
  have hm : ∀ r, Monotone (g r) := fun r =>
    (strictMono_of_deriv_pos (ht.edge_smooth r).2).monotone
  have hmem : ∀ r, ∀ p ∈ column, columnScale (2 * W₀ r) (g r) p ∈ N r := fun r p hp => by
    obtain ⟨h1, h2⟩ := abs_columnScale_le (w := 2 * W₀ r) (f := g r) (by linarith [hW₀ r]) hp.1
    exact hbox r _ (by linarith) (by linarith) ⟨hm r hp.2.1, hm r hp.2.2⟩
  let region : SpineRegion M → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := Sum.elim K.region fun r =>
    framedColumn (orientedStrand M.graph.diagram r) (orientedFraming M.graph.diagram r)
      (2 * W₀ r) (g r)
  have hin : ∀ R, region R '' column ⊆ N' R := by
    rintro (c | r) x ⟨p, hp, rfl⟩
    · exact hKN' (.inl c) ⟨p, hp, rfl⟩
    · exact (hNP r (hmem r p hp)).2
  have haxis : ∀ r, ∀ p ∈ column, region (.inr r) p ∈ M.graph.diagram.support →
      p.1 = 1 / 2 ∧ p.2.1 = 1 / 2 := fun r p hp hs => by
    obtain ⟨h1, h2⟩ := hax r _ (hmem r p hp) hs
    simp only [columnScale, mul_eq_zero, OfNat.ofNat_ne_zero, (hW₀ r).ne', false_or,
      sub_eq_zero] at h1 h2
    exact ⟨h1, h2⟩
  refine ⟨region, Sum.elim K.regionDom fun r => columnScale (2 * W₀ r) (g r) ⁻¹'
      (N r ∩ strandTube (orientedStrand M.graph.diagram r) (orientedFraming M.graph.diagram r) ⁻¹'
        drawingSpace M), fun c => rfl, ?_,
    fun R R' hne => (hN'd hne).mono (hin R) (hin R'), fun r z => ?_, haxis, fun col r => ?_⟩
  · rintro (c | r)
    · exact K.region_chart c
    · exact isChartInto_framedColumn contDiff_orientedStrand contDiff_orientedFraming
        (isOpen_drawingSpace M) (hNo r) (hinj r) (hdet r) (by linarith [hW₀ r])
        (ht.edge_smooth r).1 (ht.edge_smooth r).2 (hmem r) fun p hp => (hNP r (hmem r p hp)).1
  · show framedColumn _ _ _ _ _ = _
    rw [framedColumn, Function.comp_apply, columnScale_middle, strandTube_axis]
  · refine shape_framedColumn (L := Ioo (-1) 2) (by linarith [hW₀ r]) (ht.edge_smooth r).1
      (ht.edge_smooth r).2 (fun t hti => (ht.edge_arc r).mem_strandDomain
        ⟨hm r hti.1.le, hm r hti.2.le⟩)
      (fun t hti => ht.edge_open r t (Ioo_subset_Icc_self hti))
      (fun p hp hpz => haxis r p ⟨hp, Ioo_subset_Icc_self hpz⟩) col

end SkeinStructure.GraphBasis

end
