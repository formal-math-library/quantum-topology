/-
The models spliced into the frames do not change the vector.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.ChartFigure
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.ChartVectors
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.RegionOn
import Canon.DefectTQFT.Proofs.FRS.Realisation.Contents
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.ModelValue
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Replace.Points

/-!
# The vectors of the fragments

The chart around a field shows the field alone in a prepared network and the sketch of the fragment
with one exit in the model along the bend of the chart.  The two sketches have one value, and
outside the slab of the chart the two networks show the same in the frame.  Replacing the
contents of one frame after the other therefore keeps the vector.

## Main results

* `DefectTQFT.FRS.fillingVector_eq_of_frame`: one frame replaced.
* `DefectTQFT.FRS.haveEqualVectors_fragments`: the splice of the model along the bend of the
  chart has equal vectors.
-/

open CategoryTheory MonoidalCategory Set Filter DGGPR
open RibbonGraphB (Figure Boundary Diagram unitSquare)
open DGGPR.Spanning (column columnSlab)
open DefectTQFT.RT (drawingColumn)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

theorem chartBend_low {y : ℝ} (hy : y ≤ -8) : chartBend y = 2 :=
  chartBend_of_le (by linarith [chartEps_le])

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk}
  (F : BulkFrame X b) {m : ℝ}

omit [RightRigidCategory C] in
/-- Over the levels of the chart the places of the middle line are in the slab. -/
theorem BulkFrame.middlePlaces_mem_slab {p : (ℝ × ℝ) × ℝ} (hp : p ∈ middlePlaces)
    (hy : p.1.2 ∈ Ioo (1 - 7 * chartEps) (11 / 2 + chartEps)) :
    (F p.1, (0 : ℝ)) ∈ F.fragmentMap 9 (11 / 2) m '' columnSlab := by
  obtain ⟨⟨x, y⟩, w⟩ := p
  obtain ⟨h2, -, -⟩ := hp
  dsimp only at h2 hy ⊢
  subst h2
  exact F.mem_image_slab (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ hy
    (warp_of_weight (weights_of_far (by norm_num) (by norm_num)).1)

omit [RightRigidCategory C] in
/-- Over the levels of the chart the places of the model are in the slab. -/
theorem BulkFrame.modelPlaces_mem_slab {p : (ℝ × ℝ) × ℝ} (hp : p ∈ modelPlaces chartBend)
    (hy : p.1.2 ∈ Ioo (1 - 7 * chartEps) (11 / 2 + chartEps)) :
    (F p.1, (0 : ℝ)) ∈ F.fragmentMap 9 (11 / 2) m '' columnSlab := by
  obtain ⟨⟨x, y⟩, w⟩ := p
  obtain ⟨r, hr, ⟨⟨h1, h2⟩, -⟩, hx, -⟩ := hp
  dsimp only at h1 h2 hy hx ⊢
  subst hx
  have := chartEps_pos
  have := chartEps_le
  have hl : y ∈ Icc r.levels.1 r.levels.2 := by
    refine ⟨?_, ?_⟩ <;> cases r <;>
      simp only [ExitRibbon.levels, ExitRibbon.modelSpan] at h1 h2 ⊢ <;>
      first | assumption | exact absurd rfl hr.1 | exact absurd rfl hr.2 | linarith [hy.1, hy.2]
  exact F.mem_image_slab (by norm_num) (by norm_num) (Ioo_subset_Icc_self (r.place_bounds hl)) hy
    (r.eventually_warp hr hl).self_of_nhds

end

/-- Outside the levels of the chart the middle line is the line of the model. -/
theorem modelPlaces_of_middlePlaces {p : (ℝ × ℝ) × ℝ} (hp : p ∈ middlePlaces)
    (hy : p.1.2 ∉ Ioo (1 - 7 * chartEps) (11 / 2 + chartEps)) : p ∈ modelPlaces chartBend := by
  obtain ⟨⟨x, y⟩, w⟩ := p
  obtain ⟨h1, h2, h3⟩ := hp
  dsimp only at h1 h2 h3 hy ⊢
  have := chartEps_pos
  have := chartEps_le
  subst h1 h3
  rcases le_or_gt y (1 - 7 * chartEps) with h | h
  · have hev : chartBend =ᶠ[𝓝 y] fun _ => (2 : ℝ) :=
      mem_of_superset (Iio_mem_nhds (show y < 1 - 29 / 5 * chartEps by linarith))
        fun z hz => chartBend_of_le (le_of_lt hz)
    refine ⟨.into, ⟨by decide, by decide⟩, ⟨⟨?_, ?_⟩, ?_, by linarith⟩, hev.self_of_nhds.symm, ?_⟩
    all_goals simp only [ExitRibbon.modelSpan, ExitRibbon.modelPlace]
    · rcases h2 with h2 | h2 <;> linarith [h2.1]
    · linarith
    · rcases h2 with h2 | h2 <;> linarith [h2.1]
    · rw [hev.deriv_eq, deriv_const]
  · have h6 : 11 / 2 + chartEps ≤ y := not_lt.1 fun h' => hy ⟨h, h'⟩
    have h7 : y < 7 := by rcases h2 with h2 | h2 <;> linarith [h2.1, h2.2]
    refine ⟨.out, ⟨by decide, by decide⟩, ⟨⟨?_, ?_⟩, by linarith, h7⟩, rfl, ?_⟩
    all_goals simp only [ExitRibbon.modelSpan, ExitRibbon.modelPlace, ExitRibbon.place]
    · linarith
    · linarith
    · exact (deriv_const y (2 : ℝ)).symm

/-- Outside the levels of the chart the model has only the middle line. -/
theorem middlePlaces_of_modelPlaces {p : (ℝ × ℝ) × ℝ} (hp : p ∈ modelPlaces chartBend)
    (hy : p.1.2 ∉ Ioo (1 - 7 * chartEps) (11 / 2 + chartEps)) : p ∈ middlePlaces := by
  obtain ⟨⟨x, y⟩, w⟩ := p
  obtain ⟨r, hr, ⟨⟨h1, h2⟩, h3, h4⟩, hx, hw⟩ := hp
  dsimp only at h1 h2 h3 h4 hy hx hw ⊢
  have := chartEps_pos
  have := chartEps_le
  rcases le_or_gt y (1 - 7 * chartEps) with h | h
  · obtain rfl : r = .into := by
      cases r <;> simp only [ExitRibbon.levels, ExitRibbon.modelSpan] at h1 h2 <;>
        first | rfl | exact absurd rfl hr.1 | exact absurd rfl hr.2 | (exfalso; linarith)
    have hev : chartBend =ᶠ[𝓝 y] fun _ => (2 : ℝ) :=
      mem_of_superset (Iio_mem_nhds (show y < 1 - 29 / 5 * chartEps by linarith))
        fun z hz => chartBend_of_le (le_of_lt hz)
    simp only [ExitRibbon.modelPlace] at hx hw
    exact ⟨hx.trans hev.self_of_nhds, Or.inl ⟨h3, by linarith⟩,
      hw.trans (by rw [hev.deriv_eq, deriv_const])⟩
  · have h6 : 11 / 2 + chartEps ≤ y := not_lt.1 fun h' => hy ⟨h, h'⟩
    obtain rfl : r = .out := by
      cases r <;> simp only [ExitRibbon.levels, ExitRibbon.modelSpan] at h1 h2 <;>
        first | rfl | exact absurd rfl hr.1 | exact absurd rfl hr.2 | (exfalso; linarith)
    simp only [ExitRibbon.modelPlace, ExitRibbon.place] at hx hw
    exact ⟨hx, Or.inr ⟨by linarith, h4⟩, hw.trans (deriv_const y (2 : ℝ))⟩

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {F : ∀ b, BulkFrame X b} {m κ : X.Bulk → ℝ}

omit [IsAlgClosed k] [RigidCategory C] in
/-- Off the slab of the chart both networks show the same in the frame. -/
theorem BulkFrame.contents_iff_off_slab {b : X.Bulk} (F : BulkFrame X b) {m κ : ℝ}
    {z : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C}
    (hz : z.1 ∉ F.fragmentMap 9 (11 / 2) m '' columnSlab) :
    z ∈ F.contents D m κ middlePlaces ↔ z ∈ F.contents D m κ (modelPlaces chartBend) :=
  F.contents_iff_of_window (fun _ hp hy => F.middlePlaces_mem_slab hp hy)
    (fun _ hp hy => F.modelPlaces_mem_slab hp hy)
    (fun _ hy => ⟨fun hp => modelPlaces_of_middlePlaces hp hy,
      fun hp => middlePlaces_of_modelPlaces hp hy⟩) hz

include hθ hd in
/-- **Networks which show the two contents in one frame, and the same outside it, give one
vector.** -/
theorem fillingVector_eq_of_frame (b : X.Bulk) (h₀ : IsColumnData D F m κ) {H H' : Network X}
    (hH : {z ∈ H.strandFigure D.height | z.1.1 ∈ F b '' coreRect} =
      (F b).contents D (m b) (κ b) middlePlaces)
    (hH' : {z ∈ H'.strandFigure D.height | z.1.1 ∈ F b '' coreRect} =
      (F b).contents D (m b) (κ b) (modelPlaces chartBend))
    (hc : {w ∈ H.couponFigure | ∃ q, (w.1 q).1 ∈ F b '' coreRect} =
      {w | ∃ _ : Unit,
        w.2 = Arrow.mk ((α_ (X.bulkLeft b) A (X.bulkRight b)).inv ≫ X.bulkField b) ∧
        RibbonGraphB.IsSameCoupon
          (fun q : unitSquare => (F b (4 * (q : ℝ × ℝ).1, 1 + (q : ℝ × ℝ).2), (0 : ℝ))) w.1})
    (hc' : {w ∈ H'.couponFigure | ∃ q, (w.1 q).1 ∈ F b '' coreRect} =
      {w | ∃ c : ExitCoupon, w.2 = Arrow.mk ((exitSketch A (X.bulkField b)).morph c) ∧
        RibbonGraphB.IsSameCoupon
          (fun q : unitSquare => (F b (c.modelSquare (q : ℝ × ℝ)), (0 : ℝ))) w.1})
    (hout : Network.AgreeOn D.height H H' (F b '' coreRect)ᶜ)
    {M M' : DecoratedCobordism DecoratedSurface.empty D.surface} (hM : IsCarried D H M)
    (hM' : IsCarried D H' M') :
    fillingVector Z.map Z.unit M = fillingVector Z.map Z.unit M' := by
  set G := F b
  have hm := h₀.pos b
  obtain ⟨hS₀, -, -⟩ := isWindow_bareChart b
  obtain ⟨hS₁, -, -⟩ := isWindow_exitChart b
  obtain ⟨-, e0, e1, -⟩ := fragmentLevel_values
  have hlow : ((exitChart b).row 0 hS₁.low).pts = ((bareChart b).row 0 hS₀.low).pts := by
    refine (GraphSketch.row_precomp _ e0 hS₁.low
      (isCut_exitSketch A _ (by simp [exitLevels]))).trans
      ((row_exitSketch_low A (X.bulkField b)).trans ?_)
    exact (GraphSketch.row_precomp _ e0 hS₀.low (isCut_bareSketch A _ (Or.inl rfl))).symm
  have hhigh : ((exitChart b).row 1 hS₁.high).pts = ((bareChart b).row 1 hS₀.high).pts := by
    refine (GraphSketch.row_precomp _ e1 hS₁.high
      (isCut_exitSketch A _ (by simp [exitLevels]))).trans
      ((row_exitSketch_high A (X.bulkField b)).trans ?_)
    exact (GraphSketch.row_precomp _ e1 hS₀.high (isCut_bareSketch A _ (Or.inr rfl))).symm
  set Φ := G.fragmentMap 9 (11 / 2) (m b)
  have hslab : ∀ {x : X.carrier × ℝ}, x ∈ Φ '' columnSlab → x.1 ∈ G '' coreRect := by
    rintro _ ⟨p, hp, rfl⟩
    exact G.fst_mem_core (DGGPR.Spanning.columnSlab_subset_column hp)
  refine fillingVector_eq_of_sketches Z hθ hd
    (G.isSpaceMap_fragmentMap (D' := D) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hm
      (h₀.below b)) hS₀ hS₁ hlow hhigh
    (fun d₁ hf₁ => presentedVal_exitSketch_eq hθ.1.2 (X.bulkField b) (X.bulkField_mem b).2
      fragmentLevel contDiff_fragmentLevel e0 e1 hS₀ hS₁ ((bareChart b).isCentred_row 0 hS₀.low)
      ((bareChart b).isCentred_row 1 hS₀.high) rfl rfl (d₀ := (bareChart b).diagram hS₀) rfl hf₁)
    (G '' coreRect) (fun p hp => G.fst_mem_core hp) ?_ ?_ (hc.trans G.coupons_bareChart.symm)
    (hc'.trans G.coupons_exitChart.symm) (fun z hs => ?_) (fun w hq => ?_) hM hM'
  · rw [G.image_bareChart (D := D) (κ := κ b) hm, ← hH]
    exact Set.ext fun z => ⟨fun h => ⟨⟨h.1, hslab h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  · rw [G.image_exitChart (D := D) (κ := κ b) hm, ← hH']
    exact Set.ext fun z => ⟨fun h => ⟨⟨h.1, hslab h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  · by_cases hz : z.1.1 ∈ G '' coreRect
    · have a1 := Set.ext_iff.1 hH z
      have a2 := Set.ext_iff.1 hH' z
      simp only [mem_ofPred_eq, hz, and_true] at a1 a2
      exact a1.trans ((G.contents_iff_off_slab hs).trans a2.symm)
    · have a := Set.ext_iff.1 hout.1 z
      simpa only [mem_ofPred_eq, mem_compl_iff, hz, not_false_eq_true, and_true] using a
  · have ha := Set.ext_iff.1 hout.2 w
    have hex : ∃ q, (w.1 q).1 ∈ (G '' coreRect)ᶜ :=
      ⟨⟨(0, 0), by simp [unitSquare]⟩, hq _⟩
    simpa only [mem_ofPred_eq, hex, and_true] using ha

include hθ hd in
/-- **A network with the models in the frames of some insertions and the prepared one elsewhere
gives the vector of the prepared one.** -/
theorem Network.IsPrepared.fillingVector_eq_partReplaced {N : Network X}
    (hN : N.IsPrepared D depth proj F) (hcol : N.HasStandardColumns D F m κ)
    (h₀ : IsColumnData D F m κ) {M : DecoratedCobordism DecoratedSurface.empty D.surface}
    (hM : IsCarried D N M) {S : Set X.Bulk} (hS : S.Finite) :
    ∀ {H : Network X} {M' : DecoratedCobordism DecoratedSurface.empty D.surface},
      IsCarried D H M' →
      Network.AgreeOn D.height H (fragmentModel isBend_chartBend h₀) (fragmentRegionOn F S) →
      Network.AgreeOn D.height H N (fragmentRegionOn F S)ᶜ →
      fillingVector Z.map Z.unit M = fillingVector Z.map Z.unit M' := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    intro H M' hM' _ hout
    refine hM.fillingVector_eq Z (hM'.of_agreeOn_univ (hout.mono ?_))
    simp [fragmentRegionOn]
  | @insert b S hb hS ih =>
    intro H M' hM' hin hout
    obtain ⟨H₁, M₁, hM₁, hin₁, hout₁⟩ :=
      hN.exists_partReplaced hcol h₀ isBend_chartBend (fun _ => chartBend_low) hM S
    refine (ih hM₁ hin₁ hout₁).trans ?_
    have hsub : F b '' coreRect ⊆ (fragmentRegionOn F S)ᶜ := fun x hx hx' => by
      obtain ⟨b', hb', hxb'⟩ := mem_iUnion₂.1 hx'
      have hne : b ≠ b' := fun h => hb (h ▸ hb')
      exact (h₀.disjoint b b' hne).notMem_of_mem_left
        (image_mono (coreRect_subset.trans (F b).rect_subset) hx)
        (image_mono (coreRect_subset.trans (F b').rect_subset) hxb')
    have hsub' : F b '' coreRect ⊆ fragmentRegionOn F (insert b S) := fun x hx =>
      mem_iUnion₂.2 ⟨b, mem_insert _ _, hx⟩
    obtain ⟨f₁, c₁⟩ := hout₁.mono hsub
    obtain ⟨f₂, c₂⟩ := hin.mono hsub'
    refine fillingVector_eq_of_frame Z hθ hd b h₀ (f₁.trans (hN.frameFigure_eq hcol h₀ b))
      (f₂.trans (frameFigure_fragmentModel isBend_chartBend h₀ b))
      (c₁.trans (hN.frameCoupons_eq b))
      (c₂.trans (frameCoupons_fragmentModel isBend_chartBend h₀ b)) ?_ hM₁ hM'
    refine Network.AgreeOn.of_inter_of_sdiff (O := fragmentRegionOn F S)
      ((hin₁.trans (hin.mono ?_).symm).mono inter_subset_right)
      ((hout₁.mono fun x hx => hx.2).trans ((hout.mono ?_).symm))
    · exact biUnion_subset_biUnion_left (subset_insert b S)
    · rintro x ⟨hx, hS'⟩ h
      obtain ⟨b', hb', hxb'⟩ := mem_iUnion₂.1 h
      rcases hb' with rfl | hb'
      exacts [hx hxb', hS' (mem_iUnion₂.2 ⟨b', hb', hxb'⟩)]

include hθ hd in
/-- **The sketches in the charts have one value: the splice with the models along the bend of the
chart has the vectors of the prepared network.** -/
theorem haveEqualVectors_fragments {N H₀ : Network X}
    {M : DecoratedCobordism DecoratedSurface.empty D.surface}
    (hN : N.IsPrepared D depth proj F) (hcol : N.HasStandardColumns D F m κ)
    (h₀ : IsColumnData D F m κ) (hM : IsCarried D N M)
    (e₀ : Network.IsSplice (fragmentRegion F) (fragmentModel isBend_chartBend h₀) N.unpaired H₀) :
    HaveEqualVectors Z.map Z.unit D N H₀ := by
  have huniv : fragmentRegionOn F univ = fragmentRegion F := biUnion_univ _
  have hin : Network.AgreeOn D.height H₀ (fragmentModel isBend_chartBend h₀)
      (fragmentRegionOn F univ) :=
    huniv ▸ e₀.agreeOn_in fun c => Or.inl (fragmentModel_plaque_subset _ h₀ c)
  have hout : Network.AgreeOn D.height H₀ N (fragmentRegionOn F univ)ᶜ :=
    huniv ▸ ((e₀.agreeOn_out hN.plaque_unpaired_subset_or_disjoint).trans ⟨rfl, rfl⟩)
  obtain ⟨H, M', hM', hin', hout'⟩ :=
    hN.exists_partReplaced hcol h₀ isBend_chartBend (fun _ => chartBend_low) hM univ
  have hall : Network.AgreeOn D.height H H₀ univ :=
    Network.AgreeOn.of_inter_of_sdiff ((hin'.trans hin.symm).mono inter_subset_right)
      ((hout'.trans hout.symm).mono fun _ hx => hx.2)
  exact ⟨⟨fun _ => ⟨M', hM'.of_agreeOn_univ hall⟩, fun _ => ⟨M, hM⟩⟩, fun M₁ M₂ h₁ h₂ =>
    hN.fillingVector_eq_partReplaced Z hθ hd hcol h₀ h₁ finite_univ h₂ hin hout⟩

end DefectTQFT.FRS

end
