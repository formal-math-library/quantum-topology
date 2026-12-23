/-
The graph over the surface under a finger is straight near the outgoing end.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.CutGraph

/-!
# The cut graph near the end

Below height `5` the figure of a pushed down finger consists of straight ribbons and of the band
of the arch, whose part above height `1` is straight as well.  The shift carries the latter down
to the end, so the cut graph is straight below height `4`, and it is the given graph elsewhere.

## Main results

* `DGGPR.Finger.Site.archBand_legs`: the band of the arch above height `1`.
* `DGGPR.Finger.Site.IsPushedDown.figure_below`, `support_below`: a pushed down finger below `4`.
* `DGGPR.Finger.Site.IsPushedDown.exists_cut`: the cut graph.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Manifold

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} {F : ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

/-- Straight ribbons over a union of sets of marked points. -/
theorem ribbonsOver_marks_union (Ψ : ℝ × F.carrier → X) (P Q : Set (MarkedPoint C F))
    (I : Set ℝ) : ribbonsOver Ψ (P ∪ Q) I = ribbonsOver Ψ P I ∪ ribbonsOver Ψ Q I :=
  biUnion_union _ _ _

/-- A figure over a marked point is not empty. -/
theorem coreFigure_nonempty (Ψ : ℝ × F.carrier → X) (p : MarkedPoint C F) (v : ℝ) :
    (coreFigure Ψ p v).Nonempty :=
  ⟨_, 1, one_pos, 1, one_pos, 0, rfl⟩

namespace Finger

variable {R S : DecoratedSurface C} {W : BordismB R.surface S.surface} (σ : Site S)

/-- The marks of the surface under a finger. -/
theorem Site.marks_surface : σ.surface.marks = S.marks ∪ range σ.mark := by
  refine Set.ext fun p => σ.mem_marks_surface.trans ?_
  exact ⟨fun h => h.symm.imp id fun ⟨top, e⟩ => ⟨top, e.symm⟩,
    fun h => h.symm.imp (fun ⟨top, e⟩ => ⟨top, e.symm⟩) id⟩

/-- **The band of the arch above height `1`** consists of the straight ribbons over the marked
points under the legs. -/
theorem Site.archBand_legs {c : ℝ} (hc : c ≤ 5) :
    archBand (σ.outWindow W) σ.spot.colour {b | arch b 2 < c ∧ 1 / 2 < b ^ 2} =
      ribbonsOver (collarLine W.outCollar true) (range σ.mark)
        {v | -outward true * v ∈ Ioo 1 c} := by
  ext z
  rw [mem_ribbonsOver_iff]
  constructor
  · rintro ⟨b, ⟨hb5, hb⟩, hz⟩
    obtain ⟨top, htop⟩ := exists_leg hb.le (sq_lt_of_arch_height_lt (hb5.trans_le hc))
    refine ⟨_, mem_range_self top, -arch b 2, ?_, (σ.archBand_leg W htop).subset ⟨b, rfl, hz⟩⟩
    simpa [outward] using And.intro ((one_lt_arch_height_iff b).2 hb) hb5
  · rintro ⟨_, ⟨top, rfl⟩, v, hv, hz⟩
    have hv' : 1 < -v ∧ -v < c := by simpa [outward] using hv
    obtain ⟨b, hpos, hb₁, hb₂, he⟩ :=
      exists_arch_height_eq (abs_outward top) (u := -v) ⟨hv'.1.le, hv'.2.le.trans hc⟩
    have htop : b ∈ legRange top := by
      have h2 : (outward top * b) ^ 2 = b ^ 2 := by
        rw [mul_pow, sq (outward top), outward_mul_outward, one_mul]
      exact ⟨by nlinarith, by nlinarith⟩
    have hh : arch b 2 = -v := by simp [he]
    have hz' : z ∈ coreFigure (collarLine W.outCollar true) (σ.mark top) (-arch b 2) := by
      rwa [hh, neg_neg]
    obtain ⟨b', hb', r⟩ := (σ.archBand_leg W htop).ge hz'
    rw [mem_singleton_iff] at hb'
    subst b'
    exact ⟨b, ⟨hh ▸ hv'.2, (one_lt_arch_height_iff b).1 (hh ▸ hv'.1)⟩, r⟩

variable {σ}
variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {T : CobordismGraph (S := R) (S' := S) W} (hpd : σ.IsPushedDown T)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The parameters below height `ε` in a collar. -/
theorem mem_image_collar_iff {q : EuclideanHalfSpace 1 × S.surface.carrier} {ε : ℝ} :
    W.outCollar q ∈ W.outCollar '' {q | halfLineCoord q.1 < ε} ↔ halfLineCoord q.1 < ε :=
  W.injective_outCollar.mem_set_image

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The height of a point of the window. -/
theorem Site.outWindow_mem_iff (σ : Site S) {p : E3} (hp : 0 ≤ p 2) {ε : ℝ} :
    σ.outWindow W p ∈ W.outCollar '' {q | halfLineCoord q.1 < ε} ↔ p 2 < ε := by
  rw [Site.outWindow, mem_image_collar_iff, halfLineCoord_mk_of_nonneg hp]

include hpd

/-- A pushed down finger below height `4`: straight ribbons and the band of the arch. -/
theorem Site.IsPushedDown.figure_below {ε : ℝ} (hε : ε ≤ 5) :
    {z ∈ T.figure.1 | z.1 ∈ W.outCollar '' {q | halfLineCoord q.1 < ε}} =
      ribbonsOver (collarLine W.outCollar true) S.marks {v | -outward true * v ∈ Ioo 0 ε} ∪
        archBand (σ.outWindow W) σ.spot.colour {b | arch b 2 < ε} := by
  ext z
  constructor
  · rintro ⟨hz, hzU⟩
    rcases hpd.figure_eq.subset ⟨hz, image_mono (fun q hq => lt_of_lt_of_le hq hε) hzU⟩ with
      h | h
    · obtain ⟨m, hm, v, hv, hzv⟩ := mem_ribbonsOver_iff.1 h
      refine Or.inl (mem_ribbonsOver_iff.2 ⟨m, hm, v, ⟨hv.1, ?_⟩, hzv⟩)
      rw [fst_of_mem_coreFigure hzv, collarLine, mem_image_collar_iff,
        halfLineCoord_mk_of_nonneg hv.1.le] at hzU
      exact hzU
    · obtain ⟨b, hb, he, -⟩ := fst_of_mem_archBand h
      rw [he, σ.outWindow_mem_iff (le_trans (by norm_num) (two_thirds_le_arch_height b))] at hzU
      obtain ⟨b', hb', r⟩ := h
      refine Or.inr ⟨b', ?_, r⟩
      have e : σ.outWindow W (arch b') = σ.outWindow W (arch b) := by
        obtain ⟨α, -, β, -, γ, rfl⟩ := r
        exact he
      rw [injective_arch (σ.injOn_outWindow W (le_trans (by norm_num) (two_thirds_le_arch_height b'))
        (le_trans (by norm_num) (two_thirds_le_arch_height b)) e)]
      exact hzU
  · rintro (h | h)
    · obtain ⟨m, hm, v, hv, hzv⟩ := mem_ribbonsOver_iff.1 h
      refine ⟨(hpd.figure_eq.ge (Or.inl (mem_ribbonsOver_iff.2
        ⟨m, hm, v, ⟨hv.1, hv.2.trans_le hε⟩, hzv⟩))).1, ?_⟩
      rw [fst_of_mem_coreFigure hzv, collarLine, mem_image_collar_iff,
        halfLineCoord_mk_of_nonneg hv.1.le]
      exact hv.2
    · obtain ⟨b, hb, r⟩ := h
      refine ⟨(hpd.figure_eq.ge (Or.inr ⟨b, lt_of_lt_of_le hb hε, r⟩)).1, ?_⟩
      obtain ⟨α, -, β, -, γ, rfl⟩ := r
      exact (σ.outWindow_mem_iff (le_trans (by norm_num) (two_thirds_le_arch_height b))).2 hb

/-- **The cut graph**: straight below height `4` over the surface under the finger, and the given
graph elsewhere. -/
theorem Site.IsPushedDown.exists_cut :
    ∃ T' : CobordismGraph (S := R) (S' := σ.surface) W,
      T'.IsStraightBelow W.outCollar true σ.surface.marks 4 ∧
      (∀ w ∉ W.outCollar '' {q | halfLineCoord q.1 < 4}, (w ∈ T'.support ↔ w ∈ T.support)) ∧
      {z ∈ T'.figure.1 | z.1 ∉ W.outCollar '' {q | halfLineCoord q.1 < 4}} =
        {z ∈ T.figure.1 | z.1 ∉ W.outCollar '' {q | halfLineCoord q.1 < 4}} ∧
      T'.figure.2 = T.figure.2 := by
  obtain ⟨T', Ψ, hΨw, hΨid, hΨd, hfig, hsq⟩ := hpd.exists_cutGraph
  set U := W.outCollar '' {q | halfLineCoord q.1 < 4}
  set F := fun z : Σ x : W.carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C =>
    (⟨Ψ z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Ψ z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Ψ z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)
  have hfig' : T'.figure.1 = F '' {z ∈ T.figure.1 | z.1 ∉ σ.cutSet W} := hfig
  have hFid : ∀ z, z.1 ∉ σ.shiftRange W → F z = z := fun z hz =>
    BordismFigure.map_point_eq_self z (hΨid _ hz)
  -- the shift keeps the region below `4`
  have hmove : ∀ w, Ψ w ∈ U ↔ w ∈ U := fun w => by
    by_cases hw : w ∈ σ.shiftRange W
    · refine iff_of_true ?_ (σ.shiftRange_subset hw)
      obtain ⟨p, ⟨hp, hp0⟩, rfl⟩ := hw
      rw [hΨw p hp0]
      refine ⟨_, ?_, rfl⟩
      show halfLineCoord (halfLineMk (legShift p 2)) < 4
      rw [halfLineCoord_mk]
      exact max_lt (by linarith [height_le_of_mem_legSupport (legShift_mem hp)]) (by norm_num)
    · rw [(hΨid w hw).self_of_nhds]
      rfl
  have hbelow := hpd.figure_below (ε := 4) (by norm_num)
  -- the straight ribbons over the old marks stay
  have hold : ∀ {z}, z ∈ ribbonsOver (collarLine W.outCollar true) S.marks
      {v | -outward true * v ∈ Ioo 0 4} → F z = z ∧ z.1 ∉ σ.cutSet W := fun {z} hz => by
    obtain ⟨m, hm, v, -, hzv⟩ := mem_ribbonsOver_iff.1 hz
    rw [fst_of_mem_coreFigure hzv, collarLine]
    refine ⟨hFid z ?_, ?_⟩
    · rw [fst_of_mem_coreFigure hzv, collarLine]
      rintro ⟨p, -, e⟩
      exact σ.collar_ne_outWindow hm _ p e.symm
    · rintro ⟨p, -, e⟩
      exact σ.collar_ne_outWindow hm _ p e.symm
  -- the legs go down to the end
  have hleg : ∀ top h, h ∈ Ioo (1 : ℝ) 4 →
      F '' coreFigure (collarLine W.outCollar true) (σ.mark top) (-h) =
          coreFigure (collarLine W.outCollar true) (σ.mark top) (-lower h) ∧
        coreFigure (collarLine W.outCollar true) (σ.mark top) (-h) ⊆
          {z | (z ∈ T.figure.1 ∧ z.1 ∉ σ.cutSet W) ∧ z.1 ∈ U} := fun top h hh => by
    have hv : -h ∈ {v : ℝ | -outward true * v ∈ Ioo (1 : ℝ) 4} := by
      simpa [outward] using hh
    have hsub : coreFigure (collarLine W.outCollar true) (σ.mark top) (-h) ⊆
        {z | (z ∈ T.figure.1 ∧ z.1 ∉ σ.cutSet W) ∧ z.1 ∈ U} := by
      intro z hz
      obtain ⟨b, ⟨hb4, hb⟩, r⟩ := (σ.archBand_legs (W := W) (by norm_num : (4 : ℝ) ≤ 5)).ge
        (mem_ribbonsOver_iff.2 ⟨_, mem_range_self top, _, hv, hz⟩)
      obtain ⟨hzT, hzU⟩ := hbelow.ge (Or.inr ⟨b, hb4, r⟩)
      refine ⟨⟨hzT, ?_⟩, hzU⟩
      obtain ⟨α, -, β, -, γ, rfl⟩ := r
      rintro ⟨_, ⟨b', hb', rfl⟩, e⟩
      have := injective_arch (σ.injOn_outWindow W
        (le_trans (by norm_num) (two_thirds_le_arch_height b'))
        (le_trans (by norm_num) (two_thirds_le_arch_height b)) e)
      subst this
      exact hb.not_ge hb'
    refine ⟨σ.image_coreFigure_leg hΨw top hh.1 ?_, hsub⟩
    obtain ⟨z, hz⟩ := coreFigure_nonempty (collarLine W.outCollar true) (σ.mark top) (-h)
    obtain ⟨⟨hzT, hzc⟩, -⟩ := hsub hz
    have e : σ.outWindow W !₂[0, outward top, h] = z.1 := by
      rw [fst_of_mem_coreFigure hz, σ.outWindow_eq_collarLine, Site.planePart_leg]
      rfl
    rw [e]
    exact hΨd z hzT hzc
  have hstraight : {z ∈ T'.figure.1 | z.1 ∈ U} =
      ribbonsOver (collarLine W.outCollar true) σ.surface.marks
        {v | -outward true * v ∈ Ioo 0 4} := by
    rw [σ.marks_surface, ribbonsOver_marks_union]
    ext z
    constructor
    · rintro ⟨hz, hzU⟩
      rw [hfig'] at hz
      obtain ⟨z₀, ⟨hz₀, hz₀c⟩, rfl⟩ := hz
      rcases hbelow.subset ⟨hz₀, (hmove _).1 hzU⟩ with h | ⟨b, hb, r⟩
      · rw [(hold h).1]
        exact Or.inl h
      · have hb' : 1 / 2 < b ^ 2 := not_le.1 fun hle => hz₀c (by
          obtain ⟨α, -, β, -, γ, rfl⟩ := r
          exact ⟨_, ⟨b, hle, rfl⟩, rfl⟩)
        obtain ⟨_, ⟨top, rfl⟩, v, hv, hzv⟩ := mem_ribbonsOver_iff.1
          ((σ.archBand_legs (W := W) (by norm_num : (4 : ℝ) ≤ 5)).subset ⟨b, ⟨hb, hb'⟩, r⟩)
        have hv' : -v ∈ Ioo (1 : ℝ) 4 := by simpa [outward] using hv
        refine Or.inr (mem_ribbonsOver_iff.2 ⟨_, mem_range_self top, -lower (-v), ?_,
          (hleg top (-v) hv').1.subset (mem_image_of_mem F (by rwa [neg_neg]))⟩)
        simp only [mem_ofPred_eq, outward, if_true, mem_Ioo]
        have h1 := strictMono_lower hv'.1
        have h4 := strictMono_lower hv'.2
        rw [lower_one] at h1
        rw [lower_of_le (u := (4 : ℝ)) (by norm_num)] at h4
        constructor <;> linarith
    · rintro (hz | hz)
      · obtain ⟨hzT, hzU⟩ := hbelow.ge (Or.inl hz)
        exact ⟨hfig'.ge ⟨z, ⟨hzT, (hold hz).2⟩, (hold hz).1⟩, hzU⟩
      · obtain ⟨_, ⟨top, rfl⟩, v, hv, hzv⟩ := mem_ribbonsOver_iff.1 hz
        have hv' : 0 < -v ∧ -v < 4 := by simpa [outward] using hv
        obtain ⟨h, hh⟩ := surjective_lower (-v)
        have hh1 : h ∈ Ioo (1 : ℝ) 4 :=
          ⟨strictMono_lower.lt_iff_lt.1 (by rw [lower_one, hh]; exact hv'.1),
            strictMono_lower.lt_iff_lt.1 (by rw [lower_of_le (u := (4 : ℝ)) (by norm_num), hh]; exact hv'.2)⟩
        obtain ⟨z₀, hz₀, rfl⟩ := (hleg top h hh1).1.ge (by rwa [hh, neg_neg])
        obtain ⟨hz₀T, hz₀U⟩ := (hleg top h hh1).2 hz₀
        exact ⟨hfig'.ge (mem_image_of_mem F hz₀T), (hmove _).2 hz₀U⟩
  have houtside : {z ∈ T'.figure.1 | z.1 ∉ U} = {z ∈ T.figure.1 | z.1 ∉ U} := by
    ext z
    constructor
    · rintro ⟨hz, hzU⟩
      rw [hfig'] at hz
      obtain ⟨z₀, ⟨hz₀, -⟩, rfl⟩ := hz
      have h : z₀.1 ∉ U := fun h => hzU ((hmove _).2 h)
      rw [hFid z₀ fun hm => h (σ.shiftRange_subset hm)]
      exact ⟨hz₀, h⟩
    · rintro ⟨hz, hzU⟩
      exact ⟨hfig'.ge ⟨z, ⟨hz, fun h => hzU (σ.cutSet_subset h)⟩,
        hFid z fun h => hzU (σ.shiftRange_subset h)⟩, hzU⟩
  have hcoup : ∀ w ∈ T.figure.2, Disjoint (range w.1) U := fun w hw =>
    (hpd.disjoint_coupon w hw).mono_right (image_mono fun q (hq : halfLineCoord q.1 < 4) =>
      show halfLineCoord q.1 < 5 by linarith)
  refine ⟨T', ⟨fun q hq => ?_, hstraight, fun w hw => hcoup w (hsq ▸ hw)⟩, fun w hw => ?_,
    houtside, hsq⟩
  · have hqU : W.outCollar q ∈ U := mem_image_of_mem _ hq
    constructor
    · intro h
      unfold CobordismGraph.support at h
      rw [T'.iUnion_chart_image_support_eq] at h
      rcases h with ((⟨z, hz, he⟩ | hc) | ⟨y, -, he⟩) | ⟨y, hy, he⟩
      · obtain ⟨m, hm, v, -, hzv⟩ := mem_ribbonsOver_iff.1
          (hstraight.subset ⟨hz, (show z.1 ∈ U from he ▸ hqU)⟩)
        rw [fst_of_mem_coreFigure hzv] at he
        exact ⟨m, hm, (Prod.ext_iff.1 (W.injective_outCollar he)).2⟩
      · obtain ⟨w, hw, hw'⟩ := mem_iUnion₂.1 hc
        exact absurd hqU (Set.disjoint_left.1 (hcoup w (hsq ▸ hw)) hw')
      · exact absurd he (W.inCollar_ne_outCollar _ _)
      · exact (Prod.ext_iff.1 (W.injective_outCollar he)).2 ▸ hy
    · rintro ⟨m, hm, he⟩
      rcases (halfLineCoord_nonneg q.1).eq_or_lt with h0 | h0
      · refine Or.inr ⟨m.pt, ⟨m, hm, rfl⟩, congrArg W.outCollar (Prod.ext ?_ he)⟩
        rw [← halfLineMk_coord q.1, ← h0]
      · obtain ⟨z, hz⟩ := coreFigure_nonempty (collarLine W.outCollar true) m (-halfLineCoord q.1)
        have hzr : z ∈ ribbonsOver (collarLine W.outCollar true) σ.surface.marks
            {v | -outward true * v ∈ Ioo 0 4} :=
          mem_ribbonsOver_iff.2 ⟨m, hm, _, by simpa [outward] using ⟨h0, hq⟩, hz⟩
        refine Or.inl (Or.inl ?_)
        rw [T'.iUnion_chart_image_support_eq]
        refine Or.inl ⟨z, (hstraight.ge hzr).1, ?_⟩
        rw [fst_of_mem_coreFigure hz, collarLine]
        simp [outward, he]
  · have hend : ∀ y, W.outEnd y ≠ w := fun y e => hw (e ▸ ⟨(halfLineMk 0, y), by
      show halfLineCoord (halfLineMk 0) < 4
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      norm_num, rfl⟩)
    have hfst : w ∈ Sigma.fst '' T'.figure.1 ↔ w ∈ Sigma.fst '' T.figure.1 := by
      constructor <;> rintro ⟨z, hz, rfl⟩
      · exact ⟨z, (houtside.subset ⟨hz, hw⟩).1, rfl⟩
      · exact ⟨z, (houtside.ge ⟨hz, hw⟩).1, rfl⟩
    simp only [CobordismGraph.support, T'.iUnion_chart_image_support_eq,
      T.iUnion_chart_image_support_eq, mem_union, hsq, hfst]
    refine or_congr Iff.rfl (iff_of_false ?_ ?_) <;> exact fun ⟨y, _, e⟩ => hend y e

end Finger

end DGGPR

end
