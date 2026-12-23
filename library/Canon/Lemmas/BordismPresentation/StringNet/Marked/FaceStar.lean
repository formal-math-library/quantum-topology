import Canon.Lemmas.BordismPresentation.StringNet.Marked.Arc
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Bundle
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Leg
import Canon.Lemmas.BordismPresentation.StringNet.Marked.RimValue

/-!
# One vertex at the centre of every face, with marked points

In the polygons shrunk a little a bundled graph with marked points is replaced by one vertex at the
centre with straight legs; in a marked face the first of them runs to the first corner, where the
edge from the marked point comes in.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w w' s v u t

variable {C : Type u}
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {D V E F : Type t} [Finite D] {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Δ : CellDecomposition σ M base}
  {o : _root_.StringNet.Orientation M} {Φ : Set F} {η : ℝ} {A : E → C} {Y : Φ → C}

variable (base o Y A) in
/-- Legs at the rim of a polygon in given points: the edge from the marked point, if there is one,
in `p none`, and the strands across the sides `d` in `p (some d)`. -/
noncomputable def rayLegs (p : Option D → ℂ) (f : F) : List (Leg C) :=
  (markEnds Y f).map (fun x => ⟨p none, x⟩) ++ (_root_.StringNet.walk M (base.1 f)).map fun d =>
    ⟨p (some d), (A (M.edge d), o.1 d)⟩

theorem map_colour_rayLegs (p : Option D → ℂ) (f : F) :
    (rayLegs base o A Y p f).map Leg.colour = faceEnds base o Y A f := by
  simp [rayLegs, faceEnds, Function.comp_def]

variable (base o Y A η) in
/-- The legs at the rim of a shrunk polygon: the edge from the marked point in the first corner, if
there is one, and the strands across the sides at their middles. -/
noncomputable def faceLegs (f : F) : List (Leg C) :=
  rayLegs base o A Y (fun y => y.elim 0 fun d => sideLinePoint base η d (1 / 2)) f

theorem map_colour_faceLegs (f : F) :
    (faceLegs base o η A Y f).map Leg.colour = faceEnds base o Y A f :=
  map_colour_rayLegs _ f

/-- The legs are listed along the rim. -/
theorem isRimList_faceLegs (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (f : F) :
    IsRimList (faceLegs base o η A Y f) := by
  refine List.pairwise_append.2 ⟨?_, ?_, fun x hx y hy => ?_⟩
  · rw [markEnds]
    split_ifs
    · exact List.pairwise_singleton _ _
    · exact .nil
  · have := isRimList_sides (base := base) (C := C) hη f
      (fun d => [((1 / 2 : ℝ), (A (M.edge d), o.1 d))]) (fun d => List.pairwise_singleton _ _)
      (fun d x hx => by
        rw [List.mem_singleton.1 hx]
        exact ⟨by linarith [hη.2], by linarith [hη.2]⟩)
    rw [← IsRimList]
    simpa [← List.map_eq_flatMap] using this
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
    have h : (1 / 2 - η) / (1 - 2 * η) = 1 / 2 := by
      rw [div_eq_iff (by linarith [hη.2])]
      ring
    obtain ⟨h0, h1, h2⟩ := sideStart_mem (base := base) d
    refine ⟨0, sideStart base d + sideDuration base d * ((1 / 2 - η) / (1 - 2 * η)), le_rfl, ?_, ?_,
      by simp [rim, Complex.ext_iff], rfl⟩ <;> rw [h] <;> linarith

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {U K : Set S}

/-- **A strand across an edge crosses the rims of the shrunk polygons at the middles of their
sides.** -/
theorem IsBundledOff.crossesAt {G : ColouredGraph C σ U} (H : IsBundledOff Δ o K G.toGraphData η A)
    (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (d : D) : CrossesAt G.toGraphData (faceDisc Δ (η / 4) (M.face d))
      ⟨sideLinePoint base (η / 4) d (1 / 2), (A (M.edge d), o.1 d)⟩ := by
  obtain ⟨e, ψ, hA, pm, pc, pI, pg⟩ := H.strand d
  have q : ∀ {x : ℝ}, x ∈ Icc (1 / 4 : ℝ) (3 / 4) → x ∈ Icc (0 : ℝ) 1 := fun hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h12 : (1 / 2 : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 4) := by constructor <;> norm_num
  have hη' : η / 4 ∈ Ioo (0 : ℝ) (1 / 4) := ⟨by linarith [hη.1], by linarith [hη.1, hη.2]⟩
  set lo := ψ (1 / 4)
  set hi := ψ (3 / 4)
  have hlo : lo < ψ (1 / 2) := pm (q ⟨le_rfl, by norm_num⟩) (q h12) (by norm_num)
  have hhi : ψ (1 / 2) < hi := pm (q h12) (q ⟨by norm_num, le_rfl⟩) (by norm_num)
  have hI : ψ (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨(pI (q ⟨le_rfl, by norm_num⟩)).1.trans_lt hlo,
      hhi.trans_le (pI (q ⟨by norm_num, le_rfl⟩)).2⟩
  set τ := cond (o.1 d) (ψ (1 / 2)) (1 - ψ (1 / 2)) with hτ
  refine ⟨e, τ, by rw [hτ]; cases o.1 d <;> simp <;> constructor <;> linarith [hI.1, hI.2], hA,
    ?_, ?_⟩
  · rw [faceDisc_sidePoint Δ hη']
    refine (pg _ (q h12)).trans ?_
    congr 2
    ring
  have hev : ∀ᶠ s in 𝓝[≠] τ, cond (o.1 d) s (1 - s) ∈ Ioo lo hi := by
    refine nhdsWithin_le_nhds ((show Continuous fun s : ℝ => cond (o.1 d) s (1 - s) by
      cases o.1 d <;> simp <;> fun_prop).continuousAt.preimage_mem_nhds (Ioo_mem_nhds ?_ ?_)) <;>
      rw [hτ] <;> cases o.1 d <;> simp only [cond_true, cond_false, sub_sub_cancel] <;>
        first | exact hlo | exact hhi
  filter_upwards [hev, self_mem_nhdsWithin] with s hs hne
  obtain ⟨t, ht, hts⟩ := intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
    (pc.mono fun x hx => q hx) (Ioo_subset_Icc_self hs)
  have hedge : G.edge e s = edgeKite Δ d ⟨1 / 2, η * (1 - t) / 2⟩ := by
    rw [← pg t (q ht), hts]
    cases o.1 d <;> simp [GraphData.germ]
  have hiff : (s < τ ↔ o.1 d = true) ↔ t < 1 / 2 := by
    have h1 : t < 1 / 2 ↔ ψ t < ψ (1 / 2) := (pm.lt_iff_lt (q ht) (q h12)).symm
    have hne' : s ≠ τ := hne
    rw [h1, hts]
    revert hne'
    simp only [hτ]
    cases o.1 d <;>
      simp only [cond_true, cond_false, Bool.false_eq_true, iff_true, iff_false, not_lt] <;>
      intro hne'
    · constructor
      · intro h; linarith [lt_of_le_of_ne h hne'.symm]
      · intro h; linarith
    · trivial
  have hv : η * (1 - t) / 2 ∈ Icc (0 : ℝ) (1 / 4) := by
    constructor <;> nlinarith [ht.1, ht.2, hη.1, hη.2]
  have hrh : (⟨1 / 2, η * (1 - t) / 2⟩ : ℂ) ∈ edgeRhombus := by
    constructor <;> rw [abs_of_nonneg (show (0 : ℝ) ≤ (⟨1 / 2, _⟩ : ℂ).im from hv.1)] <;>
      simp <;> linarith [hv.2]
  rw [hiff, hedge]
  rcases lt_or_ge t (1 / 2) with hlt | hge
  · exact .inl ⟨hlt, edgeKite_mem_faceDisc Δ (by linarith [hη.1]) d hrh
      (by show η / 4 < η * (1 - t) / 2; nlinarith [hη.1])⟩
  · have hne2 : t ≠ 1 / 2 := fun e2 => hne <| by
      rw [e2] at hts
      show s = τ
      rw [hτ, hts]
      cases o.1 d <;> simp
    exact .inr ⟨hge.not_gt, edgeKite_notMem_faceDisc Δ (by linarith [hη.2]) d
      hrh (show 0 < η * (1 - t) / 2 by nlinarith [hη.1, ht.2])
      (show η * (1 - t) / 2 < η / 4 by nlinarith [hη.1, hge.lt_of_ne' hne2]) _⟩

variable [Preadditive C]

/-- **The edge from a marked point enters the shrunk polygon of its face at the first corner.** -/
theorem HasLegAlong.crossesAt {G : ColouredGraph C σ U} {f : Φ} {X : C}
    (H : HasLegAlong G.toGraphData (markedArc Δ f) X η) (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) :
    CrossesAt G.toGraphData (faceDisc Δ (η / 4) f) ⟨0, (X, false)⟩ := by
  obtain ⟨p, e, -, -, -, hX, ψ, h0, hm, hc, hI, hψ⟩ := H
  have hl : (0 : ℝ) ∈ Icc 0 η := ⟨le_rfl, hη.1.le⟩
  have hmid : η / 2 ∈ Icc 0 η := ⟨by linarith [hη.1], by linarith [hη.1]⟩
  have hr : η ∈ Icc 0 η := ⟨hη.1.le, le_rfl⟩
  have h1 : ψ 0 < ψ (η / 2) := hm hl hmid (half_pos hη.1)
  have h2 : ψ (η / 2) < ψ η := hm hmid hr (half_lt_self hη.1)
  refine ⟨e, ψ (η / 2), ⟨h0 ▸ h1, h2.trans_le (hI hr).2⟩, hX, ?_, ?_⟩
  · have := faceDisc_smul_squareCentre Δ f (η / 4) 0
    rw [zero_smul, mul_zero, add_zero] at this
    rw [hψ _ hmid, this]
    congr 1
    ring
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds h1 h2), self_mem_nhdsWithin] with s hs hne
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hη.1.le hc (Ioo_subset_Icc_self hs)
  have hlt : ψ t < ψ (η / 2) ↔ t < η / 2 := hm.lt_iff_lt ht hmid
  have hne' : t ≠ η / 2 := fun h => hne (by rw [h]; rfl)
  rw [hψ t ht, hlt]
  rcases lt_or_ge t (η / 2) with h | h
  · exact .inr ⟨by simp [h], markedArc_notMem_faceDisc Δ (by linarith [hη.2]) f
      ⟨ht.1, by linarith⟩ _⟩
  · exact .inl ⟨by simp [h], markedArc_mem_faceDisc Δ (by linarith [hη.2]) f
      ⟨by linarith [h.lt_of_ne' hne'], by linarith [ht.2, hη.2]⟩⟩

theorem zero_mem_frontier : (0 : ℂ) ∈ frontier unitSquare := by
  simpa [rim, Complex.ext_iff, show (⟨0, 0⟩ : ℂ) = 0 from rfl] using
    rim_mem_frontier (t := 0) ⟨le_rfl, zero_le_one⟩

variable [T2Space S] [PivotalCategoryB C]

/-- **The value in a shrunk polygon** of a bundled graph with edges from the marked points. -/
theorem IsBundledOff.exists_faceValue {G : ColouredGraph C σ U}
    (H : IsBundledOff Δ o K G.toGraphData η A) (hη : η ∈ Ioo (0 : ℝ) (1 / 4))
    (hU : (range Δ.point)ᶜ ⊆ U) (hK : K ⊆ ⋃ f : Φ, markedArc Δ f '' Icc 0 1)
    (hleg : ∀ f : Φ, HasLegAlong G.toGraphData (markedArc Δ f) (Y f) η) (f : F) :
    ∃ c : 𝟙_ C ⟶ legsObj (faceLegs base o (η / 4) A Y f),
      HasValue G.toGraphData (faceDisc Δ (η / 4) f) unitSquare _ c := by
  have hη' : η / 4 ∈ Ioo (0 : ℝ) (1 / 4) := ⟨by linarith [hη.1], by linarith [hη.1, hη.2]⟩
  refine exists_hasValue_of_crossings G ((isEmbeddedDisc_faceDisc Δ hη' f).mono hU)
    (isRimList_faceLegs hη' f) (fun x hx => ?_) fun z hz hs => ?_
  · rcases List.mem_append.1 hx with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      rw [markEnds] at hy
      split_ifs at hy with hf
      · obtain rfl := List.mem_singleton.1 hy
        exact ⟨zero_mem_frontier, (hleg ⟨f, hf⟩).crossesAt hη⟩
      · simp at hy
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      obtain rfl : M.face d = f := (_root_.StringNet.mem_walk_base_iff M base.2 f d).1 hd
      exact ⟨rim_mem_frontier (side_range d ⟨div_nonneg (by linarith [hη'.2]) (by linarith [hη'.2]),
        (div_le_one (by linarith [hη'.2])).2 (by linarith [hη'.2])⟩), H.crossesAt hη d⟩
  · obtain ⟨d, hd, -, u, hu, hzu, hk⟩ := exists_sidePoint (Δ := Δ) hη' (f := f) hz
    rcases H.middle d (η / 4) ⟨hη'.1.le, le_rfl⟩ u hu (hk ▸ hs) with h | ⟨rfl, -⟩
    · obtain ⟨g, t, ht, e⟩ := mem_iUnion.1 (hK h)
      obtain ⟨rfl, rfl⟩ := eq_zero_of_faceDisc_eq Δ ⟨hη'.1, by linarith [hη'.2]⟩ hz ht
        (hk.trans e.symm)
      exact ⟨⟨0, (Y g, false)⟩, List.mem_append_left _ (List.mem_map.2
        ⟨_, by simp [markEnds], rfl⟩), rfl⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩), hzu.symm⟩

end BordismPresentation.StringNets
