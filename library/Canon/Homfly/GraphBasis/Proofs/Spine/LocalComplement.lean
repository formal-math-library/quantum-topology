/-
A graph in a filling separates nowhere locally.
-/
import Canon.DGGPR.Proofs.LawsHold.GraphCollar
import Canon.DGGPR.Proofs.LawsHold.Support
import Canon.DGGPR.Proofs.Local.ChartDiffeo
import Canon.Lemmas.RibbonGraph.Surface.SquareTube
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.FinitePoints
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# A graph in a filling separates nowhere locally

A coupon has a neighbourhood which the drawing does not separate, as small as one likes about
the whole coupon, and every other point of the graph has such neighbourhoods as small as one
likes.

## Main results

* `SkeinStructure.GraphBasis.exists_isPreconnected_diff_graph`
-/

open Set Function Filter Manifold Topology CategoryTheory MonoidalCategory RibbonGraphB DGGPR
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

/-- Countably many smooth images of the plane fill no open set of space. -/
private theorem dense_compl_iUnion_range {ι : Type*} [Countable ι]
    {f : ι → ℝ × ℝ → ℝ × ℝ × ℝ} (hf : ∀ i, ContDiff ℝ 1 (f i)) :
    Dense (⋃ i, range (f i))ᶜ := by
  have h : dimH (⋃ i, range (f i)) < Module.finrank ℝ (ℝ × ℝ × ℝ) := by
    rw [dimH_iUnion]
    refine (iSup_le fun i => (hf i).dimH_range_le).trans_lt (Nat.cast_lt.2 ?_)
    norm_num [Module.finrank_prod]
  exact dense_compl_of_dimH_lt_finrank h

/-- Smooth curves do not separate a convex open set of space. -/
private theorem isPreconnected_convex_diff {ι : Type*} [Countable ι] {γ : ι → ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ i, ContDiff ℝ 1 (γ i)) {V : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V) (hVc : Convex ℝ V) :
    IsPreconnected (V \ ⋃ i, γ i '' Icc 0 1) := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  have hd : Dense (⋃ i : Bool × ι, range fun q : ℝ × ℝ =>
      cond i.1 a b + q.1 • (γ i.2 q.2 - cond i.1 a b))ᶜ :=
    dense_compl_iUnion_range fun i => contDiff_const.add
      (contDiff_fst.smul (((hγ i.2).comp contDiff_snd).sub contDiff_const))
  obtain ⟨c, hc, hcV⟩ := hd.exists_mem_open hV ⟨a, ha.1⟩
  have key : ∀ p ∈ V \ ⋃ i, γ i '' Icc 0 1,
      (∀ i (q : ℝ × ℝ), p + q.1 • (γ i q.2 - p) ≠ c) →
      segment ℝ p c ⊆ V \ ⋃ i, γ i '' Icc 0 1 := by
    intro p hp hpc y hy
    refine ⟨hVc.segment_subset hp.1 hcV hy, fun h => ?_⟩
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 h
    rw [segment_eq_image'] at hy
    obtain ⟨θ, -, hθ'⟩ := hy
    have hθ : p + θ • (c - p) = γ i t := hθ'
    have h0 : θ ≠ 0 := by
      intro h0
      rw [h0, zero_smul, add_zero] at hθ
      exact hp.2 (by rw [hθ]; exact h)
    refine hpc i (θ⁻¹, t) ?_
    show p + θ⁻¹ • (γ i t - p) = c
    rw [← hθ, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ h0, one_smul, add_sub_cancel]
  have hs : ∀ p, _root_.IsPreconnected (segment ℝ p c) := fun p =>
    Convex.isPreconnected (convex_segment p c)
  exact ⟨segment ℝ a c ∪ segment ℝ b c,
    union_subset (key a ha fun i q e => hc (mem_iUnion.2 ⟨(true, i), q, e⟩))
      (key b hb fun i q e => hc (mem_iUnion.2 ⟨(false, i), q, e⟩)),
    Or.inl (left_mem_segment ℝ a c), Or.inr (left_mem_segment ℝ b c),
    IsPreconnected.union c (right_mem_segment ℝ a c) (right_mem_segment ℝ b c) (hs a) (hs b)⟩

/-- A set with dense complement which separates nowhere locally does not separate. -/
private theorem isPreconnected_diff_of_locally {X : Type*} [TopologicalSpace X] {U F : Set X}
    (hU : IsPreconnected U) (hF : Dense Fᶜ)
    (h : ∀ y ∈ U, ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧ IsPreconnected (V \ F)) :
    IsPreconnected (U \ F) := by
  intro A B hA hB hAB ha' hb'
  obtain ⟨a, ha, haA⟩ := ha'
  obtain ⟨b, hb, hbB⟩ := hb'
  by_contra hne
  have hno : ∀ w ∈ U \ F, w ∈ A → w ∈ B → False := fun w hw h1 h2 => hne ⟨w, hw, h1, h2⟩
  obtain ⟨N, hN⟩ : ∃ N : Set X → Set X, ∀ P y, y ∈ N P ↔
      ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧ V \ F ⊆ P :=
    ⟨fun P => {y | ∃ V, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧ V \ F ⊆ P}, fun _ _ => Iff.rfl⟩
  have hNo : ∀ P, IsOpen (N P) := fun P => isOpen_iff_forall_mem_open.2 fun y hy => by
    obtain ⟨V, hV, hyV, hVU, hVP⟩ := (hN P y).1 hy
    exact ⟨V, fun z hz => (hN P z).2 ⟨V, hV, hz, hVU, hVP⟩, hV, hyV⟩
  have hcov : U ⊆ N A ∪ N B := by
    intro y hy
    obtain ⟨V, hV, hyV, hVU, hVc⟩ := h y hy
    have hdis : (V \ F) ∩ (A ∩ B) = ∅ := Set.subset_empty_iff.1 fun w hw =>
      (hno w ⟨hVU hw.1.1, hw.1.2⟩ hw.2.1 hw.2.2).elim
    rcases isPreconnected_iff_subset_of_disjoint.1 hVc A B hA hB
      (fun w hw => hAB ⟨hVU hw.1, hw.2⟩) hdis with h1 | h1
    · exact Or.inl ((hN A y).2 ⟨V, hV, hyV, hVU, h1⟩)
    · exact Or.inr ((hN B y).2 ⟨V, hV, hyV, hVU, h1⟩)
  have haN : a ∈ N A := (hcov ha.1).resolve_right fun hm => by
    obtain ⟨V, -, haV, -, hVB⟩ := (hN B a).1 hm
    exact hno a ha haA (hVB ⟨haV, ha.2⟩)
  have hbN : b ∈ N B := (hcov hb.1).resolve_left fun hm => by
    obtain ⟨V, -, hbV, -, hVA⟩ := (hN A b).1 hm
    exact hno b hb (hVA ⟨hbV, hb.2⟩) hbB
  obtain ⟨z, -, hzA, hzB⟩ := hU (N A) (N B) (hNo A) (hNo B) hcov ⟨a, ha.1, haN⟩ ⟨b, hb.1, hbN⟩
  obtain ⟨V, hV, hzV, hVU, hVA⟩ := (hN A z).1 hzA
  obtain ⟨W, hW, hzW, -, hWB⟩ := (hN B z).1 hzB
  obtain ⟨w, hwF, hwV, hwW⟩ := hF.exists_mem_open (hV.inter hW) ⟨z, hzV, hzW⟩
  exact hno w ⟨hVU hwV, hwF⟩ (hVA ⟨hwV, hwF⟩) (hWB ⟨hwW, hwF⟩)

/-- The flat square does not separate a box about it. -/
private theorem isPreconnected_box_diff {δ : ℝ} (hδ : 0 < δ) :
    IsPreconnected ((Ioo (-δ) (1 + δ) ×ˢ (Ioo (-δ) (1 + δ) ×ˢ Ioo (-δ) δ) : Set (ℝ × ℝ × ℝ)) \
      flatSquare '' unitSquare) := by
  have hoff : ∀ y : ℝ × ℝ × ℝ, y.2.2 ≠ 0 → y ∉ flatSquare '' unitSquare := by
    rintro y hy ⟨q, -, rfl⟩
    exact hy rfl
  have hoff' : ∀ y : ℝ × ℝ × ℝ, y.1 < 0 → y ∉ flatSquare '' unitSquare := by
    rintro y hy ⟨q, ⟨⟨a, a'⟩, b, b'⟩, rfl⟩
    exact absurd a (not_le.2 hy)
  set K : Set (ℝ × ℝ × ℝ) := Ioo (-δ) (1 + δ) ×ˢ (Ioo (-δ) (1 + δ) ×ˢ Ioo (-δ) δ)
  have hKc : Convex ℝ K := (convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _))
  have hmem : ∀ a b t : ℝ, a ∈ Ioo (-δ) (1 + δ) → b ∈ Ioo (-δ) (1 + δ) → t ∈ Ioo (-δ) δ →
      (a, b, t) ∈ K := fun _ _ _ ha hb ht => ⟨ha, hb, ht⟩
  have key : ∀ x ∈ K \ flatSquare '' unitSquare, x.2.2 = 0 → ∀ y ∈ K, y.2.2 ≠ 0 →
      segment ℝ x y ⊆ K \ flatSquare '' unitSquare := by
    intro x hx hx0 y hy hy0 w hw
    refine ⟨hKc.segment_subset hx.1 hy hw, ?_⟩
    rw [segment_eq_image'] at hw
    obtain ⟨θ, -, rfl⟩ := hw
    rcases eq_or_ne θ 0 with rfl | hθ
    · show x + (0 : ℝ) • (y - x) ∉ flatSquare '' unitSquare
      rw [zero_smul, add_zero]
      exact hx.2
    · refine hoff _ ?_
      show x.2.2 + θ * (y.2.2 - x.2.2) ≠ 0
      rw [hx0, zero_add, sub_zero]
      exact mul_ne_zero hθ hy0
  have hs : ∀ x y : ℝ × ℝ × ℝ, _root_.IsPreconnected (segment ℝ x y) := fun x y =>
    Convex.isPreconnected (convex_segment x y)
  have hneg : -(δ / 2) < 0 := by linarith
  obtain ⟨p, hp, hp0⟩ : ∃ p ∈ K \ flatSquare '' unitSquare, p.2.2 = 0 :=
    ⟨(-(δ / 2), 0, 0), ⟨hmem _ _ _ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩, hoff' _ hneg⟩, rfl⟩
  refine isPreconnected_of_forall p fun y hy => ?_
  by_cases hy0 : y.2.2 = 0
  · have hyK := hy.1
    obtain ⟨h1, h2, -⟩ := hyK
    have hy' := hmem y.1 y.2.1 (δ / 2) h1 h2 ⟨by linarith, by linarith⟩
    have h0 : δ / 2 ≠ 0 := by positivity
    exact ⟨segment ℝ p (y.1, y.2.1, δ / 2) ∪ segment ℝ y (y.1, y.2.1, δ / 2),
      union_subset (key p hp hp0 _ hy' h0) (key y hy hy0 _ hy' h0),
      Or.inl (left_mem_segment ℝ _ _), Or.inr (left_mem_segment ℝ _ _),
      IsPreconnected.union (y.1, y.2.1, δ / 2) (right_mem_segment ℝ _ _)
        (right_mem_segment ℝ _ _) (hs _ _) (hs _ _)⟩
  · exact ⟨segment ℝ p y, key p hp hp0 y hy.1 hy0, left_mem_segment ℝ _ _,
      right_mem_segment ℝ _ _, hs _ _⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A point of a diagram has a neighbourhood in an open set which the diagram does not separate,
when the open set contains every coupon through the point. -/
theorem exists_isPreconnected_diff_diagram {A B : Boundary C} (D : Diagram A B)
    {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) {x : ℝ × ℝ × ℝ} (hx : x ∈ O)
    (hc : ∀ c, x ∈ D.plaque c '' unitSquare → D.plaque c '' unitSquare ⊆ O) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ IsPreconnected (V \ D.support) := by
  have hγ : ∀ ρ, ContDiff ℝ 1 (D.strand ρ) := fun ρ => (D.strand_contDiff ρ).of_le (by
    exact mod_cast le_top)
  have hdense : Dense (⋃ ρ, D.strand ρ '' Icc 0 1)ᶜ := by
    refine (dense_compl_iUnion_range (f := fun ρ q => D.strand ρ q.1) fun ρ =>
      (hγ ρ).comp contDiff_fst).mono (compl_subset_compl.2 (iUnion_mono fun ρ => ?_))
    rintro _ ⟨t, -, rfl⟩
    exact ⟨(t, 0), rfl⟩
  have hclamp : ∀ t : ℝ, max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hsub_clamp : ∀ {δ t : ℝ}, 0 ≤ δ → -δ ≤ t → t ≤ 1 + δ → |t - max 0 (min 1 t)| ≤ δ := by
    intro δ t h0 h1 h2
    have h3 : max 0 (min 1 t) ≤ t + δ :=
      max_le (by linarith) ((min_le_right _ _).trans (by linarith))
    have h4 : t - δ ≤ max 0 (min 1 t) :=
      (le_min (by linarith) (by linarith)).trans (le_max_right _ _)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hQ : ∀ c, IsClosed (D.plaque c '' unitSquare) := fun c =>
    ((isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c).continuous).isClosed
  by_cases hex : ∃ c, x ∈ D.plaque c '' unitSquare
  swap
  · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1
      (hO.sdiff (isClosed_iUnion_of_finite hQ)) x ⟨hx, fun h => hex (mem_iUnion.1 h)⟩
    refine ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr,
      hsub.trans sdiff_subset, ?_⟩
    have e : Metric.ball x r \ D.support = Metric.ball x r \ ⋃ ρ, D.strand ρ '' Icc 0 1 :=
      Subset.antisymm (sdiff_subset_sdiff_right subset_union_left) fun y hy =>
        ⟨hy.1, fun h => h.elim hy.2 (hsub hy.1).2⟩
    rw [e]
    exact isPreconnected_convex_diff hγ Metric.isOpen_ball (convex_ball x r)
  obtain ⟨c, hxc⟩ := hex
  have hrest : IsClosed (⋃ d : {d // d ≠ c}, D.plaque d.1 '' unitSquare) :=
    isClosed_iUnion_of_finite fun d => hQ d.1
  have hsub : D.plaque c '' unitSquare ⊆ O \ ⋃ d : {d // d ≠ c}, D.plaque d.1 '' unitSquare := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨hc c hxc ⟨q, hq, rfl⟩, fun h => ?_⟩
    obtain ⟨⟨d, hd⟩, q', hq', e⟩ := mem_iUnion.1 h
    exact hd (D.plaque_injective d c q' q hq' hq e).1
  obtain ⟨T, U, hT, hU, hflatU, hTi, hTO, hTd, hflat⟩ := exists_squareTube (D.plaque_contDiff c)
    (D.plaque_immersion c) (fun q hq q' hq' e => (D.plaque_injective c c q q' hq hq' e).2)
    (hO.sdiff hrest) hsub
  obtain ⟨δ, hδ, hδU⟩ := ((isCompact_Icc.prod isCompact_Icc).image
    (f := flatSquare) (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    ).exists_cthickening_subset_open hU (by rintro _ ⟨q, hq, rfl⟩; exact hflatU q hq)
  set K : Set (ℝ × ℝ × ℝ) := Ioo (-δ) (1 + δ) ×ˢ (Ioo (-δ) (1 + δ) ×ˢ Ioo (-δ) δ) with hK
  have hKU : K ⊆ U := fun p ⟨⟨a, a'⟩, ⟨b, b'⟩, t, t'⟩ => by
    refine hδU (Metric.mem_cthickening_of_dist_le _ (flatSquare (max 0 (min 1 p.1),
      max 0 (min 1 p.2.1))) δ _ ⟨_, ⟨hclamp p.1, hclamp p.2.1⟩, rfl⟩ ?_)
    simp only [flatSquare, Prod.dist_eq, Real.dist_eq, sub_zero, max_le_iff]
    exact ⟨hsub_clamp hδ.le a.le a'.le, hsub_clamp hδ.le b.le b'.le,
      abs_le.2 ⟨t.le, t'.le⟩⟩
  have hKo : IsOpen K := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hV : IsOpen (T '' K) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨e, hpe, hee, -⟩ := exists_localInverse_space hT (hTd p (hKU hp))
    rw [← hee p hpe, ← e.map_nhds_eq hpe]
    refine mem_map.2 (mem_of_superset ((hKo.inter e.open_source).mem_nhds ⟨hp, hpe⟩) ?_)
    exact fun z hz => ⟨z, hz.1, (hee z hz.2).symm⟩
  have hsq : flatSquare '' unitSquare ⊆ K := by
    rintro _ ⟨q, ⟨⟨a, a'⟩, b, b'⟩, rfl⟩
    simp only [hK, flatSquare, mem_prod, mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, hδ⟩
  have hVQ : T '' K \ D.plaque c '' unitSquare = T '' (K \ flatSquare '' unitSquare) := by
    rw [(hTi.mono hKU).image_sdiff_subset hsq, image_image]
    simp only [hflat]
  have hVO : T '' K ⊆ O \ ⋃ d : {d // d ≠ c}, D.plaque d.1 '' unitSquare :=
    image_subset_iff.2 fun p hp => hTO (hKU hp)
  refine ⟨T '' K, hV, ?_, hVO.trans sdiff_subset, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := hxc
    exact ⟨flatSquare q, hsq ⟨q, hq, rfl⟩, hflat q⟩
  have e : T '' K \ D.support =
      (T '' K \ D.plaque c '' unitSquare) \ ⋃ ρ, D.strand ρ '' Icc 0 1 := by
    refine Subset.antisymm (fun y hy => ⟨⟨hy.1, fun h => hy.2 (Or.inr (mem_iUnion.2 ⟨c, h⟩))⟩,
      fun h => hy.2 (Or.inl h)⟩) fun y hy => ⟨hy.1.1, fun h => ?_⟩
    rcases h with h | h
    · exact hy.2 h
    obtain ⟨d, hd⟩ := mem_iUnion.1 h
    by_cases hdc : d = c
    · exact hy.1.2 (hdc ▸ hd)
    · exact (hVO hy.1.1).2 (mem_iUnion.2 ⟨⟨d, hdc⟩, hd⟩)
  rw [e]
  have hVp : IsPreconnected (T '' K \ D.plaque c '' unitSquare) := by
    rw [hVQ]
    exact (isPreconnected_box_diff hδ).image T hT.continuous.continuousOn
  refine isPreconnected_diff_of_locally hVp hdense ?_
  intro y hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hV.sdiff (hQ c)) y hy
  exact ⟨Metric.ball y r, Metric.isOpen_ball, Metric.mem_ball_self hr, hball,
    isPreconnected_convex_diff hγ Metric.isOpen_ball (convex_ball y r)⟩

variable {S : DecoratedSurface C}
  {W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface}

/-- The chart of a graph in a filling carries open sets to open sets. -/
theorem isOpen_chart_image (T : CobordismGraph W) (h : T.nhd.Nonempty) {V : Set (ℝ × ℝ × ℝ)}
    (hV : IsOpen V) (hVN : V ⊆ T.nhd) : IsOpen (T.chart h '' V) := isOpen_iff_mem_nhds.2 <| by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨Φ, hwΦ, hΦ⟩ := (isLocalDiffeomorphAt_chart T.isOpen_nhd (T.contMDiffOn_chart h)
    (T.preservesAt_chart h) (hVN hw)).1
  rw [hΦ hwΦ]
  show _ ∈ 𝓝 (Φ.toOpenPartialHomeomorph w)
  rw [← Φ.toOpenPartialHomeomorph.map_nhds_eq hwΦ]
  exact mem_map.2 (mem_of_superset ((hV.inter Φ.open_source).mem_nhds ⟨hw, hwΦ⟩)
    fun u hu => ⟨u, hu.1, hΦ hu.2⟩)

/-- Inside the cube only the points of the drawing go to points of a graph in a filling. -/
theorem chart_mem_support_iff (T : CobordismGraph W) (h : T.nhd.Nonempty) {w : ℝ × ℝ × ℝ}
    (hw : w ∈ T.nhd) (hwc : w ∈ openCube) :
    T.chart h w ∈ T.support ↔ w ∈ T.diagram.support := by
  refine ⟨?_, fun hD => Or.inl (Or.inl (mem_iUnion.2 ⟨h, w, ⟨hD, hwc⟩, rfl⟩))⟩
  rintro ((hm | ⟨y, -, -⟩) | ⟨y, -, he⟩)
  · obtain ⟨h', w', hw', he⟩ := mem_iUnion.1 hm
    obtain rfl := T.injOn_chart h (T.support_subset_nhd hw') hw he
    exact hw'.1
  · exact isEmptyElim y
  · exact absurd he.symm (T.chart_ne_outEnd h hw y)

/-- A point of a graph in a filling has a neighbourhood in an open set which the graph does not
separate, when the open set contains every coupon through the point. -/
theorem exists_isPreconnected_diff_graph (T : CobordismGraph W) {O : Set W.carrier}
    (hO : IsOpen O) {x : W.carrier} (hxG : x ∈ T.support) (hx : x ∈ O)
    (hc : ∀ h c, x ∈ T.chart h '' (T.diagram.plaque c '' unitSquare) →
      T.chart h '' (T.diagram.plaque c '' unitSquare) ⊆ O) :
    ∃ B, IsOpen B ∧ x ∈ B ∧ B ⊆ O ∧ IsPreconnected (B \ T.support) := by
  rcases hxG with (hx' | ⟨y, -, -⟩) | ⟨p, hp, rfl⟩
  · obtain ⟨h, z, ⟨hz, hzc⟩, rfl⟩ := mem_iUnion.1 hx'
    have hzN := T.support_subset_nhd ⟨hz, hzc⟩
    set N := (T.nhd ∩ openCube) ∩ T.chart h ⁻¹' O
    have hN : IsOpen N := ((T.contMDiffOn_chart h).continuousOn.mono
      inter_subset_left).isOpen_inter_preimage (T.isOpen_nhd.inter isOpen_openCube) hO
    obtain ⟨V, hV, hzV, hVN, hVc⟩ := exists_isPreconnected_diff_diagram T.diagram hN
      ⟨⟨hzN, hzc⟩, hx⟩ fun c hzq => fun w hw => by
        obtain ⟨q, hq, rfl⟩ := hw
        exact ⟨⟨T.support_subset_nhd ⟨Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩),
          T.diagram.plaque_mem_openCube c q hq⟩, T.diagram.plaque_mem_openCube c q hq⟩,
          hc h c ⟨_, hzq, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, rfl⟩⟩
    refine ⟨T.chart h '' V, isOpen_chart_image T h hV fun w hw => (hVN hw).1.1, ⟨z, hzV, rfl⟩,
      image_subset_iff.2 fun w hw => (hVN hw).2, ?_⟩
    have e : T.chart h '' V \ T.support = T.chart h '' (V \ T.diagram.support) := by
      refine Subset.antisymm ?_ (image_subset_iff.2 fun w hw => ⟨⟨w, hw.1, rfl⟩, fun hm =>
        hw.2 ((chart_mem_support_iff T h (hVN hw.1).1.1 (hVN hw.1).1.2).1 hm)⟩)
      rintro _ ⟨⟨w, hw, rfl⟩, hwG⟩
      exact ⟨w, ⟨hw, fun hwD =>
        hwG ((chart_mem_support_iff T h (hVN hw).1.1 (hVN hw).1.2).2 hwD)⟩, rfl⟩
    rw [e]
    exact hVc.image _ ((T.contMDiffOn_chart h).continuousOn.mono fun w hw => (hVN hw.1).1.1)
  · exact isEmptyElim y
  obtain ⟨ε, hε, hst⟩ := T.exists_isStraightBelow_outCollar
  have hc' := W.isOpenEmbedding_outCollar
  have hcoll : W.outEnd p = W.outCollar (halfLineMk 0, p) := rfl
  have hpre : W.outCollar ⁻¹' O ∈ 𝓝 (halfLineMk 0, p) :=
    hc'.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds (hcoll ▸ hx))
  obtain ⟨U, hU, E, hE, hUE⟩ := mem_nhds_prod_iff.1 hpre
  obtain ⟨η, hη, hηU⟩ : ∃ η > 0, ∀ u, halfLineCoord u < η → u ∈ U := by
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1
      (continuous_halfLineMk.continuousAt.preimage_mem_nhds (x := (0 : ℝ)) hU)
    refine ⟨η, hη, fun u hu => ?_⟩
    rw [← halfLineMk_coord u]
    exact hball (by rwa [Metric.mem_ball, Real.dist_0_eq_abs,
      abs_of_nonneg (halfLineCoord_nonneg u)])
  have hfin : IsClosed (MarkedPoint.pt '' S.marks \ {p}) :=
    ((S.finite_marks.image _).subset sdiff_subset).isClosed
  obtain ⟨d, -, hemb, hd, hd0⟩ := Canon.exists_modelSpace_embedding_subset
    (E := EuclideanSpace ℝ (Fin 2)) (U := interior E ∩ (MarkedPoint.pt '' S.marks \ {p})ᶜ)
    (isOpen_interior.inter hfin.isOpen_compl)
    (x := p) ⟨mem_interior_iff_mem_nhds.2 hE, fun h => h.2 rfl⟩
  set I : Set (EuclideanHalfSpace 1) := {u | halfLineCoord u < min η ε}
  refine ⟨W.outCollar '' (I ×ˢ range d), hc'.isOpenMap _
    ((isOpen_lt continuous_halfLineCoord continuous_const).prod hemb.isOpen_range),
    ⟨(halfLineMk 0, p), ⟨?_, ⟨0, hd0⟩⟩, hcoll.symm⟩, ?_, ?_⟩
  · show halfLineCoord (halfLineMk 0) < min η ε
    rw [halfLineCoord_mk_of_nonneg le_rfl]
    exact lt_min hη hε
  · rintro _ ⟨⟨u, q⟩, ⟨hu, hq⟩, rfl⟩
    exact hUE ⟨hηU u (hu.trans_le (min_le_left _ _)), interior_subset (hd hq).1⟩
  have e : W.outCollar '' (I ×ˢ range d) \ T.support =
      W.outCollar '' (I ×ˢ (d '' {0}ᶜ)) := by
    refine Subset.antisymm ?_ (image_subset_iff.2 fun q hq => ?_)
    · rintro _ ⟨⟨⟨u, q⟩, ⟨hu, v, rfl⟩, rfl⟩, hG⟩
      refine ⟨(u, d v), ⟨hu, v, fun hv => hG ?_, rfl⟩, rfl⟩
      exact (hst.1 (u, d v) (hu.trans_le (min_le_right _ _))).2
        (by rw [show d v = p by rw [← hd0, show v = 0 from hv]]; exact hp)
    · obtain ⟨u, q⟩ := q
      obtain ⟨hu, v, hv, rfl⟩ := hq
      refine ⟨⟨(u, d v), ⟨hu, v, rfl⟩, rfl⟩, fun hG => ?_⟩
      have h' := (hst.1 (u, d v) (hu.trans_le (min_le_right _ _))).1 hG
      exact (hd ⟨v, rfl⟩).2 ⟨h', fun h => hv (hemb.injective (h.trans hd0.symm))⟩
  rw [e]
  refine (IsPreconnected.prod ?_ ?_).image _ hc'.continuous.continuousOn
  · rw [show I = halfLineMk '' Ico 0 (min η ε) from Subset.antisymm
      (fun u hu => ⟨halfLineCoord u, ⟨halfLineCoord_nonneg u, hu⟩, halfLineMk_coord u⟩)
      (image_subset_iff.2 fun t ht => by
        show halfLineCoord (halfLineMk t) < _
        rw [halfLineCoord_mk_of_nonneg ht.1]; exact ht.2)]
    exact isPreconnected_Ico.image _ continuous_halfLineMk.continuousOn
  · refine IsPreconnected.image ?_ d hemb.continuous.continuousOn
    refine (Set.countable_singleton 0).isConnected_compl_of_one_lt_rank ?_ |>.isPreconnected
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num

end SkeinStructure.GraphBasis

end
