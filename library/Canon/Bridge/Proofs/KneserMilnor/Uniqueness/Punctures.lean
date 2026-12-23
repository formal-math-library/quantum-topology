/-
Maps into a compact space minus finitely many points, extended over the points.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.PuncturedNeighbourhood
import Canon.Lemmas.Topology.PuncturedPreconnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Perfect
import Mathlib.Topology.Separation.Regular

/-!
# Punctured three-manifolds determine the manifolds

A map that leaves every compact set of a compact Hausdorff space minus a finite set converges to
one of the missing points along a filter with preconnected basis sets.  So a manifold is
determined by the complement of finitely many of its points: two embeddings of a space with
cofinite images in compact three-manifolds differ by a homeomorphism.

* `KneserMilnor.exists_tendsto_of_eventually_notMem`
* `KneserMilnor.exists_isOpen_isPreconnected_diff_singleton`
* `KneserMilnor.isPreconnected_diff_finite`
* `KneserMilnor.exists_homeomorph_extending_punctures`
-/

open Set Metric Filter Topology TopManifold

noncomputable section

namespace KneserMilnor

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem one_lt_rank_E3 : 1 < Module.rank ℝ E3 :=
  Module.one_lt_rank_of_one_lt_finrank (by simp)

/-- Along a filter with preconnected basis sets, a continuous map that leaves every compact set
avoiding a finite set converges to a point of that set. -/
theorem exists_tendsto_of_eventually_notMem {A Y : Type*} [TopologicalSpace A]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] {Z : Set Y} (hZ : Z.Finite) {φ : A → Y}
    {l : Filter A} [l.NeBot] {S : Set A} (hS : S ∈ l) (hφ : ContinuousOn φ S)
    (hbasis : ∀ s ∈ l, ∃ W ∈ l, W ⊆ s ∧ IsPreconnected W)
    (hK : ∀ K : Set Y, IsCompact K → Disjoint K Z → ∀ᶠ a in l, φ a ∉ K) :
    ∃ q ∈ Z, Tendsto φ l (𝓝 q) := by
  have hev : ∀ O : Y → Set Y, (∀ z, z ∈ O z ∧ IsOpen (O z)) → Z.PairwiseDisjoint O →
      ∃ z ∈ Z, ∀ᶠ a in l, φ a ∈ O z := by
    intro O hO hd
    have hopen : IsOpen (⋃ z ∈ Z, O z) := isOpen_biUnion fun z _ => (hO z).2
    have h1 : ∀ᶠ a in l, φ a ∈ ⋃ z ∈ Z, O z :=
      (hK _ hopen.isClosed_compl.isCompact (disjoint_left.2 fun z hz hzZ =>
        hz (mem_biUnion hzZ (hO z).1))).mono fun a ha => not_not.1 ha
    obtain ⟨W, hW, hWs, hWc⟩ := hbasis _ (inter_mem h1 hS)
    obtain ⟨a, ha⟩ := Filter.nonempty_of_mem hW
    obtain ⟨z, hz, haz⟩ := mem_iUnion₂.1 (hWs ha).1
    refine ⟨z, hz, mem_of_superset hW ?_⟩
    have himg : IsPreconnected (φ '' W) := hWc.image φ (hφ.mono fun x hx => (hWs hx).2)
    have hcov : φ '' W ⊆ O z ∪ ⋃ z' ∈ Z \ {z}, O z' := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z', hz', hxz'⟩ := mem_iUnion₂.1 (hWs hx).1
      rcases eq_or_ne z' z with rfl | hne
      · exact .inl hxz'
      · exact .inr (mem_biUnion ⟨hz', hne⟩ hxz')
    have hsub : φ '' W ⊆ O z := himg.subset_left_of_subset_union (hO z).2
      (isOpen_biUnion fun z _ => (hO z).2)
      (disjoint_iUnion₂_right.2 fun z' hz' => hd hz hz'.1 (Ne.symm hz'.2)) hcov
      ⟨φ a, mem_image_of_mem φ ha, haz⟩
    exact fun x hx => hsub (mem_image_of_mem φ hx)
  obtain ⟨O, hO, hd⟩ := hZ.t2_separation
  obtain ⟨q, hq, hqO⟩ := hev O hO hd
  refine ⟨q, hq, fun V hV => ?_⟩
  classical
  obtain ⟨r, hr, hrO⟩ := hev (fun z => if z = q then O z ∩ interior V else O z)
    (fun z => by
      split_ifs with h
      · exact ⟨⟨(hO z).1, h ▸ mem_interior_iff_mem_nhds.2 hV⟩, (hO z).2.inter isOpen_interior⟩
      · exact hO z)
    (hd.mono fun z => by dsimp only; split_ifs <;> simp)
  rcases eq_or_ne r q with rfl | hne
  · simp only [if_true] at hrO
    exact mem_of_superset hrO fun a ha => interior_subset ha.2
  · simp only [if_neg hne] at hrO
    obtain ⟨a, h1, h2⟩ := (hrO.and hqO).exists
    exact (disjoint_left.1 (hd hr hq hne) h1 h2).elim

section Manifold

variable {X : Type*} [TopologicalSpace X]

/-- Each point of a three-manifold has small open neighbourhoods that stay preconnected when the
point is removed. -/
theorem exists_isOpen_isPreconnected_diff_singleton (hX : IsTopologicalManifold 3 X) {x : X}
    {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ W ⊆ U, IsOpen W ∧ x ∈ W ∧ IsPreconnected (W \ {x}) ∧ (W \ {x}).Nonempty := by
  have image_diff : ∀ {H : Type} [TopologicalSpace H] (Φ : OpenPartialHomeomorph X H),
      x ∈ Φ.source → ∀ B : Set H, IsOpen B → B ⊆ Φ.target ∩ Φ.symm ⁻¹' U → Φ x ∈ B →
        IsPreconnected (B \ {Φ x}) → (B \ {Φ x}).Nonempty →
        ∃ W ⊆ U, IsOpen W ∧ x ∈ W ∧ IsPreconnected (W \ {x}) ∧ (W \ {x}).Nonempty := by
    intro H _ Φ hx B hBo hB hxB hBc hBn
    have himg : Φ.symm '' B \ {x} = Φ.symm '' (B \ {Φ x}) := by
      rw [(Φ.symm.injOn.mono fun b hb => (hB hb).1).image_sdiff_subset
        (singleton_subset_iff.2 hxB), image_singleton, Φ.left_inv hx]
    refine ⟨Φ.symm '' B, image_subset_iff.2 fun b hb => (hB hb).2,
      Φ.isOpen_image_symm_of_subset_target hBo fun b hb => (hB hb).1, ⟨Φ x, hxB, Φ.left_inv hx⟩,
      himg ▸ hBc.image _ (Φ.continuousOn_symm.mono fun b hb => (hB hb.1).1),
      himg ▸ hBn.image _⟩
  have hpre : ∀ {H : Type} [TopologicalSpace H] (Φ : OpenPartialHomeomorph X H),
      x ∈ Φ.source → Φ.target ∩ Φ.symm ⁻¹' U ∈ 𝓝 (Φ x) := fun Φ hx =>
    inter_mem (Φ.open_target.mem_nhds (Φ.map_source hx))
      ((Φ.continuousAt_symm (Φ.map_source hx)).preimage_mem_nhds (by rwa [Φ.left_inv hx]))
  rcases hX.exists_chart x with ⟨Φ, hx⟩ | ⟨Φ, hx, h0⟩
  · obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (hpre Φ hx)
    refine image_diff Φ hx _ isOpen_ball hb (mem_ball_self hε)
      (Metric.isPreconnected_ball_diff_center one_lt_rank_E3 _ _) ?_
    exact Filter.nonempty_of_mem (inter_mem (nhdsWithin_le_nhds (ball_mem_nhds (Φ x) hε))
      (self_mem_nhdsWithin (a := Φ x) (s := {Φ x}ᶜ)))
  · have hN := hpre Φ hx
    rw [nhds_induced, Filter.mem_comap] at hN
    obtain ⟨t, ht, hsub⟩ := hN
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 ht
    refine image_diff Φ hx _ (isOpen_ball.preimage continuous_subtype_val)
      ((preimage_mono hb).trans hsub) (mem_ball_self hε)
      (isPreconnected_halfSpace_ball_diff_singleton (Φ x) h0 hε) ?_
    refine ⟨⟨(Φ x).1 + (ε / 2) • EuclideanSpace.single 0 (1 : ℝ), ?_⟩, ?_, fun h => ?_⟩
    · simp [h0]; positivity
    · rw [mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith
    · have := congrArg (fun v : EuclideanHalfSpace 3 => v.1 0) (mem_singleton_iff.1 h)
      simp [hε.ne'] at this

/-- A three-manifold has no isolated point. -/
theorem nhdsWithin_compl_singleton_neBot (hX : IsTopologicalManifold 3 X) (x : X) :
    (𝓝[≠] x).NeBot := by
  refine neBot_iff.2 fun h => ?_
  obtain ⟨U, hU, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (empty_mem_iff_bot.2 h)
  obtain ⟨W, hW, -, -, -, y, hy, hyx⟩ := exists_isOpen_isPreconnected_diff_singleton hX hU
  exact hUsub ⟨hW hy, hyx⟩

/-- A preconnected open set of a three-manifold stays preconnected when finitely many points
are removed. -/
theorem isPreconnected_diff_finite (hX : IsTopologicalManifold 3 X) {W : Set X} (hWo : IsOpen W)
    (hW : IsPreconnected W) {F : Set X} (hF : F.Finite) : IsPreconnected (W \ F) := by
  have := hX.t2Space
  induction F, hF using Set.Finite.induction_on with
  | empty => simpa using hW
  | @insert p F hpF hF ih =>
    rw [show W \ insert p F = (W \ F) \ {p} by ext x; simp [not_or]; tauto]
    by_cases hpW : p ∈ W
    · obtain ⟨N, hNO, hN, hpN, hN', -⟩ := exists_isOpen_isPreconnected_diff_singleton hX
        ((hWo.sdiff hF.isClosed).mem_nhds ⟨hpW, hpF⟩)
      exact ih.diff_singleton_of_isOpen hN hNO hpN hN'
    · rwa [sdiff_singleton_eq_self fun h => hpW h.1]

/-- A finite set has dense complement in a three-manifold. -/
theorem dense_compl_finite (hX : IsTopologicalManifold 3 X) {Z : Set X} (hZ : Z.Finite) :
    Dense Zᶜ := by
  have := hX.t2Space
  intro x
  rw [mem_closure_iff_nhds]
  intro U hU
  have := nhdsWithin_compl_singleton_neBot hX x
  have h : U ∩ (Z \ {x})ᶜ ∩ {x}ᶜ ∈ 𝓝[≠] x := inter_mem (nhdsWithin_le_nhds
    (inter_mem hU ((hZ.sdiff).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)))
    self_mem_nhdsWithin
  obtain ⟨y, ⟨hyU, hyZ⟩, hyx⟩ := Filter.nonempty_of_mem h
  exact ⟨y, hyU, fun hy => hyZ ⟨hy, hyx⟩⟩

variable {P X' : Type*} [TopologicalSpace P] [TopologicalSpace X'] [CompactSpace X]
  [CompactSpace X']

omit [CompactSpace X] in
private theorem exists_continuous_extend (hX : IsTopologicalManifold 3 X)
    (hX' : IsTopologicalManifold 3 X') {e : P → X} (he : IsOpenEmbedding e)
    (hfin : (range e)ᶜ.Finite) {e' : P → X'} (he' : IsOpenEmbedding e')
    (hfin' : (range e')ᶜ.Finite) : ∃ Φ : X → X', Continuous Φ ∧ ∀ z, Φ (e z) = e' z := by
  classical
  have := hX.t2Space
  have := hX'.t2Space
  rcases isEmpty_or_nonempty P with hP | hP
  · have : Finite X := finite_univ_iff.1 <| by simpa [range_eq_empty] using hfin
    have hem : IsEmpty X := ⟨fun x => by
      obtain ⟨y, hy⟩ := (dense_compl_finite hX (finite_univ (α := X))).nonempty_iff.2 ⟨x⟩
      exact hy trivial⟩
    exact ⟨fun x => hem.elim x, continuous_of_discreteTopology, fun z => hP.elim z⟩
  let φ : X → X' := fun x => e' (Function.invFun e x)
  have hφe : ∀ z, φ (e z) = e' z := fun z =>
    congrArg e' (Function.leftInverse_invFun he.injective z)
  have hφc : ∀ x ∈ range e, ContinuousAt φ x := by
    rintro _ ⟨z, rfl⟩
    rw [← he.continuousAt_iff]
    exact (he'.continuous.congr fun z => (hφe z).symm).continuousAt
  have key : ∀ p ∉ range e, ∃ q, Tendsto φ (𝓝[≠] p) (𝓝 q) := by
    intro p hp
    have := nhdsWithin_compl_singleton_neBot hX p
    have hS : range e ∈ 𝓝[≠] p := by
      have h := inter_mem (nhdsWithin_le_nhds ((hfin.sdiff (t := {p})).isClosed.isOpen_compl.mem_nhds
        fun h => h.2 rfl)) (self_mem_nhdsWithin (a := p) (s := {p}ᶜ))
      exact mem_of_superset h fun x hx => not_not.1 fun hxe => hx.1 ⟨hxe, hx.2⟩
    obtain ⟨q, -, hq⟩ := exists_tendsto_of_eventually_notMem hfin' hS
      (fun x hx => (hφc x hx).continuousWithinAt) (fun s hs => by
        obtain ⟨U, hU, hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hs
        obtain ⟨W, hW, hWo, hpW, hWc, -⟩ := exists_isOpen_isPreconnected_diff_singleton hX hU
        exact ⟨W \ {p}, inter_mem (nhdsWithin_le_nhds (hWo.mem_nhds hpW)) self_mem_nhdsWithin,
          fun x hx => hUs ⟨hW hx.1, hx.2⟩, hWc⟩)
      fun K hK hKd => by
        have hC : IsCompact (e '' (e' ⁻¹' K)) := (he'.isInducing.isCompact_preimage' hK
          fun y hy => not_not.1 fun h => disjoint_left.1 hKd hy h).image he.continuous
        filter_upwards [hS, nhdsWithin_le_nhds (hC.isClosed.isOpen_compl.mem_nhds
          fun ⟨z, _, hz⟩ => hp ⟨z, hz⟩)]
        rintro _ ⟨z, rfl⟩ hz hzK
        exact hz ⟨z, (hφe z ▸ hzK : e' z ∈ K), rfl⟩
    exact ⟨q, hq⟩
  have : Nonempty X' := ⟨e' hP.some⟩
  choose! q hq using key
  let Φ : X → X' := fun x => if x ∈ range e then φ x else q x
  refine ⟨Φ, continuous_iff_continuousAt.2 fun x => ?_, fun z => by simp [Φ, hφe]⟩
  by_cases hx : x ∈ range e
  · exact (hφc x hx).congr (eventually_of_mem (he.isOpen_range.mem_nhds hx)
      fun y hy => (if_pos hy).symm)
  · rw [continuousAt_iff_punctured_nhds, show Φ x = q x from if_neg hx]
    refine (hq x hx).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((hfin.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with y hy hy'
    exact (if_pos (not_not.1 fun hye => hy' ⟨hye, hy⟩)).symm

/-- Embeddings of one space with cofinite images in two compact three-manifolds differ by a
homeomorphism of the manifolds. -/
theorem exists_homeomorph_extending_punctures (hX : IsTopologicalManifold 3 X)
    (hX' : IsTopologicalManifold 3 X') {e : P → X} (he : IsOpenEmbedding e)
    (hfin : (range e)ᶜ.Finite) {e' : P → X'} (he' : IsOpenEmbedding e')
    (hfin' : (range e')ᶜ.Finite) : ∃ Φ : X ≃ₜ X', ∀ z, Φ (e z) = e' z := by
  have := hX.t2Space
  have := hX'.t2Space
  obtain ⟨F, hFc, hF⟩ := exists_continuous_extend hX hX' he hfin he' hfin'
  obtain ⟨G, hGc, hG⟩ := exists_continuous_extend hX' hX he' hfin' he hfin
  have hd := dense_compl_finite hX hfin
  have hd' := dense_compl_finite hX' hfin'
  rw [compl_compl] at hd hd'
  have h1 : G ∘ F = id := Continuous.ext_on hd (hGc.comp hFc) continuous_id <| by
    rintro _ ⟨z, rfl⟩
    simp [hF, hG]
  have h2 : F ∘ G = id := Continuous.ext_on hd' (hFc.comp hGc) continuous_id <| by
    rintro _ ⟨z, rfl⟩
    simp [hF, hG]
  exact ⟨⟨⟨F, G, congrFun h1, congrFun h2⟩, hFc, hGc⟩, hF⟩

end Manifold

end KneserMilnor
