/-
The push of a spine handlebody into a neighbourhood of its spine.
-/
import Canon.DGGPR.Proofs.LawsHold.SupportClosed
import Canon.DGGPR.SpineHandlebody
import Canon.Homfly.GraphBasis.Proofs.Spine.Interface
import Canon.Lemmas.FurtherTheory.HandlebodySpine.Connected
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Port.Manifold.Surface.Twists.FinitePoints
import Mathlib.Topology.UrysohnsLemma

/-!
# The push into a neighbourhood of a spine

A compact space off a closed set being a product with `[0, 1)`, a continuous map carries it into
every neighbourhood of the set and is the identity near the set.  So the spine of a connected
surface is connected.

## Main results

* `SkeinStructure.GraphBasis.exists_push_of_product`
* `SkeinStructure.GraphBasis.IsSpine.isPathConnected_compl`
* `SkeinStructure.GraphBasis.IsSpine.isPreconnected_support`
-/

open Set Function Filter Manifold Topology CategoryTheory MonoidalCategory RibbonGraphB DGGPR
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

/-- **The push.**  A compact space which off a closed set is a product with `[0, 1)` is carried
into every neighbourhood of the set by a map that is the identity near the set. -/
theorem exists_push_of_product {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] [T2Space X]
    [CompactSpace X] [T2Space B] [CompactSpace B] {G : Set X} (hG : IsClosed G) {P : Set B}
    (hP : IsClosed P) (h : {x // x ∉ G} ≃ₜ {p // p ∉ P} × Ico (0 : ℝ) 1) {U : Set X}
    (hU : IsOpen U) (hGU : G ⊆ U) :
    ∃ g : C(X, X), range g ⊆ U ∧ ∀ᶠ x in 𝓝ˢ G, g x = x := by
  classical
  have : LocallyCompactSpace {p // p ∉ P} := hP.isOpen_compl.locallyCompactSpace
  have hK : IsCompact (Subtype.val ⁻¹' Uᶜ : Set {x // x ∉ G}) :=
    IsInducing.subtypeVal.isCompact_preimage' hU.isClosed_compl.isCompact fun x hx =>
      ⟨⟨x, fun h => hx (hGU h)⟩, rfl⟩
  have hK' := hK.image h.continuous
  obtain ⟨φ, hφ1, -, hφs, hφ01⟩ := exists_continuous_one_zero_of_isCompact
    (hK'.image continuous_fst) isClosed_empty (disjoint_empty _)
  obtain ⟨a, ha0, ha1, ha⟩ : ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧
      ∀ z ∈ Subtype.val ⁻¹' Uᶜ, ((h z).2 : ℝ) ≤ a := by
    rcases (Subtype.val ⁻¹' Uᶜ : Set {x // x ∉ G}).eq_empty_or_nonempty with he | hne
    · exact ⟨0, le_rfl, one_pos, fun z hz => by simp [he] at hz⟩
    · obtain ⟨z, -, hz⟩ := hK.exists_isMaxOn hne
        (continuous_subtype_val.comp (continuous_snd.comp h.continuous)).continuousOn
      exact ⟨(h z).2, (h z).2.2.1, (h z).2.2.2, fun w hw => hz hw⟩
  let b : ℝ := (a + 1) / 2
  have hb : a < b ∧ 0 ≤ b ∧ b < 1 :=
    ⟨by simp only [b]; linarith, by positivity, by simp only [b]; linarith⟩
  let k : {p // p ∉ P} × Ico (0 : ℝ) 1 → {p // p ∉ P} × Ico (0 : ℝ) 1 := fun q =>
    (q.1, ⟨max q.2 (b * φ q.1), q.2.2.1.trans (le_max_left _ _), max_lt q.2.2.2
      ((mul_le_of_le_one_right hb.2.1 (hφ01 _).2).trans_lt hb.2.2)⟩)
  have hk : Continuous k := continuous_fst.prodMk (Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_snd).max
      ((φ.continuous.comp continuous_fst).const_mul b)) _)
  let L : Set X := (fun q => (h.symm q).1) '' (tsupport φ ×ˢ {u : Ico (0 : ℝ) 1 | (u : ℝ) ≤ b})
  have hL : IsClosed L := by
    refine ((hφs.prod ?_).image (continuous_subtype_val.comp h.symm.continuous)).isClosed
    refine IsInducing.subtypeVal.isCompact_iff.2 ?_
    rw [show Subtype.val '' {u : Ico (0 : ℝ) 1 | (u : ℝ) ≤ b} = Icc 0 b from Subset.antisymm
      (image_subset_iff.2 fun u hu => ⟨u.2.1, hu⟩)
      fun t ht => ⟨⟨t, ht.1, ht.2.trans_lt hb.2.2⟩, ht.2, rfl⟩]
    exact isCompact_Icc
  let g : X → X := fun x => if hx : x ∈ G then x else (h.symm (k (h ⟨x, hx⟩))).1
  have hid : EqOn g id Lᶜ := by
    intro x hx
    by_cases hxG : x ∈ G
    · simp [g, hxG]
    have hkq : k (h ⟨x, hxG⟩) = h ⟨x, hxG⟩ := by
      refine Prod.ext rfl (Subtype.ext (max_eq_left ?_))
      by_contra hlt
      rw [not_le] at hlt
      refine hx ⟨h ⟨x, hxG⟩, ⟨subset_tsupport φ fun h0 => ?_,
        hlt.le.trans (mul_le_of_le_one_right hb.2.1 (hφ01 _).2)⟩, by simp⟩
      rw [h0, mul_zero] at hlt
      exact hlt.not_ge (h ⟨x, hxG⟩).2.2.1
    simp [g, hxG, hkq]
  have hGL : G ⊆ Lᶜ := fun x hx ⟨q, _, (e : (h.symm q).1 = x)⟩ => (h.symm q).2 (e ▸ hx)
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ G
    · exact continuousAt_id.congr (mem_of_superset (hL.isOpen_compl.mem_nhds (hGL hx))
        fun y hy => (hid hy).symm)
    · refine ContinuousOn.continuousAt (s := Gᶜ) ?_ (hG.isOpen_compl.mem_nhds hx)
      refine continuousOn_iff_continuous_domRestrict.2 ?_
      rw [show Set.domRestrict Gᶜ g = fun y : ↥Gᶜ => (h.symm (k (h ⟨y.1, y.2⟩))).1 from
        funext fun y => dif_neg y.2]
      exact continuous_subtype_val.comp (h.symm.continuous.comp (hk.comp
        (h.continuous.comp (continuous_subtype_val.subtype_mk _))))
  refine ⟨⟨g, hg⟩, range_subset_iff.2 fun x => ?_,
    mem_of_superset (hL.isOpen_compl.mem_nhdsSet.2 hGL) hid⟩
  by_cases hx : x ∈ G
  · exact hGU (by simp [g, hx])
  by_contra hgx
  set z := h.symm (k (h ⟨x, hx⟩)) with hz
  have hzK : z.1 ∈ Uᶜ := by simpa [g, hx] using hgx
  have h1 : φ (h z).1 = 1 := hφ1 ⟨h z, ⟨z, hzK, rfl⟩, rfl⟩
  have h2 := ha z hzK
  rw [hz, h.apply_symm_apply] at h1 h2
  have h3 : b * φ (h ⟨x, hx⟩).1 ≤ ((k (h ⟨x, hx⟩)).2 : ℝ) := le_max_right _ _
  rw [show φ (h ⟨x, hx⟩).1 = 1 from h1, mul_one] at h3
  linarith [hb.1]

/-- Every point of a manifold lies in an open copy of the model space. -/
private theorem exists_modelSpace_copy {E M : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] (p : M) :
    ∃ c : E → M, Continuous c ∧ Function.Injective c ∧ IsOpen (Set.range c) ∧
      ∃ y, c y = p := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (chartAt E p).open_target (chartAt E p p)
    (mem_chart_target E p)
  obtain ⟨u, hus, hut⟩ : ∃ u : OpenPartialHomeomorph E E, u.source = Set.univ ∧
      u.target = Metric.ball (chartAt E p p) r :=
    ⟨OpenPartialHomeomorph.univBall (chartAt E p p) r,
      OpenPartialHomeomorph.univBall_source _ _, OpenPartialHomeomorph.univBall_target _ hr⟩
  have hux : ∀ x, x ∈ u.source := fun x => by rw [hus]; exact Set.mem_univ x
  have hm : chartAt E p p ∈ u.target := by rw [hut]; exact Metric.mem_ball_self hr
  obtain ⟨g, hg, hgp⟩ : ∃ g : OpenPartialHomeomorph E M, (∀ x, x ∈ g.source) ∧
      ∃ y, g y = p := by
    refine ⟨u.trans (chartAt E p).symm, fun x => ?_, u.symm (chartAt E p p), ?_⟩
    · have hxt : u x ∈ (chartAt E p).target :=
        hball (by rw [← hut]; exact u.map_source (hux x))
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hux x, hxt⟩
    · show (chartAt E p).symm (u (u.symm (chartAt E p p))) = p
      rw [u.right_inv hm, (chartAt E p).left_inv (mem_chart_source E p)]
  refine ⟨g, continuous_iff_continuousAt.2 fun x => g.continuousAt (hg x),
    fun x y h => g.injOn (hg x) (hg y) h, ?_, hgp⟩
  have hrange : Set.range g = g.target := by
    rw [← g.image_source_eq_target, Set.eq_univ_of_forall hg, Set.image_univ]
  rw [hrange]
  exact g.open_target

/-- Finitely many points do not separate a connected manifold of dimension at least two. -/
private theorem isPreconnected_compl_of_finite {E M : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [ConnectedSpace M]
    (hE : 1 < Module.rank ℝ E) {S : Set M} (hS : S.Finite) : IsPreconnected Sᶜ := by
  have : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).1 (zero_lt_one.trans hE)
  intro u v hu hv hcov ⟨a, haS, hau⟩ ⟨b, hbS, hbv⟩
  by_contra hne
  have hopen : ∀ w : Set M, IsOpen {p : M | ∃ N, IsOpen N ∧ p ∈ N ∧ Sᶜ ∩ N ⊆ w} := fun w =>
    isOpen_iff_forall_mem_open.2 fun p ⟨N, hN, hp, hsub⟩ =>
      ⟨N, fun q hq => ⟨N, hN, hq, hsub⟩, hN, hp⟩
  have hAB : ∀ p : M, (∃ N, IsOpen N ∧ p ∈ N ∧ Sᶜ ∩ N ⊆ u) ∨
      ∃ N, IsOpen N ∧ p ∈ N ∧ Sᶜ ∩ N ⊆ v := by
    intro p
    obtain ⟨c, hc, hinj, ho, hp⟩ := exists_modelSpace_copy (E := E) p
    have hpre : IsPreconnected (c '' (c ⁻¹' S)ᶜ) :=
      ((hS.preimage hinj.injOn).countable.isConnected_compl_of_one_lt_rank
        hE).isPreconnected.image c hc.continuousOn
    have heq : c '' (c ⁻¹' S)ᶜ = Sᶜ ∩ Set.range c := by
      rw [← Set.preimage_compl, Set.image_preimage_eq_inter_range]
    rw [heq] at hpre
    have hdis : Sᶜ ∩ Set.range c ∩ (u ∩ v) = ∅ :=
      Set.not_nonempty_iff_eq_empty.1 fun ⟨x, hx⟩ => hne ⟨x, hx.1.1, hx.2⟩
    rcases isPreconnected_iff_subset_of_disjoint.1 hpre u v hu hv
      (fun x hx => hcov hx.1) hdis with h | h
    · exact Or.inl ⟨Set.range c, ho, hp, h⟩
    · exact Or.inr ⟨Set.range c, ho, hp, h⟩
  obtain ⟨q, -, ⟨N, hN, hqN, hNu⟩, ⟨N', hN', hqN', hNv⟩⟩ :=
    (isPreconnected_univ (α := M)) _ _ (hopen u) (hopen v) (fun p _ => hAB p)
      ⟨a, Set.mem_univ _, u, hu, hau, fun _ hx => hx.2⟩
      ⟨b, Set.mem_univ _, v, hv, hbv, fun _ hx => hx.2⟩
  obtain ⟨c, hc, hinj, -, y, hy⟩ := exists_modelSpace_copy (E := E) q
  have hyN : y ∈ c ⁻¹' (N ∩ N') := by
    show c y ∈ N ∩ N'
    rw [hy]
    exact ⟨hqN, hqN'⟩
  obtain ⟨x, hxN, hxS⟩ := ((hS.preimage hinj.injOn).countable.dense_compl ℝ).inter_open_nonempty
    (c ⁻¹' (N ∩ N')) ((hN.inter hN').preimage hc) ⟨y, hyN⟩
  exact hne ⟨c x, hxS, hNu ⟨hxS, hxN.1⟩, hNv ⟨hxS, hxN.2⟩⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C} [ConnectedSpace S.surface.carrier]
  {M : DecoratedCobordism DecoratedSurface.empty S}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A connected surface without its marked points is path connected. -/
theorem isPathConnected_compl_marks (S : DecoratedSurface C) [ConnectedSpace S.surface.carrier] :
    IsPathConnected (MarkedPoint.pt '' S.marks : Set S.surface.carrier)ᶜ := by
  have : LocallyPathConnectedSpace S.surface.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have hfin := S.finite_marks.image MarkedPoint.pt
  refine hfin.isClosed.isOpen_compl.isConnected_iff_isPathConnected.1 ⟨?_,
    isPreconnected_compl_of_finite (E := EuclideanSpace ℝ (Fin 2))
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) hfin⟩
  obtain ⟨p⟩ := (inferInstance : ConnectedSpace S.surface.carrier).toNonempty
  obtain ⟨d, -, hinj, -, -⟩ := exists_modelSpace_copy (E := EuclideanSpace ℝ (Fin 2)) p
  obtain ⟨q, -, hq⟩ := ((infinite_range_of_injective hinj).sdiff hfin).nonempty
  exact ⟨q, hq⟩

/-- The complement of a spine is path connected. -/
theorem IsSpine.isPathConnected_compl (hM : M.graph.IsSpine) :
    IsPathConnected M.graph.supportᶜ := by
  obtain ⟨h, -⟩ := IsSpine.exists_homeomorph hM
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_marks S)
  have : PathConnectedSpace {p : S.surface.carrier // p ∉ MarkedPoint.pt '' S.marks} := this
  have : PathConnectedSpace (Ico (0 : ℝ) 1) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Ico 0 1).isPathConnected ⟨0, le_rfl, one_pos⟩)
  have : PathConnectedSpace {x : M.toBordismB.carrier // x ∉ M.graph.support} :=
    h.symm.surjective.pathConnectedSpace h.symm.continuous
  exact isPathConnected_iff_pathConnectedSpace.2 this

/-- **The spine is connected.** -/
theorem IsSpine.isPreconnected_support (hM : M.graph.IsSpine) :
    IsPreconnected M.graph.support := by
  obtain ⟨h, -⟩ := IsSpine.exists_homeomorph hM
  have hc := (IsSpine.connectedSpace hM).isPreconnected_univ
  rw [isPreconnected_closed_iff]
  intro A B hA hB hcov hGA hGB
  by_contra hne
  obtain ⟨U, U', hU, hU', hAU, hBU, hd⟩ := SeparatedNhds.of_isCompact_isCompact
    (M.graph.isClosed_support.inter hA).isCompact (M.graph.isClosed_support.inter hB).isCompact
    (Set.disjoint_left.2 fun x hxA hxB => hne ⟨x, hxA.1, hxA.2, hxB.2⟩)
  obtain ⟨g, hg, hgid⟩ := exists_push_of_product M.graph.isClosed_support
    (S.finite_marks.image MarkedPoint.pt).isClosed h (hU.union hU') fun x hx =>
      (hcov hx).imp (fun hxA => hAU ⟨hx, hxA⟩) fun hxB => hBU ⟨hx, hxB⟩
  have hgG : ∀ x ∈ M.graph.support, g x = x := fun x hx =>
    hgid.self_of_nhdsSet x hx
  obtain ⟨a, ha⟩ := hGA
  obtain ⟨b, hb⟩ := hGB
  obtain ⟨y, -, hyU, hyU'⟩ := (hc.image g g.continuous.continuousOn) U U' hU hU'
    (by rw [image_univ]; exact hg) ⟨a, ⟨a, mem_univ _, hgG a ha.1⟩, hAU ha⟩
    ⟨b, ⟨b, mem_univ _, hgG b hb.1⟩, hBU hb⟩
  exact Set.disjoint_left.1 hd hyU hyU'

end SkeinStructure.GraphBasis

end
