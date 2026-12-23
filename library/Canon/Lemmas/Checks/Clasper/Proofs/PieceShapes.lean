/-
The shapes of the pieces of a graph clasper and the ends of its edges.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertThree.Pants
import Canon.Lemmas.Checks.Clasper.Decomposition
import Canon.Lemmas.Clasper.AtlasUnique.Coords
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The pieces of a graph clasper

The constituents of a clasper are annuli and discs and its edges are bands.  An edge has two ends,
arcs in which it meets the constituents: one lies in each leaf and in each disk-leaf, and three lie
in each node.

## Main results

* `Checks.ClasperSurface.exists_ends`: graph claspers have these properties.
-/

open Set Metric
open scoped Manifold

namespace Checks.ClasperSurface

open _root_.Clasper

/-- The image of a compact set under a map that is continuous and injective on it is homeomorphic
to the set. -/
theorem nonempty_homeomorph_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {S : Set X} (hS : IsCompact S) {f : X → Y} (hf : ContinuousOn f S)
    (hi : InjOn f S) : Nonempty (f '' S ≃ₜ S) := by
  have := isCompact_iff_compactSpace.1 hS
  have e := (hf.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hi)).isEmbedding.toHomeomorph
  exact ⟨(e.trans (Homeomorph.setCongr (range_domRestrict f S))).symm⟩

/-- The standard disc is a disc. -/
theorem nonempty_homeomorph_discPlane : Nonempty (discPlane ≃ₜ closedBall (0 : ℂ) 1) := by
  have h2 : (0 : ℂ) ∈ interior discPlane :=
    mem_interior.2 ⟨ball 0 2, ball_subset_closedBall.trans closedBall_two_subset_discPlane,
      isOpen_ball, mem_ball_self two_pos⟩
  obtain ⟨h, -, hc, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_discPlane ⟨0, h2⟩ isCompact_discPlane.isBounded
  rw [isCompact_discPlane.isClosed.closure_eq] at hc
  exact ⟨(h.image discPlane).trans (Homeomorph.setCongr hc)⟩

/-- The standard annulus is an annulus. -/
theorem nonempty_homeomorph_discPlane_sdiff_ball :
    Nonempty (↥(discPlane \ ball (0 : ℂ) (1 / 2)) ≃ₜ Circle × unitInterval) := by
  obtain ⟨f, hf, hi, hr⟩ := Manifold3.exists_annulus_of_convex isCompact_discPlane convex_discPlane
    (c := 0) (r := 1 / 2) (by norm_num) <| by
      exact (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 2)).trans (interior_maximal
        (ball_subset_closedBall.trans closedBall_two_subset_discPlane) isOpen_ball)
  exact ⟨((hf.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)).symm⟩

section Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- A constituent is homeomorphic to its piece of the plane. -/
theorem nonempty_homeomorph_piecePlane
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    Nonempty (↥(Sum.elim leaf (Sum.elim diskLeaf node) c : Set M) ≃ₜ piecePlane c) := by
  have hmem : ∀ z ∈ piecePlane c, ((0 : ℝ), z) ∈ stdPiece c := fun z hz =>
    (mem_stdPiece_iff c _).2 ⟨rfl, hz⟩
  have hP : Sum.elim leaf (Sum.elim diskLeaf node) c = (fun z => χ c (0, z)) '' piecePlane c := by
    rw [h.constituent_eq]
    ext y
    constructor
    · rintro ⟨⟨t, z⟩, hp, rfl⟩
      obtain ⟨rfl, hz⟩ := (mem_stdPiece_iff c _).1 hp
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, hmem z hz, rfl⟩
  rw [hP]
  refine nonempty_homeomorph_image (isCompact_piecePlane c) ?_ fun z hz w hw hzw => ?_
  · exact ((h.1 c).continuousOn.mono (stdPiece_subset_chartDomain c)).comp
      (by fun_prop) hmem
  · exact congrArg Prod.snd (h.injOn_stdPiece c (hmem z hz) (hmem w hw) hzw)

/-- An edge is a band. -/
theorem nonempty_homeomorph_edge
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (e : Fin ne) :
    Nonempty (edge e ≃ₜ unitInterval × unitInterval) := by
  obtain ⟨x, rfl⟩ : ∃ x, (ends x).1 = e := ⟨ends.symm (e, false), by simp⟩
  let f : Icc (2 : ℝ) (16 / 5) × Icc (-(21 / 10) : ℝ) (21 / 10) → M := fun t =>
    χ (endConstituent x) (slotRot (endSlot x) (0, ⟨t.1, t.2⟩))
  have hmem : ∀ t : Icc (2 : ℝ) (16 / 5) × Icc (-(21 / 10) : ℝ) (21 / 10),
      ((0 : ℝ), (⟨t.1, t.2⟩ : ℂ)) ∈ stdBand :=
    fun t => ⟨rfl, t.1.2.1, t.1.2.2, abs_le.2 t.2.2⟩
  have hf : Continuous f := by
    have hq : Continuous fun t : Icc (2 : ℝ) (16 / 5) × Icc (-(21 / 10) : ℝ) (21 / 10) =>
        slotRot (endSlot x) ((0 : ℝ), (⟨t.1, t.2⟩ : ℂ)) :=
      (contDiff_slotRot (endSlot x)).continuous.comp (continuous_const.prodMk
        (by simp only [Complex.mk_eq_add_mul_I]; fun_prop))
    exact (h.1 (endConstituent x)).continuousOn.comp_continuous hq fun t =>
      slotRot_image_stdBand_subset_chartDomain x (mem_image_of_mem _ (hmem t))
  have hi : Function.Injective f := fun s t hst => by
    have := h.band_injOn x (hmem s) (hmem t) hst
    exact Prod.ext (Subtype.ext (congrArg (fun q : ℝ × ℂ => q.2.re) this))
      (Subtype.ext (congrArg (fun q : ℝ × ℂ => q.2.im) this))
  have hr : range f = edge (ends x).1 := by
    rw [h.2.2.2.2.2.1 x]
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact mem_image_of_mem _ (mem_image_of_mem _ (hmem t))
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨⟨⟨q.2.re, hq.2.1, hq.2.2.1⟩, ⟨q.2.im, abs_le.1 hq.2.2.2⟩⟩, ?_⟩
      show χ _ (slotRot _ ((0 : ℝ), (⟨q.2.re, q.2.im⟩ : ℂ))) = _
      rw [show ((0 : ℝ), (⟨q.2.re, q.2.im⟩ : ℂ)) = q from Prod.ext hq.1.symm rfl]
  have e := (hf.isClosedEmbedding hi).isEmbedding.toHomeomorph
  exact ⟨((Homeomorph.setCongr hr.symm).trans e.symm).trans
    ((iccHomeoI _ _ (by norm_num)).prodCongr (iccHomeoI _ _ (by norm_num)))⟩

omit [T2Space M] in
/-- The edges meet a constituent in the arcs at its places. -/
theorem constituent_inter_iUnion_edge (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    Sum.elim leaf (Sum.elim diskLeaf node) c ∩ ⋃ e, edge e =
      ⋃ x, ⋃ _ : endConstituent x = c, endArc χ x := by
  have hsub : ∀ x, endArc χ x ⊆ Sum.elim leaf (Sum.elim diskLeaf node) (endConstituent x) := by
    rintro x _ ⟨q, hq, rfl⟩
    rw [h.constituent_eq]
    exact mem_image_of_mem _ (slotRot_mem_stdPiece x hq)
  ext z
  simp only [mem_inter_iff, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hz, e, he⟩
    have h1 : z ∈ edge e ∩ ⋃ c, Sum.elim leaf (Sum.elim diskLeaf node) c :=
      ⟨he, mem_iUnion.2 ⟨c, hz⟩⟩
    rw [edge_inter_iUnion h] at h1
    have key : ∀ x, z ∈ endArc χ x → ∃ x, endConstituent x = c ∧ z ∈ endArc χ x := fun x hx => by
      refine ⟨x, ?_, hx⟩
      by_contra hne
      have h2 := hsub x hx
      rw [h.constituent_eq] at h2 hz
      exact disjoint_left.1 (h.disjoint_constituent hne) h2 hz
    exact h1.elim (key _) (key _)
  · rintro ⟨x, rfl, hx⟩
    refine ⟨hsub x hx, (ends x).1, ?_⟩
    have h1 : z ∈ edge (ends x).1 ∩ ⋃ c, Sum.elim leaf (Sum.elim diskLeaf node) c := by
      rw [edge_inter_iUnion h]
      obtain hb | hb := Bool.eq_false_or_eq_true (ends x).2
      · exact Or.inr (by rwa [← hb, Prod.mk.eta, Equiv.symm_apply_apply])
      · exact Or.inl (by rwa [← hb, Prod.mk.eta, Equiv.symm_apply_apply])
    exact h1.1

end Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- **The pieces of a graph clasper and the ends of its edges.**  The leaves are annuli, the
disk-leaves and the nodes are discs, and the edges are bands.  There are disjoint arcs, one in each
leaf and in each disk-leaf and three in each node, in which these constituents meet the edges, and
each edge meets the constituents in two of them. -/
theorem exists_ends (G : GraphClasper o γ) :
    ∃ a : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 → Set M,
      (∀ x, Nonempty (a x ≃ₜ unitInterval)) ∧ (∀ x y, x ≠ y → Disjoint (a x) (a y)) ∧
      (∀ l, Nonempty (G.leaf l ≃ₜ Circle × unitInterval) ∧
        G.leaf l ∩ ⋃ e, G.edge e = a (Sum.inl l)) ∧
      (∀ d, Nonempty (G.diskLeaf d ≃ₜ closedBall (0 : ℂ) 1) ∧
        G.diskLeaf d ∩ ⋃ e, G.edge e = a (Sum.inr (Sum.inl d))) ∧
      (∀ v, Nonempty (G.node v ≃ₜ closedBall (0 : ℂ) 1) ∧
        G.node v ∩ ⋃ e, G.edge e = ⋃ k, a (Sum.inr (Sum.inr (v, k)))) ∧
      ∀ e, Nonempty (G.edge e ≃ₜ unitInterval × unitInterval) ∧
        ∃ x y, x ≠ y ∧
          G.edge e ∩ ((⋃ l, G.leaf l) ∪ (⋃ d, G.diskLeaf d) ∪ ⋃ v, G.node v) = a x ∪ a y := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  have key := constituent_inter_iUnion_edge h
  have hpl := nonempty_homeomorph_piecePlane h
  refine ⟨endArc χ, nonempty_homeomorph_endArc h, fun x y => disjoint_endArc h, fun l => ⟨?_, ?_⟩,
    fun d => ⟨?_, ?_⟩, fun v => ⟨?_, ?_⟩, fun e => ⟨nonempty_homeomorph_edge h e,
      ends.symm (e, false), ends.symm (e, true), ?_, ?_⟩⟩
  · obtain ⟨f⟩ := hpl (Sum.inl l)
    obtain ⟨g⟩ := nonempty_homeomorph_discPlane_sdiff_ball
    exact ⟨f.trans g⟩
  · refine (key (Sum.inl l)).trans ?_
    ext z
    simp [endConstituent]
  · obtain ⟨f⟩ := hpl (Sum.inr (Sum.inl d))
    obtain ⟨g⟩ := nonempty_homeomorph_discPlane
    exact ⟨f.trans g⟩
  · refine (key (Sum.inr (Sum.inl d))).trans ?_
    ext z
    simp [endConstituent]
  · obtain ⟨f⟩ := hpl (Sum.inr (Sum.inr v))
    obtain ⟨g⟩ := nonempty_homeomorph_discPlane
    exact ⟨f.trans g⟩
  · refine (key (Sum.inr (Sum.inr v))).trans ?_
    ext z
    simp [endConstituent]
  · intro hf
    simpa using ends.symm.injective hf
  · rw [← edge_inter_iUnion h]
    simp only [iUnion_sum, Sum.elim_inl, Sum.elim_inr, union_assoc]

end Checks.ClasperSurface
