import Canon.Lemmas.Clasper.BandEnd
import Canon.Lemmas.Clasper.DiskLeafRetract
import Canon.Lemmas.Clasper.EdgeIncidence
import Canon.Lemmas.Clasper.PieceComponents
import Mathlib.Topology.UnitInterval

/-!
# The surface of a graph clasper and its decomposition

A clasper is a compact surface with a decomposition into two subsurfaces `A` and `B`; its
constituents are the components of `A`, its edges those of `B`, and an edge meets `A` in two arcs.
In `Clasper.GraphClasper` the constituents and the edges are given as sets, and
`Clasper.GraphClasper.carrier` is their union.  The two descriptions agree.

## Main results

* `Checks.ClasperSurface.exists_decomposition`: the surface of a graph clasper is the union of
  compact sets `A` and `B` whose components are the constituents and the edges; each edge meets `A`
  in two disjoint arcs.
-/

open Set
open scoped Manifold ContDiff

namespace Checks.ClasperSurface

open _root_.Clasper

/-- In a union of finitely many disjoint closed connected sets these are the components. -/
theorem connectedComponentIn_iUnion_eq {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {S : ι → Set X} (hc : ∀ i, IsClosed (S i)) (hp : ∀ i, IsPreconnected (S i))
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) {i : ι} {x : X} (hx : x ∈ S i) :
    connectedComponentIn (⋃ j, S j) x = S i := by
  have hxU : x ∈ ⋃ j, S j := mem_iUnion.2 ⟨i, hx⟩
  refine Subset.antisymm ?_ ((hp i).subset_connectedComponentIn hx (subset_iUnion S i))
  have hrest : IsClosed (⋃ j ∈ {j | j ≠ i}, S j) :=
    (toFinite {j | j ≠ i}).isClosed_biUnion fun j _ => hc j
  have hcover : connectedComponentIn (⋃ j, S j) x ⊆ S i ∪ ⋃ j ∈ {j | j ≠ i}, S j := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hy)
    by_cases h : j = i
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (mem_iUnion₂.2 ⟨j, h, hj⟩)
  have hdisj : S i ∩ (⋃ j ∈ {j | j ≠ i}, S j) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro y ⟨hy, hy'⟩
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy'
    exact disjoint_left.1 (hd i j (Ne.symm hj)) hy hyj
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    (hc i) hrest hcover (by rw [hdisj, inter_empty]) with h | h
  · exact h
  · exact absurd (show x ∈ S i ∩ _ from ⟨hx, h (mem_connectedComponentIn hxU)⟩)
      (by rw [hdisj]; exact notMem_empty x)

/-- The components of a union of finitely many non-empty disjoint closed connected sets are these
sets. -/
theorem exists_connectedComponentIn_eq_iff {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {S : ι → Set X} (hc : ∀ i, IsClosed (S i)) (hp : ∀ i, IsConnected (S i))
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (T : Set X) :
    (∃ x ∈ ⋃ j, S j, connectedComponentIn (⋃ j, S j) x = T) ↔ ∃ i, S i = T := by
  have key := fun i x (hx : x ∈ S i) =>
    connectedComponentIn_iUnion_eq hc (fun i => (hp i).isPreconnected) hd hx
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨i, (key i x hi).symm⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨x, hx⟩ := (hp i).nonempty
    exact ⟨x, mem_iUnion.2 ⟨i, hx⟩, key i x hx⟩

section Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The chord at a place lies in the standard piece of the constituent at that place. -/
theorem slotRot_mem_stdPiece (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {q : ℝ × ℂ}
    (hq : q ∈ stdChord) : slotRot (endSlot x) q ∈ stdPiece (endConstituent x) := by
  rcases x with l | d | ⟨v, k⟩
  · refine ⟨slotRot_mem_stdDisc_of_mem_stdChord 0 hq, ?_⟩
    show 1 / 2 ≤ ‖slotDir 0 * q.2‖
    rw [norm_mul, norm_slotDir, one_mul]
    have h1 := Complex.re_le_norm q.2
    rw [hq.2.1] at h1
    linarith
  · exact slotRot_mem_stdDisc_of_mem_stdChord 0 hq
  · exact slotRot_mem_stdDisc_of_mem_stdChord k hq

/-- The end of an edge at a place: the image of the chord along which the band is attached. -/
def endArc (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    Set M :=
  (fun q => χ (endConstituent x) (slotRot (endSlot x) q)) '' stdChord

/-- The ends of an edge are arcs. -/
theorem nonempty_homeomorph_endArc [T2Space M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) : Nonempty (endArc χ x ≃ₜ unitInterval) := by
  let f : Icc (-(21 / 10) : ℝ) (21 / 10) → M := fun t =>
    χ (endConstituent x) (slotRot (endSlot x) (0, ⟨2, t⟩))
  have hmem : ∀ t : Icc (-(21 / 10) : ℝ) (21 / 10), ((0 : ℝ), (⟨2, t⟩ : ℂ)) ∈ stdChord :=
    fun t => ⟨rfl, rfl, abs_le.2 t.2⟩
  have hf : Continuous f := by
    have hq : Continuous fun t : Icc (-(21 / 10) : ℝ) (21 / 10) =>
        slotRot (endSlot x) ((0 : ℝ), (⟨2, t⟩ : ℂ)) :=
      (contDiff_slotRot (endSlot x)).continuous.comp (continuous_const.prodMk
        (by simp only [Complex.mk_eq_add_mul_I]; fun_prop))
    exact (h.1 (endConstituent x)).continuousOn.comp_continuous hq fun t =>
      slotRot_image_stdBand_subset_chartDomain x
        (mem_image_of_mem _ (stdChord_subset_stdBand (hmem t)))
  have hi : Function.Injective f := fun s t hst => by
    have := h.band_injOn x (stdChord_subset_stdBand (hmem s)) (stdChord_subset_stdBand (hmem t)) hst
    exact Subtype.ext (congrArg (fun q : ℝ × ℂ => q.2.im) this)
  have hr : range f = endArc χ x := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, hmem t, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨⟨q.2.im, abs_le.1 hq.2.2⟩, ?_⟩
      show χ _ (slotRot _ ((0 : ℝ), (⟨2, q.2.im⟩ : ℂ))) = _
      rw [show ((0 : ℝ), (⟨2, q.2.im⟩ : ℂ)) = q from
        Prod.ext hq.1.symm (Complex.ext hq.2.1.symm rfl)]
  have e := (hf.isClosedEmbedding hi).isEmbedding.toHomeomorph
  exact ⟨((Homeomorph.setCongr hr.symm).trans e.symm).trans (iccHomeoI _ _ (by norm_num))⟩

/-- Different places of one edge have disjoint arcs. -/
theorem disjoint_endArc (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hxy : x ≠ y) :
    Disjoint (endArc χ x) (endArc χ y) := by
  rw [disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', heq⟩
  have hqB := stdChord_subset_stdBand hq
  have hqB' := stdChord_subset_stdBand hq'
  rcases h.eq_or_of_band_eq x hqB (slotRot_image_stdBand_subset_chartDomain y
    (mem_image_of_mem _ hqB')) heq.symm with ⟨hc, hpp⟩ | ⟨y', -, -, hc, hpp⟩
  · exact hxy (eq_of_endConstituent_eq_of_endSlot_eq hc.symm
      (slot_eq_of_slotRot_eq (mem_stdOverlap_of_mem_stdBand hqB)
        (mem_stdOverlap_of_mem_stdBand hqB') hpp.symm))
  · have hf := stdFlip_mem_stdBand (twist (ends x).1) hqB
    have hs := slot_eq_of_slotRot_eq (mem_stdOverlap_of_mem_stdBand hqB')
      (mem_stdOverlap_of_mem_stdBand hf) hpp
    rw [← hs] at hpp
    have h1 : q'.2.re = 2 := hq'.2.1
    rw [slotRot_injective _ hpp, re_snd_stdFlip, hq.2.1] at h1
    norm_num at h1

/-- An edge meets the constituents in its two ends. -/
theorem edge_inter_iUnion (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (e : Fin ne) :
    edge e ∩ ⋃ c, Sum.elim leaf (Sum.elim diskLeaf node) c =
      endArc χ (ends.symm (e, false)) ∪ endArc χ (ends.symm (e, true)) := by
  have hends : ∀ b, (ends (ends.symm (e, b))).1 = e := fun b => by rw [Equiv.apply_symm_apply]
  apply Subset.antisymm
  · rintro z ⟨hz, hzA⟩
    obtain ⟨c, hc⟩ := mem_iUnion.1 hzA
    have hedge := h.2.2.2.2.2.1 (ends.symm (e, false))
    rw [hends] at hedge
    rw [hedge] at hz
    rw [h.constituent_eq] at hc
    obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hz
    obtain ⟨p', hp', heq⟩ := hc
    have hD := stdPiece_subset_stdDisc c hp'
    rcases h.eq_or_of_band_eq (ends.symm (e, false)) hq (stdPiece_subset_chartDomain c hp')
      heq.symm with ⟨-, hpp⟩ | ⟨y, hne, hy, hc', hpp⟩
    · rw [hpp] at hD
      exact Or.inl ⟨q, (mem_stdChord_iff_of_mem_stdBand hq).2
        (re_eq_two_of_slotRot_mem_stdDisc hq hD), rfl⟩
    · rw [hends] at hy hpp
      obtain rfl : y = ends.symm (e, true) := by
        rw [Equiv.eq_symm_apply]
        refine Prod.ext hy ?_
        by_contra hb
        exact hne (by
          rw [Equiv.eq_symm_apply]
          exact Prod.ext hy (by simpa using hb))
      have hq' : stdFlip (twist e) q ∈ stdBand := stdFlip_mem_stdBand _ hq
      rw [hpp] at hD heq
      refine Or.inr ⟨stdFlip (twist e) q, (mem_stdChord_iff_of_mem_stdBand hq').2
        (re_eq_two_of_slotRot_mem_stdDisc hq' hD), ?_⟩
      rw [← heq, ← hc']
  · have key : ∀ b, endArc χ (ends.symm (e, b)) ⊆
        edge e ∩ ⋃ c, Sum.elim leaf (Sum.elim diskLeaf node) c := by
      rintro b _ ⟨q, hq, rfl⟩
      constructor
      · have hedge := h.2.2.2.2.2.1 (ends.symm (e, b))
        rw [hends] at hedge
        rw [hedge]
        exact mem_image_of_mem _ (mem_image_of_mem _ (stdChord_subset_stdBand hq))
      · refine mem_iUnion.2 ⟨endConstituent (ends.symm (e, b)), ?_⟩
        rw [h.constituent_eq]
        exact mem_image_of_mem _ (slotRot_mem_stdPiece _ hq)
    exact union_subset (key false) (key true)

end Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The surface of a graph clasper in a Hausdorff manifold is the union of two compact sets `A` and
`B`.  The leaves, the disk-leaves and the nodes are the components of `A`, the edges are those of
`B`, and each edge meets `A` in two disjoint arcs. -/
theorem exists_decomposition [T2Space M] (G : GraphClasper o γ) :
    ∃ A B : Set M, G.carrier = A ∪ B ∧ IsCompact A ∧ IsCompact B ∧
      (∀ T, (∃ x ∈ A, connectedComponentIn A x = T) ↔
        T ∈ range G.leaf ∨ T ∈ range G.diskLeaf ∨ T ∈ range G.node) ∧
      (∀ T, (∃ x ∈ B, connectedComponentIn B x = T) ↔ T ∈ range G.edge) ∧
      ∀ e, ∃ a b : Set M, G.edge e ∩ A = a ∪ b ∧ Disjoint a b ∧
        Nonempty (a ≃ₜ unitInterval) ∧ Nonempty (b ≃ₜ unitInterval) := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  let P := Sum.elim G.leaf (Sum.elim G.diskLeaf G.node)
  have hPc : ∀ c, IsCompact (P c) := fun c => by
    show IsCompact (Sum.elim G.leaf (Sum.elim G.diskLeaf G.node) c)
    rw [h.constituent_eq]
    exact (isCompact_stdPiece c).image_of_continuousOn
      ((h.1 c).continuousOn.mono (stdPiece_subset_chartDomain c))
  have hPconn : ∀ c, IsConnected (P c) := by
    intro c
    rcases c with l | d | v
    · exact ⟨(h.edge_inter_endConstituent_nonempty (Sum.inl l)).right, G.isPreconnected_leaf l⟩
    · exact ⟨(h.edge_inter_endConstituent_nonempty (Sum.inr (Sum.inl d))).right,
        G.isPreconnected_diskLeaf d⟩
    · exact ⟨(h.edge_inter_endConstituent_nonempty (Sum.inr (Sum.inr (v, 0)))).right,
        G.isPreconnected_node v⟩
  have hPd : ∀ c c', c ≠ c' → Disjoint (P c) (P c') := fun c c' hc => by
    show Disjoint (Sum.elim G.leaf (Sum.elim G.diskLeaf G.node) c)
      (Sum.elim G.leaf (Sum.elim G.diskLeaf G.node) c')
    rw [h.constituent_eq, h.constituent_eq]
    exact h.disjoint_constituent hc
  have hEc : ∀ e, IsCompact (G.edge e) := fun e => by
    have he := h.2.2.2.2.2.1 (ends.symm (e, false))
    rw [Equiv.apply_symm_apply] at he
    rw [he]
    exact (isCompact_stdBand.image (contDiff_slotRot _).continuous).image_of_continuousOn
      ((h.1 _).continuousOn.mono (slotRot_image_stdBand_subset_chartDomain _))
  have hEd : ∀ e e', e ≠ e' → Disjoint (G.edge e) (G.edge e') := fun e e' hne => by
    rw [disjoint_left]
    intro z hz
    have he := h.2.2.2.2.2.1 (ends.symm (e, false))
    rw [Equiv.apply_symm_apply] at he
    rw [he] at hz
    obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hz
    exact h.band_notMem_edge _ hq (by rw [Equiv.apply_symm_apply]; exact hne.symm)
  refine ⟨⋃ c, P c, ⋃ e, G.edge e, ?_, isCompact_iUnion hPc, isCompact_iUnion hEc, fun T => ?_,
    fun T => ?_, fun e => ⟨_, _, edge_inter_iUnion h e, disjoint_endArc h ?_,
      nonempty_homeomorph_endArc h _, nonempty_homeomorph_endArc h _⟩⟩
  · simp only [GraphClasper.carrier, P, iUnion_sum, Sum.elim_inl, Sum.elim_inr, union_assoc]
  · rw [exists_connectedComponentIn_eq_iff (fun c => (hPc c).isClosed) hPconn hPd]
    simp [P]
  · exact exists_connectedComponentIn_eq_iff (fun e => (hEc e).isClosed)
      (fun e => ⟨G.edge_nonempty e, G.isPreconnected_edge e⟩) hEd T
  · intro hf
    simpa using ends.symm.injective hf

end Checks.ClasperSurface
