/-
The web of a child with drawn new faces.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Crossing
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildOldRegions
import Canon.Lemmas.Manifold3.Pattern.CutRegionSurface

/-!
# The web of a drawn child

In the child at a vertex of a cut region with drawn new faces the kept faces keep their places and
links and the new ones are drawn over the surface.  So off the surface the web is that of the
parent and holds the new sides, a place meets the web of a set of faces only for a face of the
set, and each link has a point off the sides, old and new.  A face of one side whose place reaches
the region of the vertex is, from one side or the other, a new face there.

The hypotheses are conditions of a good drawing, `Manifold3.Pattern.Cut.Placing`.

## Main definitions and results

* `Manifold3.Pattern.Cut.keptAt`: the kept faces at a vertex among those of the child.
* `Manifold3.Pattern.Cut.web_child_subset`: off the surface the web is the parent's.
* `Manifold3.Pattern.Cut.newSides_subset_web`: it holds the new sides.
* `Manifold3.Pattern.Cut.mem_of_mem_web_child`: a place meets only the web of its face.
* `Manifold3.Pattern.Cut.exists_link_point`: a link leaves the sides.
-/

noncomputable section

open Set Topology TopManifold

namespace Manifold3.Pattern.Cut

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F} [T2Space X] [CompactSpace X'] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace W] (c : Cut m m') (st : Stage m p G D)
  (hp : Canon.IsUniversalCover p) (w₀ : W) [MulAction G (Canon.Piece (p w₀) c.C.surfaceᶜ)]
  {L : Type} [MulAction G L] {σ : Skeleton G D (Canon.Piece (p w₀) c.C.surfaceᶜ)}
  (S : CutRegion σ L) (hσS : ∀ u x, u ∈ σ.S x ↔ x ∈ c.C.vertexSet hp w₀ (st.place u))
  (v : Canon.Piece (p w₀) c.C.surfaceᶜ)

omit [T2Space X] [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- The kept faces at a vertex among the faces of the child there. -/
def keptAt : D.induce {u | v ∈ c.C.vertexSet hp w₀ (st.place u)} ↪g S.graphAt v where
  toFun := fun u => ⟨.inl ⟨(v, u.1), (hσS u.1 v).2 u.2⟩, rfl⟩
  inj' := fun _ _ h => Subtype.ext
    (congrArg Prod.snd (congrArg Subtype.val (Sum.inl_injective (congrArg Subtype.val h))))
  map_rel_iff' := ⟨fun h => (S.newFaces.childAdj_inl_inl.1 h).2,
    fun h => S.newFaces.childAdj_inl_inl.2 ⟨rfl, h⟩⟩

variable {place : S.New → Set W} {link : σ.Kept ⊕ S.New → σ.Kept ⊕ S.New → Set W}
  (hsubset : ∀ n, ∃ e : Canon.Piece (p w₀) c.C.surface, place n ⊆ hp.pieceSet w₀ e ∧
    (S.newEdge n = (c.C.minus e, c.C.plus e) ∨ S.newEdge n = (c.C.plus e, c.C.minus e)))
  (hdisj : ∀ a n, S.vertexAt a = (S.newEdge n).1 → a ≠ .inr n →
    Disjoint (st.childPlace place a) (place n))
  (hexists : ∀ v, ∀ w ∈ p ⁻¹' c.newSides ∩ c.C.region hp w₀ v, ∃ n, (S.newEdge n).1 = v ∧
    place n = connectedComponentIn (p ⁻¹' (m.sides ∪ c.newSides)) w)
  (hcomm : ∀ a b, link a b = link b a)
  (harc : ∀ a n, S.newFaces.childAdj.Adj a (.inr n) → ∃ f : unitInterval → W, Continuous f ∧
    Function.Injective f ∧ range f = link a (.inr n) ∧ f ⁻¹' st.childPlace place a = {0} ∧
      f ⁻¹' place n = {1})
  (hlink : ∀ a n, S.newFaces.childAdj.Adj a (.inr n) →
    link a (.inr n) ⊆ p ⁻¹' c.C.surface ∩ c.C.region hp w₀ (S.newEdge n).1)
  (hmeet : ∀ a b d, S.newFaces.childAdj.Adj a b → S.vertexAt d = S.vertexAt a →
    (a.isRight ∨ b.isRight ∨ d.isRight) →
    Disjoint (st.childLink link a b \ (st.childPlace place a ∪ st.childPlace place b))
      (st.childPlace place d))

omit [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
include hsubset hcomm hlink in
/-- **Off the surface the web of a child is that of the parent.** -/
theorem web_child_subset {y : c.LiftedPiece hp w₀ v} 
    (hy : y ∈ web (S.graphAt v)
      (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
      (fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}) univ)
    (hyS : p y.1.1.2 ∉ c.C.surface) : y.1.1.2 ∈ web D st.place st.link univ := by
  rcases hy with hy | hy
  · obtain ⟨⟨k | n, ha⟩, -, hya⟩ := mem_iUnion₂.1 hy
    · exact .inl (mem_iUnion₂.2 ⟨k.1.2, mem_univ _, hya⟩)
    · obtain ⟨e, he, -⟩ := hsubset n
      exact absurd (he hya).1 hyS
  · simp only [mem_iUnion] at hy
    obtain ⟨⟨k | n, ha⟩, -, ⟨k' | n', hb⟩, -, h, hyl⟩ := hy
    · exact .inr (mem_iUnion₂.2 ⟨k.1.2, mem_univ _, mem_iUnion₂.2 ⟨k'.1.2, mem_univ _,
        mem_iUnion.2 ⟨(S.newFaces.childAdj_inl_inl.1 h).2, hyl⟩⟩⟩)
    · exact absurd (hlink (.inl k) n' h hyl).1 hyS
    · exact absurd (hlink (.inl k') n h.symm ((hcomm (.inr n) (.inl k')).le hyl)).1 hyS
    · exact absurd (hlink (.inr n) n' h hyl).1 hyS

include hexists in
/-- **The web of a child holds the new sides.** -/
theorem newSides_subset_web (hX : IsTopologicalManifold 3 X) {y : c.LiftedPiece hp w₀ v}
    (hy : p y.1.1.2 ∈ c.newSides) :
    y ∈ web (S.graphAt v)
      (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
      (fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}) univ := by
  obtain ⟨n, hn, hpl⟩ := hexists v y.1.1.2 ⟨hy, c.mem_region hp w₀ hX y⟩
  refine .inl (mem_iUnion₂.2 ⟨⟨.inr n, hn⟩, mem_univ _, ?_⟩)
  show y.1.1.2 ∈ place n
  rw [hpl]
  exact mem_connectedComponentIn (F := p ⁻¹' (m.sides ∪ c.newSides)) (.inr hy)

omit [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X] [T2Space X]
  [LocallyPathConnectedSpace W] in
include hdisj in
/-- Different faces of one child are drawn apart. -/
theorem disjoint_childPlace {a b : σ.Kept ⊕ S.New} (ha : S.vertexAt a = v)
    (hb : S.vertexAt b = v) (hne : a ≠ b) :
    Disjoint (st.childPlace place a) (st.childPlace place b) := by
  rcases b with k' | n'
  · rcases a with k | n
    · exact st.disjoint_place _ _ fun h =>
        hne (congrArg Sum.inl (Subtype.ext (Prod.ext (ha.trans hb.symm) h)))
    · exact (hdisj (.inl k') n (hb.trans ha.symm) hne.symm).symm
  · exact hdisj a n' (ha.trans hb.symm) hne

omit [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
include hdisj hmeet in
/-- **A place meets only the web of its face.** -/
theorem mem_of_mem_web_child (a : S.FaceAt v) (s : Set (S.FaceAt v))
    (y : c.LiftedPiece hp w₀ v) (hy : y.1.1.2 ∈ st.childPlace place a.1)
    (hs : y ∈ web (S.graphAt v)
      (fun a => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childPlace place a.1})
      (fun a b => {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.childLink link a.1 b.1}) s) :
    a ∈ s := by
  have eq : ∀ {b : S.FaceAt v}, y.1.1.2 ∈ st.childPlace place b.1 → a = b := fun {b} hb =>
    Subtype.ext <| by_contra fun hne =>
      (c.disjoint_childPlace st w₀ S v hdisj a.2 b.2 hne).notMem_of_mem_left hy hb
  rcases hs with hs | hs
  · obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.1 hs
    exact eq hyb ▸ hb
  simp only [mem_iUnion] at hs
  obtain ⟨b, hb, b', hb', h, hyl⟩ := hs
  by_cases hyb : y.1.1.2 ∈ st.childPlace place b.1
  · exact eq hyb ▸ hb
  by_cases hyb' : y.1.1.2 ∈ st.childPlace place b'.1
  · exact eq hyb' ▸ hb'
  suffices hd : Disjoint (st.childLink link b.1 b'.1 \
      (st.childPlace place b.1 ∪ st.childPlace place b'.1)) (st.childPlace place a.1) from
    absurd hy (hd.notMem_of_mem_left ⟨hyl, fun hn => hn.elim hyb hyb'⟩)
  by_cases hr : b.1.isRight ∨ b'.1.isRight ∨ a.1.isRight
  · exact hmeet b.1 b'.1 a.1 h (a.2.trans b.2.symm) hr
  · simp only [not_or] at hr
    obtain ⟨k | n, _⟩ := b <;> obtain ⟨k' | n', _⟩ := b' <;> obtain ⟨k'' | n'', _⟩ := a <;>
      simp only [Sum.isRight_inl, Sum.isRight_inr] at hr <;> try tauto
    exact st.disjoint_link_place _ _ _ (S.newFaces.childAdj_inl_inl.1 h).2

include hσS hexists hcomm harc hlink hmeet in
/-- **A link leaves the sides**, old and new. -/
theorem exists_link_point (hX : IsTopologicalManifold 3 X) {a b : S.FaceAt v}
    (h : (S.graphAt v).Adj a b) :
    ∃ y : c.LiftedPiece hp w₀ v, y.1.1.2 ∈ st.childLink link a.1 b.1 ∧
      p y.1.1.2 ∉ m.sides ∪ c.newSides := by
  have hb : IsClosed (boundary 3 X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  have hloc := IsSplitting.exists_nhds_loops_null hX
  obtain ⟨z, hz, hzv⟩ : ∃ z ∈ st.childLink link a.1 b.1 \
      (st.childPlace place a.1 ∪ st.childPlace place b.1), z ∈ c.C.region hp w₀ v := by
    have mid : ∀ {a n}, S.newFaces.childAdj.Adj a (.inr n) → (S.newEdge n).1 = v →
        ∃ z ∈ link a (.inr n) \ (st.childPlace place a ∪ place n), z ∈ c.C.region hp w₀ v := by
      intro a n h hn
      obtain ⟨f, -, -, hr, h0, h1⟩ := harc a n h
      obtain ⟨t, ht0, ht1⟩ : (Ioo (0 : unitInterval) 1).Nonempty := nonempty_Ioo.2 zero_lt_one
      have hf : f t ∈ link a (.inr n) := hr ▸ mem_range_self t
      exact ⟨f t, ⟨hf, fun hn => hn.elim (fun hn => ht0.ne' ((Set.ext_iff.1 h0 t).1 hn))
        fun hn => ht1.ne ((Set.ext_iff.1 h1 t).1 hn)⟩, hn ▸ (hlink a n h hf).2⟩
    obtain ⟨k | n, ha⟩ := a <;> obtain ⟨k' | n', hb'⟩ := b
    · have hD := (S.newFaces.childAdj_inl_inl.1 h).2
      obtain ⟨z, hz⟩ := st.link_diff_nonempty hD
      have hk : v ∈ c.C.vertexSet hp w₀ (st.place k.1.2) := ha ▸ (hσS _ _).1 k.2
      have hk' : v ∈ c.C.vertexSet hp w₀ (st.place k'.1.2) := hb' ▸ (hσS _ _).1 k'.2
      exact ⟨z, hz, st.link_subset_region st.sides_traces c hp hb w₀ hloc hD hk hk' hz.1⟩
    · exact mid (a := .inl k) h hb'
    · obtain ⟨z, hz, hzv⟩ := mid (a := .inl k') h.symm ha
      refine ⟨z, ⟨?_, fun hn => hz.2 hn.symm⟩, hzv⟩
      show z ∈ link (.inr n) (.inl k')
      rw [hcomm]
      exact hz.1
    · exact mid (a := .inr n) h hb'
  set e := c.splitting.regionHomeomorph hp w₀ c.isManifold hloc v
  have hez : (e.symm ⟨z, hzv⟩).1.1.2 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzv⟩)
  refine ⟨e.symm ⟨z, hzv⟩, by rw [hez]; exact hz.1, ?_⟩
  rw [hez]
  rintro (hs | hs)
  · obtain ⟨u, hu⟩ := st.exists_side z hs
    have hzu : z ∈ st.place u := hu ▸ mem_connectedComponentIn hs
    by_cases hr : a.1.isRight ∨ b.1.isRight
    · exact (hmeet a.1 b.1 (.inl ⟨(v, u), (hσS u v).2 ⟨z, hzu, hzv⟩⟩) h a.2.symm
        (by tauto)).notMem_of_mem_left hz hzu
    · simp only [not_or] at hr
      obtain ⟨k | n, _⟩ := a <;> obtain ⟨k' | n', _⟩ := b <;>
        simp only [Sum.isRight_inl, Sum.isRight_inr] at hr <;> try tauto
      exact (st.disjoint_link_place _ _ u (S.newFaces.childAdj_inl_inl.1 h).2).notMem_of_mem_left
        hz hzu
  · obtain ⟨n, hn, hpl⟩ := hexists v z ⟨hs, hzv⟩
    refine (hmeet a.1 b.1 (.inr n) h (hn.trans a.2.symm) (.inr (.inr rfl))).notMem_of_mem_left hz ?_
    show z ∈ place n
    rw [hpl]
    exact mem_connectedComponentIn (F := p ⁻¹' (m.sides ∪ c.newSides)) (.inr hs)

end Manifold3.Pattern.Cut

end
