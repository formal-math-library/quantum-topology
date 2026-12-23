/-
The signs of the triangles beside a link in the rim of a cut.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.MinusRule
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimCircles
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.RimTriangles
import Canon.Lemmas.Combinatorics.FinePattern.RefinedOrientation
import Canon.Lemmas.Manifold3.Pattern.CutRegionTie

/-!
# The rule at the rim

Let two adjacent faces follow each other along the rim of a lifted surface.  Their link runs there
inside one edge of the triangulation of the cut, and if the rim runs along the orientation read
from the minus end it increases towards the second face.  So the left rule and the left sign of
the stage give the sign of the two triangles at the link: minus one at the minus end, one at the
plus end.  This is what ties the sign of the stage to a cut region at the rim.

## Main results

* `Manifold3.Pattern.LiftedRim.eventually_mem_arc`: the link ends along the arc before the mark.
* `Manifold3.Pattern.LiftedRim.exists_signed_neighbours`: the signs at the two ends.
* `Manifold3.Pattern.Cut.Triangulation.rim_follows`: the direction of the rim.
* `Manifold3.Pattern.Cut.Triangulation.exists_opposite_at_rim`: the rule at the cut region.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

/-- A continuous function on the interval that is injective near each point is injective. -/
private theorem injective_of_forall_injOn_nhds {φ : unitInterval → ℝ} (hφ : Continuous φ)
    (h : ∀ t, ∃ N ∈ 𝓝 t, InjOn φ N) : Function.Injective φ := by
  intro a b hab
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hab.symm (Ne.symm hne) ((not_lt.1 hlt).lt_of_ne (Ne.symm hne))
  suffices key : ∀ ψ : unitInterval → ℝ, Continuous ψ → (∀ t, ∃ N ∈ 𝓝 t, InjOn ψ N) →
      ∀ c ∈ Ioo a b, (∀ x ∈ Icc a b, ψ x ≤ ψ c) → False by
    obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hlt.le) hφ.continuousOn
    obtain ⟨d, hd, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hlt.le) hφ.continuousOn
    by_cases hca : φ c = φ a
    · by_cases hda : φ d = φ a
      · obtain ⟨e, he⟩ := nonempty_Ioo.2 hlt
        exact key φ hφ h e he fun x hx => (hmax hx).trans
          ((hca.trans hda.symm).trans_le (hmin (Ioo_subset_Icc_self he)))
      · refine key (fun x => -φ x) hφ.neg (fun t => (h t).imp fun N hN => ⟨hN.1,
          fun x hx y hy e => hN.2 hx hy (neg_inj.1 e)⟩) d
          ⟨hd.1.lt_of_ne fun e => hda (by rw [e]), hd.2.lt_of_ne fun e => hda (by rw [e, hab])⟩
          fun x hx => neg_le_neg (hmin hx)
    · exact key φ hφ h c
        ⟨hc.1.lt_of_ne fun e => hca (by rw [e]), hc.2.lt_of_ne fun e => hca (by rw [e, hab])⟩
        fun x hx => hmax hx
  intro ψ hψ hloc c hc hmax
  obtain ⟨N, hN, hinj⟩ := hloc c
  obtain ⟨l, u, hlu, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨a, hc.1⟩ ⟨b, hc.2⟩).1
    (inter_mem hN (Icc_mem_nhds hc.1 hc.2))
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 hlu.1
  obtain ⟨z, hz⟩ := nonempty_Ioo.2 hlu.2
  have hxN := hsub ⟨hx.1, hx.2.trans hlu.2⟩
  have hzN := hsub ⟨hlu.1.trans hz.1, hz.2⟩
  have hcN := hsub hlu
  have hxc : ψ x < ψ c := (hmax x hxN.2).lt_of_ne fun e => hx.2.ne (hinj hxN.1 hcN.1 e)
  have hzc : ψ z < ψ c := (hmax z hzN.2).lt_of_ne fun e => hz.1.ne' (hinj hzN.1 hcN.1 e)
  obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc hx.2.le hψ.continuousOn
    (show max (ψ x) (ψ z) ∈ Icc (ψ x) (ψ c) from ⟨le_max_left _ _, max_le hxc.le hzc.le⟩)
  obtain ⟨w, hw, hw'⟩ := intermediate_value_Icc' hz.1.le hψ.continuousOn
    (show max (ψ x) (ψ z) ∈ Icc (ψ z) (ψ c) from ⟨le_max_right _ _, max_le hxc.le hzc.le⟩)
  have hyN := hsub ⟨hx.1.trans_le hy.1, hy.2.trans_lt hlu.2⟩
  have hwN := hsub ⟨hlu.1.trans_le hw.1, hw.2.trans_lt hz.2⟩
  obtain rfl : y = c :=
    le_antisymm hy.2 (hw.1.trans_eq (hinj hwN.1 hyN.1 (hw'.trans hy'.symm)))
  exact (max_lt hxc hzc).ne hy'.symm

/-- A point in two edges is a vertex of both. -/
private theorem exists_eq_single_of_mem_closedFace_two {ι : Type} [Fintype ι] [DecidableEq ι]
    {x : ι → ℝ} {s s' : Finset ι} (hs : s.card = 2) (hs' : s'.card = 2) (hne : s ≠ s')
    (hx : x ∈ closedFace s) (hx' : x ∈ closedFace s') : ∃ i ∈ s, x = Pi.single i 1 := by
  obtain ⟨i, hi, hi'⟩ : ∃ i ∈ s, i ∉ s' := Finset.not_subset.1 fun h =>
    hne (Finset.eq_of_subset_of_card_le h (by omega))
  obtain ⟨j, hj⟩ : ∃ j, s.erase i = {j} := Finset.card_eq_one.1 (by
    rw [Finset.card_erase_of_mem hi, hs])
  have hzero : ∀ o, o ≠ j → x o = 0 := fun o ho => by
    by_cases hos : o ∈ s
    · obtain rfl : o = i := by_contra fun h =>
        ho (Finset.mem_singleton.1 (hj ▸ Finset.mem_erase.2 ⟨h, hos⟩))
      exact hx'.2 _ hi'
    · exact hx.2 o hos
  refine ⟨j, Finset.mem_of_mem_erase (hj.symm ▸ Finset.mem_singleton_self j), ?_⟩
  funext o
  rcases eq_or_ne o j with rfl | ho
  · rw [Pi.single_eq_same, ← hx.1.2]
    exact (Finset.sum_eq_single o (fun k _ hk => hzero k hk) (by simp)).symm
  · rw [Pi.single_eq_of_ne ho, hzero o ho]

/-- A path in a union of edges that meets no end inside stays in one edge. -/
private theorem exists_edge_of_path {ι : Type} [Fintype ι] [DecidableEq ι] {R : Set (Finset ι)}
    (hR : ∀ s ∈ R, s.card = 2) {α : unitInterval → ι → ℝ} (hα : Continuous α)
    (hcov : ∀ t, ∃ s ∈ R, α t ∈ closedFace s)
    (hnv : ∀ t ∈ Ioo (0 : unitInterval) 1, ∀ s ∈ R, ∀ i ∈ s, α t ≠ Pi.single i 1) :
    ∃ s ∈ R, ∀ t, α t ∈ closedFace s := by
  obtain ⟨t₀, ht₀⟩ := nonempty_Ioo.2 (zero_lt_one' unitInterval)
  obtain ⟨s, hs, hst⟩ := hcov t₀
  refine ⟨s, hs, ?_⟩
  set A := α ⁻¹' closedFace s with hA
  set B := ⋃ s' ∈ R \ {s}, α ⁻¹' closedFace s' with hB
  have hclA : IsClosed A := (AbstractSimplicialComplex.isClosed_closedFace s).preimage hα
  have hclB : IsClosed B := (toFinite _).isClosed_biUnion fun s' _ =>
    (AbstractSimplicialComplex.isClosed_closedFace s').preimage hα
  have hdisj : Ioo (0 : unitInterval) 1 ∩ (A ∩ B) = ∅ := by
    refine eq_empty_of_forall_notMem fun t ⟨ht, htA, htB⟩ => ?_
    obtain ⟨s', ⟨hs', hne⟩, hts'⟩ := mem_iUnion₂.1 htB
    obtain ⟨i, hi, e⟩ := exists_eq_single_of_mem_closedFace_two (hR s hs) (hR s' hs')
      (fun h => hne h.symm) htA hts'
    exact hnv t ht s hs i hi e
  have hsub : Ioo (0 : unitInterval) 1 ⊆ A := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_Ioo A B hclA hclB
      (fun t _ => ?_) hdisj).resolve_right fun h => ?_
    · obtain ⟨s', hs', ht⟩ := hcov t
      rcases eq_or_ne s' s with rfl | hne
      · exact .inl ht
      · exact .inr (mem_iUnion₂.2 ⟨s', ⟨hs', hne⟩, ht⟩)
    · exact (Set.ext_iff.1 hdisj t₀).1 ⟨ht₀, hst, h ht₀⟩
  intro t
  refine closure_minimal hsub hclA ?_
  rw [closure_Ioo zero_ne_one]
  exact ⟨unitInterval.nonneg', unitInterval.le_one'⟩

namespace Manifold3.Pattern

attribute [local instance] Region.decEq Region.decEqColour Region.finite

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}

namespace LiftedRim

variable {Pos : Type} (Q : LiftedRim c st Pos) (hp : Canon.IsUniversalCover p) [T2Space X]
  (hX : IsTopologicalManifold 3 X) (hb : IsClosed (boundary 3 X)) [LocallyPathConnectedSpace W]
  (w₀ : W)
  (hsingle : ∀ y z : Pos, y ∈ Function.periodicPts Q.next →
    Q.piece hp w₀ y = Q.piece hp w₀ z → Q.next.SameCycle y z)

include hsingle in
/-- **The link of two faces that follow each other ends along the arc before the second mark.** -/
theorem eventually_mem_arc {y : Pos} {u v : F} (hy : Q.label hp hX hb y = .inl u)
    (hy' : Q.label hp hX hb (Q.next y) = .inl v) (h : D.Adj u v)
    (hlink : st.link u v ⊆ hp.pieceSet w₀ (Q.piece hp w₀ y)) {f : unitInterval → W}
    (hf : Continuous f) (hfr : range f = st.link u v) (hf0 : f ⁻¹' st.place u = {0})
    (hf1 : f ⁻¹' st.place v = {1}) :
    f 1 = Q.pt (Q.next y) ∧ ∀ᶠ t in 𝓝 1, f t ∈ Q.arc y := by
  set hk := Q.exists_back_marked hp hX hb
  set e := Q.piece hp w₀ y
  obtain ⟨hmy, hry, hyu, hyv⟩ := Q.change_spec hp hX hb h.ne hy hy'
  have hR : st.link u v ⊆ p ⁻¹' (c.C.surface ∩ boundary 3 X) := fun x hx =>
    ⟨(hlink hx).1, closure_minimal sdiff_subset hb (st.link_subset u v h hx)⟩
  have hmem : ∀ t, f t ∈ st.link u v := fun t => hfr ▸ mem_range_self t
  -- the two ends
  have hend : ∀ {t} {u'} {x : Pos}, f t ∈ st.place u' → Q.label hp hX hb x = .inl u' →
      Q.piece hp w₀ x = e → f t = Q.pt (Q.root hp hX hb x) := by
    intro t u' x ht hx hxe
    obtain ⟨x', hx'⟩ := Q.place_mem u' ⟨ht, (hR (hmem t)).1⟩
    rw [← hx'] at ht ⊢
    have hrx : Q.root hp hX hb x' = x' := lastMarked_of_marked Q.next Q.Marked hk (.inl ⟨u', ht⟩)
    have hPx : Q.piece hp w₀ x' = e := (hlink (hx' ▸ hmem t)).2
    rw [← Q.root_eq hp hX hb w₀ ((Q.label_eq_inl_iff hp hX hb).2 (hrx.symm ▸ ht)) hx
      (hPx.trans hxe.symm), hrx]
  have h1 : f 1 = Q.pt (Q.next y) := by
    rw [hend ((Set.ext_iff.1 hf1 1).2 rfl) hy' (Q.piece_next hp w₀ y), hry]
  have h0 : f 0 = Q.pt (Q.root hp hX hb y) := hend ((Set.ext_iff.1 hf0 0).2 rfl) hy rfl
  refine ⟨h1, ?_⟩
  -- all arcs inside the link have one root
  set C := st.link u v \ (st.place u ∪ st.place v)
  have hCm : ∀ x, Q.pt x ∈ C → ¬ Q.Marked x := fun x hx hm => hm.elim
    (fun ⟨w, hw⟩ => (st.disjoint_link_place u v w h).notMem_of_mem_left hx hw)
    fun hn => c.notMem_newSides hp (st.link_subset u v h hx.1) hn
  have hroot : ∀ x, Q.pt x ∈ C → ∀ a, Q.pt x ∈ Q.arc a →
      Q.root hp hX hb a = Q.root hp hX hb x := by
    intro x hx a ha
    rcases Q.eq_or_eq x a ha with rfl | rfl
    · rfl
    · exact (lastMarked_apply Q.next Q.Marked hk (hCm _ hx)).symm
  obtain ⟨z₀, hz₀⟩ := st.link_diff_nonempty h
  obtain ⟨y₀, hy₀⟩ := mem_iUnion.1 (Q.cover (hR hz₀.1))
  set r := Q.root hp hX hb y₀
  have hcls : ∀ {z}, z ∈ st.link u v → ∃ a, Q.root hp hX hb a = r ∧ z ∈ Q.arc a := fun hz => by
    obtain ⟨⟨a, ha⟩, hza⟩ := mem_iUnion.1 (Q.subset_class (Q.root hp hX hb)
      (st.isPreconnected_link_diff u v h) (sdiff_subset.trans hR) hroot hz₀ hy₀
      (st.link_subset_closure_diff h hz))
    exact ⟨a, ha, hza⟩
  have hry' : Q.root hp hX hb (Q.root hp hX hb y) = Q.root hp hX hb y :=
    lastMarked_of_marked Q.next Q.Marked hk (.inl ⟨u, hyu⟩)
  have hne : Q.root hp hX hb y ≠ Q.next y := fun e' =>
    (st.disjoint_place u v h.ne).notMem_of_mem_left hyu (e' ▸ hyv)
  have hrr : r = Q.root hp hX hb y := by
    obtain ⟨a, har, ha⟩ := hcls (hmem 1)
    obtain ⟨b, hbr, hb0⟩ := hcls (hmem 0)
    rw [h1] at ha
    rw [h0] at hb0
    rcases Q.eq_or_eq _ b hb0 with e₀ | e₀
    · rw [← hbr, ← e₀, hry']
    rcases Q.eq_or_eq _ a ha with e₁ | e₁
    · exfalso
      have hbl : Q.label hp hX hb b = .inl v := by
        rw [label_eq_inl_iff, hbr, ← har, ← e₁, hry]
        exact hyv
      have hbl' : Q.label hp hX hb (Q.next b) = .inl u := by
        rw [← e₀, label_eq_inl_iff, hry']
        exact hyu
      have hP : Q.piece hp w₀ y = Q.piece hp w₀ b := by
        rw [← Q.piece_next hp w₀ b, ← e₀, Q.piece_root]
      obtain rfl := Q.eq_of_change hp hX hb w₀ hsingle h.ne (.inl ⟨hy, hy'⟩) (.inr ⟨hbl, hbl'⟩) hP
      exact hne e₀
    · rw [← har, ← Q.next.injective e₁]
  have hU : IsClosed (⋃ a : {a // Q.pt (Q.next y) ∉ Q.arc a}, Q.arc a) :=
    (Q.locallyFinite.comp_injective Subtype.val_injective).isClosed_iUnion fun a =>
      Q.isClosed_arc a.1
  filter_upwards [hf.continuousAt.preimage_mem_nhds (hU.isOpen_compl.mem_nhds (x := f 1) (by
    rw [h1]
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun a => a.2))] with t ht
  obtain ⟨a, har, ha⟩ := hcls (hmem t)
  have hya : Q.pt (Q.next y) ∈ Q.arc a := by_contra fun h' => ht (mem_iUnion.2 ⟨⟨a, h'⟩, ha⟩)
  rcases Q.eq_or_eq _ a hya with e₁ | e₁
  · rw [← e₁, hry] at har
    exact absurd (har.trans hrr).symm hne
  · rwa [Q.next.injective e₁]

variable [CompactSpace X] [ConnectedSpace X] [LocallyCompactSpace W] [CompactSpace X']
  (harc : ∀ w ∈ p ⁻¹' (c.C.surface ∩ m.cusp),
    IsPreconnected (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) w \ p ⁻¹' m.sides))
  (hline : ∀ l : NewSideLine c p, ¬ IsCompact l.1)
  {τ : F → F → F → SignType} (hτ : IsCornerSign D st.sign τ)
  (hleft : IsLeftSign m p D st.place st.link τ)
  {ι : Type} [Fintype ι] [DecidableEq ι] {L : AbstractSimplicialComplex ι}
  (e₀ : L.stdRealization ≃ₜ c.C.surface) {R : Set (Finset ι)} (hR2 : ∀ s ∈ R, s.card = 2)
  (hRrim : Subtype.val '' (e₀ '' complexPart R) = c.C.surface ∩ boundary 3 X)
  (hRv : ∀ s ∈ R, ∀ i ∈ s, (e₀ (L.vertex i) : X) ∈ m.vertices)
  {P : ι → ι → ι → Prop}
  (hrule : ∀ i j k, P i j k → ∀ (d : Canon.Piece (p w₀) c.C.surface) (side : Bool)
    (α : unitInterval → L.stdRealization) (a g : unitInterval → LiftedCut c.q p),
    Continuous a → Continuous g → (∀ t, (α t : ι → ℝ) ∈ closedFace {i, j}) →
    StrictMono (fun t => (α t : ι → ℝ) j) → (∀ t, p (a t).1.2 = (e₀ (α t) : X)) →
    (∀ t, (a t).1.2 ∈ hp.pieceSet w₀ d) →
    (∀ t, c.splitting.vertex hp w₀ c.isManifold (a t) =
      if side then c.C.minus d else c.C.plus d) →
    g 0 = a midTime → ({i, j} : Finset ι) ∈ R → (∀ t, (g t).1.1 ∈ boundary 3 X') →
    (∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε → p (g t).1.2 ∉ c.C.surface) →
    ((fun t => p (a t).1.2, fun t => p (g t).1.2) ∈ m.left ↔ side = false))
  (hdir : ∀ y : Pos, ∃ i j k, P i j k ∧ ({i, j} : Finset ι) ∈ R ∧ ∀ z ∈ Q.arc y,
    ∀ x x' : L.stdRealization, p z = e₀ x → p (Q.pt (Q.next y)) = e₀ x' →
      (x : ι → ℝ) ∈ closedFace {i, j} ∧ (x : ι → ℝ) j ≤ (x' : ι → ℝ) j)

include hsingle harc hline hτ hleft hR2 hRrim hRv hrule hdir in
/-- **The signs at a link in the rim**: of two faces following each other the triangle at the
minus end has sign minus one and the triangle at the plus end has sign one. -/
theorem exists_signed_neighbours {y : Pos} {u v : F} (hy : Q.label hp hX hb y = .inl u)
    (hy' : Q.label hp hX hb (Q.next y) = .inl v) (h : D.Adj u v) :
    letI := vertexAction c.C hp w₀ st.deck
    (∃ w, D.Adj u w ∧ D.Adj v w ∧ st.sign u v w = -1 ∧
      w ∈ (st.skeleton c hp w₀ hX).S (c.C.minus (Q.piece hp w₀ y))) ∧
    ∃ w, D.Adj u w ∧ D.Adj v w ∧ st.sign u v w = 1 ∧
      w ∈ (st.skeleton c hp w₀ hX).S (c.C.plus (Q.piece hp w₀ y)) := by
  let := vertexAction c.C hp w₀ st.deck
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  have hloc := IsSplitting.exists_nhds_loops_null hX
  set d := Q.piece hp w₀ y
  obtain ⟨hmy, hry, hyu, hyv⟩ := Q.change_spec hp hX hb h.ne hy hy'
  have hu : (st.place u ∩ hp.pieceSet w₀ d).Nonempty :=
    ⟨_, hyu, (Q.pt_rim _).1, Q.piece_root hp hX hb w₀ y⟩
  have hv : (st.place v ∩ hp.pieceSet w₀ d).Nonempty :=
    ⟨_, hyv, (Q.pt_rim _).1, Q.piece_next hp w₀ y⟩
  obtain ⟨-, wm, wp, hN, hm₁, hm₂, hp₁, hp₂⟩ :=
    st.crossing_neighbours c hp hX harc hline w₀ h hu hv
  have hlink := st.link_subset_pieceSet st.sides_traces c hp hb w₀ h hu hv
  have hbdl : ∀ z ∈ st.link u v, p z ∈ boundary 3 X := fun z hz =>
    closure_minimal sdiff_subset hb (st.link_subset u v h hz)
  have htr : st.link u v ⊆ p ⁻¹' m.traces := fun z hz => c.rim_subset ⟨(hlink hz).1, hbdl z hz⟩
  obtain ⟨hwm₁, hwm₂⟩ := hN.ge (mem_insert wm {wp})
  obtain ⟨hwp₁, hwp₂⟩ := hN.ge (mem_insert_of_mem wm (mem_singleton wp))
  suffices key : ∀ (side : Bool) (w : F), D.Adj u w → D.Adj v w →
      w ∉ (st.skeleton c hp w₀ hX).S (if side then c.C.plus d else c.C.minus d) →
      st.sign u v w = if side then -1 else 1 from
    ⟨⟨wm, hwm₁, hwm₂, key true wm hwm₁ hwm₂ hm₂, hm₁⟩,
      wp, hwp₁, hwp₂, key false wp hwp₁ hwp₂ hp₂, hp₁⟩
  intro side w huw hvw hnot
  set E := if side then c.C.minus d else c.C.plus d
  -- the region of the triangle lies at the end
  obtain ⟨R₁, ⟨hR₁, hs₁⟩, -⟩ :=
    st.cell_region {u, v, w} (.inl ⟨u, v, w, h, hvw, huw.symm, rfl⟩)
  have hd₁ := st.region_triangle_disjoint c hp hX harc hline h hvw huw.symm hR₁ hs₁
  have hbd₁ : R₁ ⊆ p ⁻¹' boundary 3 X := fun z hz => (st.subset_of_mem_regions hR₁ hz).1
  obtain ⟨z, hz⟩ := st.link_diff_nonempty h
  obtain ⟨Hm, Hp, -, -, -, -, hmS, hpS, hH⟩ := st.exists_side_regions c hp hX w₀ h hlink hz
  have hR₁E : R₁ ⊆ hp.pieceSet w₀ E := by
    have hpre : IsPreconnected R₁ := by
      obtain ⟨z', -, rfl⟩ := id hR₁
      exact isPreconnected_connectedComponentIn
    have side' : ∀ {H : Set W} {x}, H ⊆ hp.pieceSet w₀ x → (R₁ ∩ H).Nonempty →
        R₁ ⊆ hp.pieceSet w₀ x ∧ w ∈ (st.skeleton c hp w₀ hX).S x := by
      rintro H x hHx ⟨q, hqR, hqH⟩
      obtain ⟨r, hr⟩ := c.C.exists_subset_pieceSet_compl hp w₀ hpre hd₁ hqR
      obtain rfl : r = x := (hr hqR).2.symm.trans (hHx hqH).2
      obtain ⟨q', hq', hqw⟩ := hs₁.meets_place w (by simp)
      exact ⟨hr, q', hqw,
        closure_minimal (fun t ht => .inl (hr ht)) (c.C.isClosed_region hp w₀ r) hq'⟩
    rcases hH R₁ hbd₁ hd₁ (hs₁.link_subset u (by simp) v (by simp) h hz.1) with hh | hh
    · obtain ⟨h₁, h₂⟩ := side' hmS hh
      cases side
      exacts [absurd h₂ hnot, h₁]
    · obtain ⟨h₁, h₂⟩ := side' hpS hh
      cases side
      exacts [h₁, absurd h₂ hnot]
  have hcor : IsCorner D u v w := ⟨h, huw, .inl hvw⟩
  obtain ⟨f, γ, hf, hfi, hfr, hf0, hf1, hγ, hγ0, hγR, hiff⟩ :=
    hleft u v w {u, v, w} R₁ hcor (.inl ⟨u, v, w, h, hvw, huw.symm, rfl⟩) (by simp) (by simp)
      (by simp) hR₁ hs₁ htr
  have hmem : ∀ t, f t ∈ st.link u v := fun t => hfr ▸ mem_range_self t
  obtain ⟨hf1', hev⟩ := Q.eventually_mem_arc hp hX hb w₀ hsingle hy hy' h hlink hf hfr hf0 hf1
  -- the link in the triangulation
  let α : unitInterval → L.stdRealization := fun t => e₀.symm ⟨p (f t), (hlink (hmem t)).1⟩
  have hαp : ∀ t, p (f t) = e₀ (α t) := fun t => by simp [α]
  have hα : Continuous fun t => (α t : ι → ℝ) := continuous_subtype_val.comp
    (e₀.symm.continuous.comp ((hp.isCoveringMap.continuous.comp hf).subtype_mk _))
  obtain ⟨s, hs, hαs⟩ := exists_edge_of_path hR2 hα (fun t => by
      obtain ⟨_, ⟨x, ⟨s, hs, hxs⟩, rfl⟩, hx⟩ :=
        hRrim.ge ⟨(hlink (hmem t)).1, hbdl _ (hmem t)⟩
      rw [e₀.injective (Subtype.ext (hx.trans (hαp t)))] at hxs
      exact ⟨s, hs, hxs⟩) fun t ht s hs i hi hαi => by
    have hv' : p (f t) ∈ m.vertices := by
      rw [hαp, show α t = L.vertex i from Subtype.ext
        (hαi.trans (AbstractSimplicialComplex.coe_vertex L i).symm)]
      exact hRv s hs i hi
    rcases st.link_vertices u v h htr ⟨hmem t, hv'⟩ with h' | h'
    · exact ht.1.ne' ((Set.ext_iff.1 hf0 t).1 h')
    · exact ht.2.ne ((Set.ext_iff.1 hf1 t).1 h')
  obtain ⟨i, j, k, hP, hij, harcy⟩ := hdir y
  have hinj : ∀ t, ∃ N ∈ 𝓝 t, InjOn α N := fun t => by
    obtain ⟨φ, hφ, hφe⟩ := hp.isCoveringMap.isLocalHomeomorph (f t)
    refine ⟨f ⁻¹' φ.source, hf.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hφ),
      fun a ha b hb hab => hfi (φ.injOn ha hb ?_)⟩
    rw [← congrFun hφe, ← congrFun hφe, hαp, hαp, hab]
  have hedge : s = {i, j} := by
    obtain ⟨N, hN, hNi⟩ := hinj 1
    obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds (inter_mem hN hev)
      ⟨0, zero_lt_one' unitInterval⟩
    obtain ⟨t, ht⟩ := nonempty_Ioo.2 hl
    obtain ⟨htN, htarc⟩ := hsub ⟨ht.1, ht.2.le⟩
    obtain ⟨h1N, -⟩ := hsub ⟨hl, le_rfl⟩
    by_contra hne
    have hone : ∀ t', f t' ∈ Q.arc y → ∃ o ∈ s, (α t' : ι → ℝ) = Pi.single o 1 ∧ o ∈ ({i, j} :
        Finset ι) := fun t' ht' => by
      have hxy := (harcy _ ht' (α t') (α 1) (hαp t') (hf1' ▸ hαp 1)).1
      obtain ⟨o, ho, e⟩ :=
        exists_eq_single_of_mem_closedFace_two (hR2 s hs) (hR2 _ hij) hne (hαs t') hxy
      refine ⟨o, ho, e, AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hxy ?_⟩
      rw [e, Pi.single_eq_same]
      exact one_ne_zero
    obtain ⟨o, ho, e, ho'⟩ := hone t htarc
    obtain ⟨o', ho₁, e', ho₁'⟩ := hone 1 (hf1' ▸ Q.pt_next_mem y)
    have hoo : o = o' := by
      by_contra hoo
      exact hne ((Finset.eq_of_subset_of_card_le (Finset.insert_subset ho
        (Finset.singleton_subset_iff.2 ho₁)) (by rw [hR2 s hs, Finset.card_pair hoo])).symm.trans
        (Finset.eq_of_subset_of_card_le (Finset.insert_subset ho'
          (Finset.singleton_subset_iff.2 ho₁')) (by rw [hR2 _ hij, Finset.card_pair hoo])))
    exact ht.2.ne (hNi htN h1N (Subtype.ext (by rw [e, e', hoo])))
  subst hedge
  have hij' : i ≠ j := fun e => by simpa [e] using hR2 _ hij
  have hcoord : ∀ {a b}, (α a : ι → ℝ) j = (α b : ι → ℝ) j → α a = α b := fun {a b} hab => by
    have hsum : ∀ c, (α c : ι → ℝ) i + (α c : ι → ℝ) j = 1 := fun c => by
      rw [← Finset.sum_pair hij', ← (hαs c).1.2]
      exact Finset.sum_subset (Finset.subset_univ _) fun o _ ho => (hαs c).2 o ho
    refine Subtype.ext (funext fun o => ?_)
    by_cases ho : o ∈ ({i, j} : Finset ι)
    · rcases Finset.mem_insert.1 ho with rfl | ho
      · linarith [hsum a, hsum b]
      · rw [Finset.mem_singleton.1 ho, hab]
    · rw [(hαs a).2 o ho, (hαs b).2 o ho]
  set φ : unitInterval → ℝ := fun t => (α t : ι → ℝ) j
  have hφc : Continuous φ := (continuous_apply j).comp hα
  have hφi : Function.Injective φ := injective_of_forall_injOn_nhds hφc fun t =>
    (hinj t).imp fun N hN => ⟨hN.1, fun a ha b hb hab => hN.2 ha hb (hcoord hab)⟩
  have hmono : StrictMono φ := by
    refine (hφc.strictMono_of_inj hφi).resolve_right fun hanti => ?_
    obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds hev ⟨0, zero_lt_one' unitInterval⟩
    obtain ⟨t, ht⟩ := nonempty_Ioo.2 hl
    exact (hanti ht.2).not_ge
      (harcy _ (hsub ⟨ht.1, ht.2.le⟩) (α t) (α 1) (hαp t) (hf1' ▸ hαp 1)).2
  -- the lifts
  have hfE : ∀ t, f t ∈ c.C.region hp w₀ E := fun t => .inr ⟨(hlink (hmem t)).1, by
    rw [(hlink (hmem t)).2]
    cases side
    exacts [.inr rfl, .inl rfl]⟩
  have hγE : ∀ t, γ t ∈ c.C.region hp w₀ E := fun t => by
    rcases (show (0 : unitInterval) ≤ t from unitInterval.nonneg').eq_or_lt with rfl | ht
    · exact hγ0 ▸ hfE midTime
    · exact .inl (hR₁E (hγR t ht).1)
  let H := c.splitting.regionHomeomorph hp w₀ c.isManifold hloc E
  let a : unitInterval → LiftedCut c.q p := fun t => (H.symm ⟨f t, hfE t⟩).1
  let g : unitInterval → LiftedCut c.q p := fun t => (H.symm ⟨γ t, hγE t⟩).1
  have hH : ∀ x, (H.symm x).1.1.2 = x.1 := fun x => congrArg Subtype.val (H.apply_symm_apply x)
  have hga : g 0 = a midTime := congrArg (fun x => (H.symm x).1) (Subtype.ext hγ0)
  have hbdγ : ∀ t, p (γ t) ∈ boundary 3 X := fun t => by
    rcases (show (0 : unitInterval) ≤ t from unitInterval.nonneg').eq_or_lt with rfl | ht
    · exact hγ0 ▸ hbdl _ (hmem _)
    · exact hbd₁ (hγR t ht).1
  have hres := hrule i j k hP d side α a g
    (continuous_subtype_val.comp (H.symm.continuous.comp (hf.subtype_mk _)))
    (continuous_subtype_val.comp (H.symm.continuous.comp (hγ.subtype_mk _))) hαs hmono
    (fun t => by rw [hH]; exact hαp t) (fun t => by rw [hH]; exact hlink (hmem t))
    (fun t => (H.symm ⟨f t, hfE t⟩).2) hga hij
    (fun t => c.splitting.boundary_eq.ge (.inl (.inl (show c.q (g t).1.1 ∈ boundary 3 X by
      rw [(g t).2, hH]; exact hbdγ t))))
    ⟨1, zero_lt_one' unitInterval, fun t ht _ => by
      rw [hH]
      exact fun hS => disjoint_left.1 hd₁ (hγR t ht).1 hS⟩
  simp only [a, g, hH] at hres
  rw [← (hτ.2.2.1 u v w h hvw huw.symm).1]
  have h0 := (hτ.1 u v w hcor).1
  have hres' : τ u v w = 1 ↔ side = false := hiff.trans hres
  cases side
  · exact hres'.2 rfl
  · rcases hx : τ u v w with _ | _ | _
    · exact absurd hx h0
    · rfl
    · exact absurd (hres'.1 hx) (by decide)

end LiftedRim

namespace Cut.Triangulation

variable [DecidableEq G] (T : c.Triangulation st.placeMarks)
  (S : LiftedSurface c.C st.deck T.K T.e) {Pos : Type} [Fintype Pos] {b : Pos → T.Vertex}
  {next : Equiv.Perm Pos} (hb : IsBoundary (smallFaces T.K) b next)
  (hrim : {x : T.K.stdRealization | ∃ y, (x : T.Vertex → ℝ) ∈ closedFace {b y, b (next y)}} =
    complexPart T.R)
  (hrv : ∀ a, T.K.vertex a ∈ complexPart T.R → ∃ y, b y = a)
  (hp : Canon.IsUniversalCover p) (hbd : IsClosed (boundary 3 X)) [T2Space X] [T2Space W]
  [LocallyPathConnectedSpace W] [LocallyCompactSpace W]

/-- **A boundary that goes forward along the edges of the rim gives the direction of the rim.** -/
theorem rim_follows {ι : Type} [Fintype ι] [DecidableEq ι] {L : AbstractSimplicialComplex ι}
    {e₀ : L.stdRealization ≃ₜ c.C.surface} {R : Set (Finset ι)} {P : ι → ι → ι → Prop}
    (h : T.K.stdRealization → L.stdRealization) (he : ∀ x, (T.e x : X) = e₀ (h x))
    (hfol : ∀ y, ∃ i j k, P i j k ∧ FollowsOn h T.R R (b y) (b (next y)) i j)
    (hedge : ∀ y, ({b y, b (next y)} : Finset T.Vertex) ∈ T.R) (y : G × Pos) :
    ∃ i j k, P i j k ∧ ({i, j} : Finset ι) ∈ R ∧
      ∀ z ∈ (T.liftedRim S hb hrim hrv hp hbd).arc y, ∀ x x' : L.stdRealization, p z = e₀ x →
        p ((T.liftedRim S hb hrim hrv hp hbd).pt
            ((T.liftedRim S hb hrim hrv hp hbd).next y)) = e₀ x' →
        (x : ι → ℝ) ∈ closedFace {i, j} ∧ (x : ι → ℝ) j ≤ (x' : ι → ℝ) j := by
  obtain ⟨i, j, k, hP, hfol'⟩ := hfol y.2
  obtain ⟨hij, hmon⟩ := hfol' (hedge y.2)
  refine ⟨i, j, k, hP, hij, fun z hz x x' hx hx' => ?_⟩
  obtain ⟨ξ, hξ, hzξ⟩ := S.exists_of_mem_rimArc hb hz
  obtain ⟨g, a⟩ := y
  have hv : ((T.K.vertex (b (next a))) : T.Vertex → ℝ) ∈ closedFace {b a, b (next a)} := by
    rw [AbstractSimplicialComplex.coe_vertex]
    exact AbstractSimplicialComplex.single_mem_closedFace (by simp)
  have e : x = h ξ := e₀.injective (Subtype.ext (hx.symm.trans (hzξ.trans (he ξ))))
  have hproj : ∀ u : G × T.Vertex, p (S.pointAt u) = T.e (T.K.vertex u.2) := fun u =>
    ((st.deck u.1).2 _).trans (S.proj_point _)
  have e' : x' = h (T.K.vertex (b (next a))) :=
    e₀.injective (Subtype.ext (hx'.symm.trans ((hproj _).trans (he _))))
  subst e e'
  obtain ⟨hξ', hlt⟩ := hmon ξ hξ
  refine ⟨hξ', ?_⟩
  have hle : (ξ : T.Vertex → ℝ) (b (next a)) ≤ 1 :=
    (Finset.single_le_sum (f := (ξ : T.Vertex → ℝ)) (fun o _ => hξ.1.1 o)
      (Finset.mem_univ _)).trans_eq hξ.1.2
  rcases hle.eq_or_lt with h1 | h1
  · refine le_of_eq (congrArg (fun q : L.stdRealization => (q : ι → ℝ) j) (congrArg h ?_))
    refine Subtype.ext ?_
    rw [AbstractSimplicialComplex.coe_vertex]
    funext o
    rcases eq_or_ne o (b (next a)) with rfl | ho
    · rw [h1, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne ho]
      refine le_antisymm ?_ (hξ.1.1 o)
      have hsum := Finset.sum_le_univ_sum_of_nonneg (s := {o, b (next a)})
        (f := (ξ : T.Vertex → ℝ)) hξ.1.1
      rw [Finset.sum_pair ho, hξ.1.2, h1] at hsum
      linarith
  · refine (hlt _ hv ?_).le
    rw [AbstractSimplicialComplex.coe_vertex, Pi.single_eq_same]
    exact h1

variable [CompactSpace X] [ConnectedSpace X] [CompactSpace X'] (w₀ : W)
  (hX : IsTopologicalManifold 3 X)
  (positive : (liftedRegion T S hb).Vert → (liftedRegion T S hb).Vert →
    (liftedRegion T S hb).Vert → Prop)
  (hpos : FinePattern.IsOrientation (liftedRegion T S hb).faces positive)
  (hpos_act : ∀ g {u v w}, positive u v w → positive ((liftedRegion T S hb).act g u)
    ((liftedRegion T S hb).act g v) ((liftedRegion T S hb).act g w))
  (ideal : Set (Sym2 (liftedRegion T S hb).Face)) (hsparse : IsSparse ideal)
  (hideal : ∀ g : G, ∀ e ∈ ideal, e.map ((liftedRegion T S hb).faceHom g) ∈ ideal)
  {τ : F → F → F → SignType} (hτ : IsCornerSign D st.sign τ)
  (hleft : IsLeftSign m p D st.place st.link τ)
  {ι : Type} [Fintype ι] [DecidableEq ι] {L : AbstractSimplicialComplex ι}
  (e₀ : L.stdRealization ≃ₜ c.C.surface) {R₀ : Set (Finset ι)} (hR2 : ∀ s ∈ R₀, s.card = 2)
  (hRrim : Subtype.val '' (e₀ '' complexPart R₀) = c.C.surface ∩ boundary 3 X)
  (hRv : ∀ s ∈ R₀, ∀ i ∈ s, (e₀ (L.vertex i) : X) ∈ m.vertices)
  {P : ι → ι → ι → Prop}
  (hrule : ∀ i j k, P i j k → ∀ (d : Canon.Piece (p w₀) c.C.surface) (side : Bool)
    (α : unitInterval → L.stdRealization) (a g : unitInterval → LiftedCut c.q p),
    Continuous a → Continuous g → (∀ t, (α t : ι → ℝ) ∈ closedFace {i, j}) →
    StrictMono (fun t => (α t : ι → ℝ) j) → (∀ t, p (a t).1.2 = (e₀ (α t) : X)) →
    (∀ t, (a t).1.2 ∈ hp.pieceSet w₀ d) →
    (∀ t, c.splitting.vertex hp w₀ c.isManifold (a t) =
      if side then c.C.minus d else c.C.plus d) →
    g 0 = a midTime → ({i, j} : Finset ι) ∈ R₀ → (∀ t, (g t).1.1 ∈ boundary 3 X') →
    (∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε → p (g t).1.2 ∉ c.C.surface) →
    ((fun t => p (a t).1.2, fun t => p (g t).1.2) ∈ m.left ↔ side = false))
  (hdir : ∀ y : G × Pos, ∃ i j k, P i j k ∧ ({i, j} : Finset ι) ∈ R₀ ∧
    ∀ z ∈ (T.liftedRim S hb hrim hrv hp hbd).arc y, ∀ x x' : L.stdRealization, p z = e₀ x →
      p ((T.liftedRim S hb hrim hrv hp hbd).pt
          ((T.liftedRim S hb hrim hrv hp hbd).next y)) = e₀ x' →
      (x : ι → ℝ) ∈ closedFace {i, j} ∧ (x : ι → ℝ) j ≤ (x' : ι → ℝ) j)

include hτ hleft hR2 hRrim hRv hrule hdir in
/-- **The tie at the rim**: a new face at a link in the rim is opposite to the parent triangle
beside it. -/
theorem exists_opposite_at_rim :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let R := T.cutRegion S hb hrim hrv hp hbd w₀ hX positive hpos hpos_act ideal hsparse hideal
    ∀ (k k' : (st.skeleton c hp w₀ hX).Kept) (n : R.New),
      R.newFaces.childAdj.Adj (.inl k) (.inl k') → R.newFaces.childAdj.Adj (.inl k) (.inr n) →
      R.newFaces.childAdj.Adj (.inl k') (.inr n) →
      ∃ j : (st.skeleton c hp w₀ hX).Kept, R.newFaces.childAdj.Adj (.inl k) (.inl j) ∧
        R.newFaces.childAdj.Adj (.inl k') (.inl j) ∧
        st.sign k.1.2 k'.1.2 j.1.2 = -R.childSign st.sign (.inl k) (.inl k') (.inr n) := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro R
  set Q := T.liftedRim S hb hrim hrv hp hbd
  have hsingle := T.sameCycle_of_piece_eq S hb hrim hrv hp hbd w₀ hX
  refine R.exists_opposite_of_changes hτ fun y u v hy hy' h => ?_
  exact Q.exists_signed_neighbours hp hX hbd w₀ hsingle (fun w hw => (c.rim_arc W p hp w hw).1)
    (Q.not_isCompact_line hp hX w₀ hsingle) hτ hleft e₀ hR2 hRrim hRv hrule hdir hy hy' h

end Cut.Triangulation

end Manifold3.Pattern

end
