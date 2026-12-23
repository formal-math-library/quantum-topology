/-
The left sides of a child at the links of kept faces.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildCrossed
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildLink
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.Placing
import Canon.Lemmas.Manifold3.Pattern.CutRegionSign

/-!
# Left sides at kept links

A link of two kept faces that is traced in a child runs off the surface, so it is traced in the
parent.  Off the copies of the surface the left sides are pulled back, so beside such a link a
parent cell that lifts to the child has its region on the left exactly when the sign of the parent
says so.  A parent region at such a link is neither crossed nor in a cusp, so every cell of the
child there is a parent cell lifted whole.

## Main results

* `Manifold3.Pattern.Cut.disjoint_link_of_child_traces`: a link traced in the child is off the
  surface and traced in the parent.
* `Manifold3.Pattern.Cut.exists_child_left_of_cell`: the left side in the child.
* `Manifold3.Pattern.Cut.exists_parent_cell_of_link`: the cells of the child at such a link.
* `Manifold3.Pattern.Cut.exists_child_left_of_kept`: the left clause at their corners.
* `Manifold3.Pattern.CutRegion.IsCellular.cornerSign_of_kept`: the sign of the children there.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold

namespace Manifold3.Pattern

/-- Two different faces of a cell next to a third are adjacent or a fourth face of the cell closes
a square. -/
theorem IsCell.adj_or_isSquare {F : Type} {D : SimpleGraph F} {s : Set F} (hs : IsCell D s)
    {u a b : F}
    (hu : u ∈ s) (ha : a ∈ s) (hb : b ∈ s) (hua : D.Adj u a) (hub : D.Adj u b) (hab : a ≠ b) :
    D.Adj a b ∨ ∃ c ∈ s, IsSquare D a u b c := by
  rcases hs with ⟨p, q, r, hpq, hqr, hrp, rfl⟩ | ⟨p, q, r, t, hsq, rfl⟩
  · left
    simp only [mem_insert_iff, mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hab
      | assumption
      | (apply SimpleGraph.Adj.symm; assumption)
  · right
    have key : ∀ {p q r t : F}, IsSquare D p q r t → u = q →
        (a = p ∨ a = q ∨ a = r ∨ a = t) → (b = p ∨ b = q ∨ b = r ∨ b = t) →
        ∃ c, c = t ∧ IsSquare D a u b c := by
      rintro p q r t ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ rfl ha' hb'
      have ha'' : a = p ∨ a = r := by
        rcases ha' with h' | rfl | h' | rfl
        exacts [.inl h', absurd hua D.irrefl, .inr h', absurd hua h₈]
      have hb'' : b = p ∨ b = r := by
        rcases hb' with h' | rfl | h' | rfl
        exacts [.inl h', absurd hub D.irrefl, .inr h', absurd hub h₈]
      rcases ha'' with rfl | rfl <;> rcases hb'' with rfl | rfl
      exacts [absurd rfl hab, ⟨t, rfl, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩,
        ⟨t, rfl, h₂.symm, h₁.symm, h₄.symm, h₃.symm, h₅.symm, h₆, fun h => h₇ h.symm, h₈⟩,
        absurd rfl hab]
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hsq
    have h₇' : ¬ D.Adj r p := fun h => h₇ h.symm
    have h₈' : ¬ D.Adj t q := fun h => h₈ h.symm
    simp only [mem_insert_iff, mem_singleton_iff] at hu ha hb
    rcases hu with rfl | rfl | rfl | rfl
    · obtain ⟨_, rfl, hc⟩ := key ⟨h₄, h₁, h₂, h₃, h₆.symm, h₅, h₈', h₇⟩ rfl (by tauto) (by tauto)
      exact ⟨_, by simp, hc⟩
    · obtain ⟨_, rfl, hc⟩ := key ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ rfl (by tauto) (by tauto)
      exact ⟨_, by simp, hc⟩
    · obtain ⟨_, rfl, hc⟩ := key ⟨h₂, h₃, h₄, h₁, h₆, h₅.symm, h₈, h₇'⟩ rfl (by tauto) (by tauto)
      exact ⟨_, by simp, hc⟩
    · obtain ⟨_, rfl, hc⟩ := key ⟨h₃, h₄, h₁, h₂, h₅.symm, h₆.symm, h₇', h₈'⟩ rfl
        (by tauto) (by tauto)
      exact ⟨_, by simp, hc⟩

namespace Cut

variable {X W X' : Type} [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace X']
  {p : W → X} {m : Marking X} {m' : Marking X'} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F} [T2Space X] [CompactSpace X'] [LocallyPathConnectedSpace W]
  [PathConnectedSpace X] [LocallyPathConnectedSpace X] (c : Cut m m') (st : Stage m p G D)
  (hp : Canon.IsUniversalCover p) (w₀ : W) (hX : IsTopologicalManifold 3 X)
  {v : Canon.Piece (p w₀) c.C.surfaceᶜ} {u u' : F} (h : D.Adj u u')
  (hu : v ∈ c.C.vertexSet hp w₀ (st.place u)) (hu' : v ∈ c.C.vertexSet hp w₀ (st.place u'))
  (htr : {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.link u u'} ⊆ {y | y.1.1.1 ∈ m'.traces})

include hX h hu hu' htr in
/-- **A link traced in the child runs off the surface and is traced in the parent.** -/
theorem disjoint_link_of_child_traces :
    Disjoint (st.link u u' \ (st.place u ∪ st.place u')) (p ⁻¹' c.C.surface) ∧
      st.link u u' ⊆ p ⁻¹' m.traces := by
  have hb : IsClosed (boundary 3 X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  have hloc := IsSplitting.exists_nhds_loops_null hX
  set e := c.splitting.regionHomeomorph hp w₀ c.isManifold hloc v
  have hlift : ∀ {z}, z ∈ st.link u u' →
      ∃ y : c.LiftedPiece hp w₀ v, y.1.1.2 = z ∧ y.1.1.1 ∈ m'.traces := fun {z} hz => by
    have hzv := st.link_subset_region st.sides_traces c hp hb w₀ hloc h hu hu' hz
    have hy : (e.symm ⟨z, hzv⟩).1.1.2 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzv⟩)
    exact ⟨e.symm ⟨z, hzv⟩, hy, htr (show _ ∈ st.link u u' from hy.symm ▸ hz)⟩
  have htr₀ : st.link u u' ⊆ p ⁻¹' m.traces := fun z hz => by
    obtain ⟨y, rfl, hyt⟩ := hlift hz
    show p y.1.1.2 ∈ m.traces
    rw [← y.1.2]
    exact c.mem_traces_of_patterned hb (y.1.2.symm ▸ st.link_subset u u' h hz) hyt
  refine ⟨(st.link_side c hp hb h).resolve_left fun hS => ?_, htr₀⟩
  obtain ⟨z, hz, hzn⟩ := st.link_diff_nonempty h
  obtain ⟨y, rfl, hyt⟩ := hlift hz
  exact hzn (c.child_link_inter_traces hb st.sides_traces hp w₀ st h hS htr₀ ⟨hz, hyt⟩)

variable {b : F} {s : Set F} {r : Set W}

include hX h hu hu' htr in
/-- **The left side in a child beside a kept link**: where a parent cell lifts to the child, the
parent sign says whether its region is left of the link there. -/
theorem exists_child_left_of_cell {τ : F → F → F → SignType}
    (hτ : IsLeftSign m p D st.place st.link τ) (hc : IsCorner D u u' b) (hs : IsCell D s)
    (hus : u ∈ s) (hu's : u' ∈ s) (hbs : b ∈ s) (hr : r ∈ regions p D st.place st.link)
    (hcell : IsCellRegion D st.place st.link s r) (hrv : r ⊆ c.C.region hp w₀ v) :
    ∃ g γ : unitInterval → c.LiftedPiece hp w₀ v, Continuous g ∧ Function.Injective g ∧
      range g = {y | y.1.1.2 ∈ st.link u u'} ∧ g ⁻¹' {y | y.1.1.2 ∈ st.place u} = {0} ∧
      g ⁻¹' {y | y.1.1.2 ∈ st.place u'} = {1} ∧ Continuous γ ∧ γ 0 = g midTime ∧
      (∀ t, 0 < t → γ t ∈ {y | y.1.1.2 ∈ r} \
        (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) ⁻¹' m'.traces) ∧
      (τ u u' b = 1 ↔ (fun t => (g t).1.1.1, fun t => (γ t).1.1.1) ∈ m'.left) := by
  have hb : IsClosed (boundary 3 X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  have hloc := IsSplitting.exists_nhds_loops_null hX
  obtain ⟨hoff, htr₀⟩ := c.disjoint_link_of_child_traces st hp w₀ hX h hu hu' htr
  obtain ⟨f, δ, hf, hfi, hfr, hf0, hf1, hδ, hδ0, hδr, hiff⟩ :=
    hτ u u' b s r hc hs hus hu's hbs hr hcell htr₀
  set e := c.splitting.regionHomeomorph hp w₀ c.isManifold hloc v
  have hsym : ∀ z (hz : z ∈ c.C.region hp w₀ v), (e.symm ⟨z, hz⟩).1.1.2 = z :=
    fun z hz => congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
  have hfv : ∀ t, f t ∈ c.C.region hp w₀ v := fun t =>
    st.link_subset_region st.sides_traces c hp hb w₀ hloc h hu hu' (hfr ▸ mem_range_self t)
  have hδv : ∀ t, δ t ∈ c.C.region hp w₀ v := fun t => by
    rcases (show (0 : unitInterval) ≤ t from bot_le).eq_or_lt with rfl | ht
    · exact hδ0 ▸ hfv midTime
    · exact hrv (hδr t ht).1
  have hbd : ∀ {z}, z ∈ r → p z ∈ boundary 3 X := fun hz => by
    obtain ⟨z₀, -, rfl⟩ := hr
    exact (connectedComponentIn_subset _ _ hz).1
  have hmid : p (f midTime) ∉ c.C.surface := fun hS => by
    refine hoff.notMem_of_mem_left (⟨hfr ▸ mem_range_self midTime, fun hn => ?_⟩ :
      f midTime ∈ st.link u u' \ (st.place u ∪ st.place u')) hS
    rcases hn with hn | hn
    · have h₀ := congrArg Subtype.val ((Set.ext_iff.1 hf0 midTime).1 hn)
      norm_num [midTime] at h₀
    · have h₁ := congrArg Subtype.val ((Set.ext_iff.1 hf1 midTime).1 hn)
      norm_num [midTime] at h₁
  let g : unitInterval → c.LiftedPiece hp w₀ v := fun t => e.symm ⟨f t, hfv t⟩
  let γ : unitInterval → c.LiftedPiece hp w₀ v := fun t => e.symm ⟨δ t, hδv t⟩
  have hg : ∀ t, (g t).1.1.2 = f t := fun t => hsym _ _
  have hγ : ∀ t, (γ t).1.1.2 = δ t := fun t => hsym _ _
  have hq : ∀ y : c.LiftedPiece hp w₀ v, c.q y.1.1.1 = p y.1.1.2 := fun y => y.1.2
  have hgc : Continuous g := e.symm.continuous.comp (hf.subtype_mk hfv)
  have hγc : Continuous γ := e.symm.continuous.comp (hδ.subtype_mk hδv)
  have hfst : Continuous fun y : c.LiftedPiece hp w₀ v => y.1.1.1 := by fun_prop
  refine ⟨g, γ, hgc, fun t t' ht => hfi ?_, ?_, ?_, ?_, hγc, ?_, fun t ht => ⟨?_, ?_⟩,
    hiff.trans ?_⟩
  · rw [← hg t, ← hg t', ht]
  · ext y
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨t, rfl⟩
      show (g t).1.1.2 ∈ st.link u u'
      rw [hg, ← hfr]
      exact mem_range_self t
    · obtain ⟨t, ht⟩ : y.1.1.2 ∈ range f := hfr.symm ▸ hy
      refine ⟨t, ?_⟩
      show e.symm ⟨f t, hfv t⟩ = y
      exact (e.symm_apply_eq).2 (Subtype.ext ht)
  · ext t
    rw [mem_preimage, mem_ofPred_eq, hg, ← hf0, mem_preimage]
  · ext t
    rw [mem_preimage, mem_ofPred_eq, hg, ← hf1, mem_preimage]
  · show e.symm _ = e.symm _
    simp only [hδ0]
  · show (γ t).1.1.2 ∈ r
    exact (hγ t).symm ▸ (hδr t ht).1
  · intro hmem
    have := c.traces_subset hmem
    rw [mem_preimage, hq, hγ] at this
    exact (hδr t ht).2 (this.elim id fun hS => c.rim_subset ⟨hS, hbd (hδr t ht).1⟩)
  · have hmidAB : (g midTime).1.1.1 ∉ c.A ∪ c.B := fun hAB => by
      rw [← c.splitting.preimage_eq, mem_preimage, hq, hg] at hAB
      exact hmid hAB
    have hγb : range (fun t => (γ t).1.1.1) ⊆ boundary 3 X' := by
      rintro _ ⟨t, rfl⟩
      show (γ t).1.1.1 ∈ boundary 3 X'
      rw [c.splitting.boundary_eq]
      refine .inl (.inl ?_)
      rw [mem_preimage, hq, hγ]
      rcases (show (0 : unitInterval) ≤ t from bot_le).eq_or_lt with rfl | ht
      · exact closure_minimal sdiff_subset hb
          (hδ0 ▸ st.link_subset u u' h (hfr ▸ mem_range_self midTime))
      · exact hbd (hδr t ht).1
    refine Iff.trans ?_ (c.left_eq (fun t => (g t).1.1.1) (fun t => (γ t).1.1.1)
      (hfst.comp hgc) (hfst.comp hγc) hmidAB hγb).symm
    simp only [Function.comp_def, hq, hg, hγ]

variable {F' : Type} {D' : SimpleGraph F'} {place : F' → Set (c.LiftedPiece hp w₀ v)}
  {link : F' → F' → Set (c.LiftedPiece hp w₀ v)}
  (f : D.induce {u | v ∈ c.C.vertexSet hp w₀ (st.place u)} ↪g D')
  [T2Space W] [LocallyCompactSpace W] [LocallyConnectedSpace m.sides]
  (hf : ∀ k, place (f k) = {y | y.1.1.2 ∈ st.place k.1})
  (hl : ∀ k k', D.Adj k.1 k'.1 → link (f k) (f k') = {y | y.1.1.2 ∈ st.link k.1 k'.1})
  (hweb' : ∀ y ∈ web D' place link univ, p y.1.1.2 ∉ c.C.surface →
    y.1.1.2 ∈ web D st.place st.link univ)

include hX h hu hu' htr hf hl hweb' in
/-- **A region of a child at a traced kept link is a parent cell lifted whole.** -/
theorem exists_parent_cell_of_link {C : Set (c.LiftedPiece hp w₀ v)}
    (hC : C ∈ regions (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) D' place link)
    (hCl : {y : c.LiftedPiece hp w₀ v | y.1.1.2 ∈ st.link u u'} ⊆ closure C) :
    ∃ t r, IsCell D t ∧ r ∈ regions p D st.place st.link ∧
      IsCellRegion D st.place st.link t r ∧ u ∈ t ∧ u' ∈ t ∧ r ⊆ c.C.region hp w₀ v ∧
      C = {y | y.1.1.2 ∈ r} := by
  have hb : IsClosed (boundary 3 X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  have hloc := IsSplitting.exists_nhds_loops_null hX
  have hweb := c.preimage_web_univ_subset st hp w₀ hX f hf hl
  obtain ⟨hoff, htr₀⟩ := c.disjoint_link_of_child_traces st hp w₀ hX h hu hu' htr
  have := hX.isTopologicalManifold_boundary.locallyPathConnectedSpace
  have := (hp.isCoveringMap.restrictPreimage (boundary 3 X)).isLocalHomeomorph.locallyConnectedSpace
  obtain ⟨z, hzL⟩ := st.link_diff_nonempty h
  have hsides := c.isClosed_sides
  have hU : {y | (y ∈ web D st.place st.link univ ↔ y ∈ st.link u u') ∧ p y ∉ c.C.surface ∧
      y ∉ st.place u ∪ st.place u'} ∈ 𝓝 z := by
    refine Filter.inter_mem (st.eventually_mem_web_iff hp hsides h hzL) (Filter.inter_mem ?_ ?_)
    · exact (c.C.isCompact.isClosed.preimage hp.isCoveringMap.continuous).isOpen_compl.mem_nhds
        (hoff.notMem_of_mem_left hzL)
    · exact ((st.isClosed_place hp hsides u).union
        (st.isClosed_place hp hsides u')).isOpen_compl.mem_nhds hzL.2
  set U := {y | (y ∈ web D st.place st.link univ ↔ y ∈ st.link u u') ∧ p y ∉ c.C.surface ∧
    y ∉ st.place u ∪ st.place u'}
  have hzB : z ∈ p ⁻¹' boundary 3 X := closure_minimal sdiff_subset hb (st.link_subset u u' h hzL.1)
  let B := p ⁻¹' boundary 3 X
  let z₁ : B := ⟨z, hzB⟩
  have hU₁ : (Subtype.val ⁻¹' U : Set B) ∈ 𝓝 z₁ :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hU
  set N := connectedComponentIn (Subtype.val ⁻¹' U : Set B) z₁
  obtain ⟨M, hM, hMN⟩ := (mem_nhds_subtype B z₁ N).1 (connectedComponentIn_mem_nhds hU₁)
  -- a point of the region near the link
  set e := c.splitting.regionHomeomorph hp w₀ c.isManifold hloc v
  have hzv := st.link_subset_region st.sides_traces c hp hb w₀ hloc h hu hu' hzL.1
  have hez : (e.symm ⟨z, hzv⟩).1.1.2 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzv⟩)
  have hfst : Continuous fun y : c.LiftedPiece hp w₀ v => y.1.1.2 := by fun_prop
  obtain ⟨y, hyMU, hyC⟩ := mem_closure_iff_nhds.1
    (hCl (show _ ∈ st.link u u' from hez.symm ▸ hzL.1)) _
    (hfst.continuousAt.preimage_mem_nhds (by rw [hez]; exact Filter.inter_mem hM hU))
  obtain ⟨w, -, rfl⟩ := hC
  obtain ⟨hyB', hyW'⟩ := connectedComponentIn_subset _ _ hyC
  have hyS : p y.1.1.2 ∉ c.C.surface := hyMU.2.2.1
  have hyB : y.1.1.2 ∈ B := by
    rw [c.preimage_boundary hp w₀] at hyB'
    exact hyB'.resolve_right hyS
  have hyW : y.1.1.2 ∉ web D st.place st.link univ := fun hn => hyW' (hweb hn)
  set r := connectedComponentIn (p ⁻¹' boundary 3 X \ web D st.place st.link univ) y.1.1.2
  have hr : r ∈ regions p D st.place st.link := ⟨_, ⟨hyB, hyW⟩, rfl⟩
  have hyr : y.1.1.2 ∈ r := mem_connectedComponentIn ⟨hyB, hyW⟩
  -- its parent region reaches the link
  obtain ⟨z', hz'r, hz'U, hz'W⟩ :
      ∃ z', z' ∈ closure r ∧ z' ∈ U ∧ z' ∈ web D st.place st.link univ := by
    by_contra hno
    push Not at hno
    have hNU : ∀ n : B, n ∈ N → n.1 ∈ U := fun n hn =>
      connectedComponentIn_subset (Subtype.val ⁻¹' U : Set B) z₁ hn
    have : PreconnectedSpace N :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
    have hclopen : IsClopen {n : N | (n : B).1 ∈ r} := by
      refine ⟨isClosed_of_closure_subset fun n hn => ?_, isOpen_iff_mem_nhds.2 fun n hn => ?_⟩
      · have hn' : (n : B).1 ∈ closure r := map_mem_closure
          (f := fun k : N => (k : B).1)
          (continuous_subtype_val.comp continuous_subtype_val) hn fun _ hk => hk
        by_contra hnr
        exact hno _ hn' (hNU _ n.2) ((st.regions_frontier hp hX hr).2 ⟨hn', hnr⟩)
      · obtain ⟨O, hO, hOr⟩ := st.regions_nhds hp hsides hX hr hn
        have hweb₀ := (st.isClosed_web hp hsides).isOpen_compl.mem_nhds
          ((st.subset_of_mem_regions hr hn).2)
        filter_upwards [(continuous_subtype_val.comp continuous_subtype_val).continuousAt
          |>.preimage_mem_nhds (Filter.inter_mem hO hweb₀)] with k hk
        exact hOr ⟨hk.1, (k : B).2, hk.2⟩
    have huniv := hclopen.eq_univ ⟨⟨⟨y.1.1.2, hyB⟩, hMN hyMU.1⟩, hyr⟩
    have hz₁N : z₁ ∈ N := mem_of_mem_nhds (connectedComponentIn_mem_nhds hU₁)
    have hzr : z ∈ r := huniv.symm.subset (mem_univ (⟨z₁, hz₁N⟩ : N))
    exact (st.subset_of_mem_regions hr hzr).2 ((mem_of_mem_nhds hU).1.2 hzL.1)
  have hz'L : z' ∈ st.link u u' \ (st.place u ∪ st.place u') := ⟨hz'U.1.1 hz'W, hz'U.2.2⟩
  rcases st.region_cases r hr with ⟨t, ht, hcell⟩ | ⟨w', -, hnc, hrw⟩
  · have hnot : ∀ k, z' ∉ st.place k := fun k =>
      (st.disjoint_link_place u u' k h).notMem_of_mem_left hz'L
    have hut : u ∈ t ∧ u' ∈ t := by
      rcases hcell.frontier_subset ⟨hz'r, fun hn => (st.subset_of_mem_regions hr hn).2 hz'W⟩ with
        hw | hw
      · obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 hw
        exact absurd hk (hnot k)
      simp only [mem_iUnion] at hw
      obtain ⟨k, hk, k', hk', hkk', hzk⟩ := hw
      have he : s(k, k') = s(u, u') := by
        by_contra hne
        exact disjoint_left.1 (st.disjoint_link k k' u u' hkk' h hne)
          ⟨hzk, fun hn => hn.elim (hnot k) (hnot k')⟩ hz'L
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨hk, hk'⟩, ⟨hk', hk⟩]
    have hd : Disjoint r (p ⁻¹' c.C.surface) := disjoint_left.2 fun z₀ hz₀ hz₀S => by
      obtain ⟨a, b, x, x', hsq, rfl, -, hxoff, -⟩ :=
        c.exists_crossed_square st hp hr ht hcell hz₀ hz₀S
      have hon : ∀ k, k = x ∨ k = x' → k = u ∨ k = u' → False := fun k hk hku => by
        have hk₀ : (st.link u u' ∩ st.place k).Nonempty := by
          rcases hku with rfl | rfl
          · exact st.link_meets _ _ h
          · exact (st.link_comm _ u).symm ▸ st.link_meets _ _ h.symm
        obtain ⟨q, hq, hqk⟩ := hk₀
        exact hxoff.notMem_of_mem_left (hk.elim (fun e => .inl (e ▸ hqk))
          fun e => .inr (e ▸ hqk)) (htr₀ hq)
      obtain ⟨-, -, -, -, hab, -, hnab, -⟩ := hsq
      obtain ⟨h₁, h₂⟩ := hut
      simp only [mem_insert_iff, mem_singleton_iff] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl | rfl
      · rcases h₂ with rfl | rfl | rfl | rfl
        exacts [h.ne rfl, hon _ (.inl rfl) (.inr rfl), hnab h, hon _ (.inr rfl) (.inr rfl)]
      · exact hon _ (.inl rfl) (.inl rfl)
      · rcases h₂ with rfl | rfl | rfl | rfl
        exacts [hnab h.symm, hon _ (.inl rfl) (.inr rfl), h.ne rfl, hon _ (.inr rfl) (.inr rfl)]
      · exact hon _ (.inr rfl) (.inl rfl)
    have hyv := c.mem_pieceSet_of_notMem hp w₀ hX hyS
    obtain ⟨j, hj⟩ := c.C.exists_subset_pieceSet_compl hp w₀
      (isPreconnected_connectedComponentIn : IsPreconnected r) hd hyr
    obtain rfl : j = v := (hj hyr).2.symm.trans hyv.2
    refine ⟨t, r, ht, hr, hcell, hut.1, hut.2, fun q hq => .inl (hj hq), ?_⟩
    rw [connectedComponentIn_eq hyC]
    exact c.child_component_of_disjoint hp w₀ st hX hweb hweb' hr hd hyr
  · refine (hz'L.2 ?_).elim
    have hrP : r ⊆ connectedComponentIn (p ⁻¹' m.cusp) w' := hrw ▸ sdiff_subset
    have hz'P : z' ∈ connectedComponentIn (p ⁻¹' m.cusp) w' := closure_minimal hrP
      (Canon.TwoSidedLift.isClosed_connectedComponentIn_of_isClosed
        (c.isClosed_cusp.preimage hp.isCoveringMap.continuous) w') hz'r
    have hw' : w' ∈ p ⁻¹' m.cusp := by
      by_contra hw'
      rw [connectedComponentIn_eq_empty hw'] at hz'P
      exact hz'P
    have hside := c.cusp_sides W p hp w' hw' hnc ⟨hz'P, st.link_subset u u' h hz'L.1⟩
    exact st.link_vertices u u' h htr₀ ⟨hz'L.1, st.sides_traces ⟨hside, htr₀ hz'L.1⟩⟩

variable (hmem : ∀ (k : F') (s : Set F'), ∀ y ∈ place k, y ∈ web D' place link s → k ∈ s)

include hX h htr hf hl hweb' hmem in
/-- **The left clause at the kept corners of a child**: at a traced link of kept faces the third
face of a corner is kept, and the parent sign of the corner says whether the region is left. -/
theorem exists_child_left_of_kept {τ : F → F → F → SignType}
    (hτ : IsLeftSign m p D st.place st.link τ) {b : F'} {s : Set F'}
    {C : Set (c.LiftedPiece hp w₀ v)} (hc : IsCorner D' (f ⟨u, hu⟩) (f ⟨u', hu'⟩) b)
    (hus : f ⟨u, hu⟩ ∈ s) (hu's : f ⟨u', hu'⟩ ∈ s) (hbs : b ∈ s)
    (hC : C ∈ regions (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) D' place link)
    (hcell : IsCellRegion D' place link s C) :
    ∃ (b₀ : F) (hb₀ : v ∈ c.C.vertexSet hp w₀ (st.place b₀)), f ⟨b₀, hb₀⟩ = b ∧
      (D.Adj u' b₀ ∨ ∃ x, v ∈ c.C.vertexSet hp w₀ (st.place x) ∧ IsSquare D u' u b₀ x) ∧
      ∃ g γ : unitInterval → c.LiftedPiece hp w₀ v, Continuous g ∧ Function.Injective g ∧
        range g = link (f ⟨u, hu⟩) (f ⟨u', hu'⟩) ∧ g ⁻¹' place (f ⟨u, hu⟩) = {0} ∧
        g ⁻¹' place (f ⟨u', hu'⟩) = {1} ∧ Continuous γ ∧ γ 0 = g midTime ∧
        (∀ t, 0 < t → γ t ∈ C \ (fun y : c.LiftedPiece hp w₀ v => y.1.1.1) ⁻¹' m'.traces) ∧
        (τ u u' b₀ = 1 ↔ (fun t => (g t).1.1.1, fun t => (γ t).1.1.1) ∈ m'.left) := by
  have hadj : D'.Adj (f ⟨u, hu⟩) (f ⟨u', hu'⟩) := f.map_adj_iff.2 h
  have hlink := hl ⟨u, hu⟩ ⟨u', hu'⟩ h
  obtain ⟨t, r, ht, hr, hcellr, hut, hu't, hrv, hCr⟩ := c.exists_parent_cell_of_link st hp w₀ hX h
    hu hu' htr f hf hl hweb' hC (hlink ▸ hcell.link_subset _ hus _ hu's hadj)
  obtain ⟨htv, -, hcell'⟩ := c.child_isCellRegion_of_disjoint hp w₀ st hX f hf hl ht hcellr hrv
  rw [← hCr] at hcell'
  have hts : ∀ k ∈ s, k ∈ f '' (Subtype.val ⁻¹' t) := fun k hk => by
    obtain ⟨q, hq, hqk⟩ := hcell.meets_place k hk
    refine hmem k _ q hqk (hcell'.frontier_subset ⟨hq, fun hqC => ?_⟩)
    obtain ⟨w, -, rfl⟩ := hC
    exact (connectedComponentIn_subset _ _ hqC).2 (.inl (mem_iUnion₂.2 ⟨k, mem_univ k, hqk⟩))
  obtain ⟨⟨b₀, hb₀⟩, hbt, rfl⟩ := hts b hbs
  have hne : u' ≠ b₀ := by
    rintro rfl
    rcases hc.2.2 with h' | ⟨_, h'⟩
    exacts [h'.ne rfl, h'.2.2.2.2.1 rfl]
  have hadj₀ : D.Adj u b₀ := f.map_adj_iff.1 hc.2.1
  have hclose := ht.adj_or_isSquare hut hu't hbt h hadj₀ hne
  have hcor : IsCorner D u u' b₀ := ⟨h, hadj₀, hclose.imp_right fun ⟨x, _, hx⟩ => ⟨x, hx⟩⟩
  obtain ⟨g, γ, hg, hgi, hgr, hg0, hg1, hγ, hγ0, hγr, hiff⟩ := c.exists_child_left_of_cell st hp
    w₀ hX h hu hu' htr hτ hcor ht hut hu't hbt hr hcellr hrv
  exact ⟨b₀, hb₀, rfl, hclose.imp_right fun ⟨x, hxt, hx⟩ => ⟨x, htv x hxt, hx⟩, g, γ,
    hg, hgi, hgr.trans hlink.symm, (hf _).symm ▸ hg0,
    (hf _).symm ▸ hg1, hγ, hγ0, hCr.symm ▸ hγr, hiff⟩

end Cut

/-- The sign of the children at a corner of three kept faces of one vertex is that of the parent. -/
theorem CutRegion.IsCellular.cornerSign_of_kept {G F V L : Type} [Group G] [MulAction G F]
    {D : SimpleGraph F} [MulAction G V] [MulAction G L] {σ : Skeleton G D V} {S : CutRegion σ L}
    (hS : S.IsCellular) {τ s : F → F → F → SignType} (hτ : IsCornerSign D s τ)
    {k a b : σ.Kept} (ha : k.1.1 = a.1.1) (hb : k.1.1 = b.1.1) (hka : D.Adj k.1.2 a.1.2)
    (hkb : D.Adj k.1.2 b.1.2)
    (h : D.Adj a.1.2 b.1.2 ∨ ∃ x : σ.Kept, x.1.1 = k.1.1 ∧
      IsSquare D a.1.2 k.1.2 b.1.2 x.1.2) :
    S.cornerSign τ s (.inl k) (.inl a) (.inl b) = τ k.1.2 a.1.2 b.1.2 := by
  have adj : ∀ {i j : σ.Kept}, i.1.1 = j.1.1 → D.Adj i.1.2 j.1.2 →
      S.newFaces.childAdj.Adj (.inl i) (.inl j) := fun hv hd =>
    S.newFaces.childAdj_inl_inl.2 ⟨hv, hd⟩
  rcases h with hab | ⟨x, hx, hsq⟩
  · rw [S.cornerSign_of_adj τ s (adj (ha.symm.trans hb) hab)]
    exact (hτ.2.2.1 _ _ _ hka hab hkb.symm).1.symm
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hsq
    have hq : IsSquare S.newFaces.childAdj (.inl k) (.inl a) (.inl x) (.inl b) :=
      ⟨adj ha hka, adj (ha.symm.trans hx.symm) h₄.symm, adj (hx.trans hb) h₃.symm,
        adj hb.symm hkb.symm,
        fun e => h₆ (congrArg (fun i : σ.Kept => i.1.2) (Sum.inl_injective e)),
        fun e => h₅ (congrArg (fun i : σ.Kept => i.1.2) (Sum.inl_injective e)),
        fun e => h₈ (S.newFaces.childAdj_inl_inl.1 e).2,
        fun e => h₇ (S.newFaces.childAdj_inl_inl.1 e).2⟩
    rw [hS.cornerSign_of_square τ s hq]
    rfl

end Manifold3.Pattern

end
