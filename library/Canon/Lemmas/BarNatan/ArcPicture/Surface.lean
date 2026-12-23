/-
The regions into which strings cut a disc with holes.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Bridge
import Canon.Lemmas.BarNatan.ArcPicture.Strings
import Canon.Lemmas.PlanarSpace.ArcParts

/-!
# The regions into which strings cut a disc with holes

The regions are the components of the disc without the open holes and the strings.  Each point of
the boundary circles that is no end of a string lies beside one component of the open surface.

## Main results

* `Jordan.IsStrings.exists_isArc`: two points of the circles in one region are joined by an arc
  that otherwise runs in the open surface.
-/

open Set Metric Filter Topology

namespace Jordan

variable {κ ε : Type*} {g : Option κ → Circle → ℂ} {A : ε → Set ℂ} {a b : ε → Option κ × Circle}

/-- The rim, for `none`, and the closed holes. -/
def rimHole (g : Option κ → Circle → ℂ) (c : Option κ) : Set ℂ :=
  c.elim (range (g none)) fun i => cell (range (g (some i)))

/-- The points of the open disc off the closed holes and the strings. -/
def openStringSurface (g : Option κ → Circle → ℂ) (A : ε → Set ℂ) : Set ℂ :=
  inside (range (g none)) \ ((⋃ c, rimHole g c) ∪ ⋃ e, A e)

theorem range_subset_rimHole (g : Option κ → Circle → ℂ) (c : Option κ) :
    range (g c) ⊆ rimHole g c := by
  cases c
  exacts [Subset.rfl, subset_cell _]

theorem openStringSurface_subset : openStringSurface g A ⊆ stringSurface g A := by
  rintro z ⟨hz, hz'⟩
  refine ⟨inside_subset_cell _ hz, fun h => hz' (h.imp_left fun h => ?_)⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exact mem_iUnion.2 ⟨some i, inside_subset_cell _ hi⟩

/-- Every point of the surface is a point of the open surface or of a circle. -/
theorem mem_or_exists_place {p : ℂ} (hp : p ∈ stringSurface g A) :
    p ∈ openStringSurface g A ∨ ∃ x : Option κ × Circle, g x.1 x.2 = p := by
  by_cases hx : ∃ x : Option κ × Circle, g x.1 x.2 = p
  · exact Or.inr hx
  · obtain ⟨hp1, hp2⟩ := hp
    refine Or.inl ⟨hp1.resolve_right fun ⟨t, ht⟩ => hx ⟨(none, t), ht⟩, fun h' => hp2 ?_⟩
    refine h'.imp_left fun h' => ?_
    obtain ⟨_ | i, hi⟩ := mem_iUnion.1 h'
    · obtain ⟨t, ht⟩ := hi
      exact absurd ⟨(none, t), ht⟩ hx
    · exact mem_iUnion.2 ⟨i, hi.resolve_right fun ⟨t, ht⟩ => hx ⟨(some i, t), ht⟩⟩

namespace IsStrings

variable (h : IsStrings g A a b)

include h

theorem isJordanCurve (c : Option κ) : IsJordanCurve (range (g c)) :=
  ⟨g c, h.continuous c, h.injective c, rfl⟩

theorem isCompact_rimHole (c : Option κ) : IsCompact (rimHole g c) := by
  cases c
  exacts [isCompact_range (h.continuous _), (h.isJordanCurve _).isCompact_cell]

theorem isPreconnected_rimHole (c : Option κ) : IsPreconnected (rimHole g c) := by
  cases c with
  | none => exact isPreconnected_range (h.continuous _)
  | some i =>
    change IsPreconnected (cell _)
    rw [(h.isJordanCurve _).cell_eq_closure]
    exact (h.isJordanCurve _).isConnected_inside.isPreconnected.closure

theorem rimHole_some_subset (i : κ) : rimHole g (some i) ⊆ inside (range (g none)) :=
  h.cell_subset i

theorem disjoint_rimHole : Pairwise fun c d => Disjoint (rimHole g c) (rimHole g d) := by
  intro c d hcd
  have key : ∀ i, Disjoint (rimHole g none) (rimHole g (some i)) := fun i =>
    (disjoint_inside _).symm.mono_right (h.cell_subset i)
  cases c <;> cases d
  exacts [absurd rfl hcd, key _, (key _).symm, h.disjoint_cell fun e => hcd (congrArg some e)]

theorem eq_of_mem_rimHole {x : Option κ × Circle} {c : Option κ} (hx : g x.1 x.2 ∈ rimHole g c) :
    x.1 = c :=
  by_contra fun hne => disjoint_left.1 (h.disjoint_rimHole hne)
    (range_subset_rimHole g _ ⟨x.2, rfl⟩) hx

theorem eq_of_place_eq {x y : Option κ × Circle} (hxy : g x.1 x.2 = g y.1 y.2) : x = y := by
  have h1 := h.eq_of_mem_rimHole (hxy ▸ range_subset_rimHole g _ ⟨y.2, rfl⟩ : g x.1 x.2 ∈ _)
  obtain ⟨c, s⟩ := x
  obtain ⟨d, t⟩ := y
  obtain rfl : c = d := h1
  exact congrArg _ (h.injective c hxy)

theorem inner_subset (e : ε) :
    A e \ {g (a e).1 (a e).2, g (b e).1 (b e).2} ⊆
      inside (range (g none)) \ ⋃ c, rimHole g c := by
  intro z hz
  obtain ⟨h1, h2⟩ := h.inner e hz
  refine ⟨h1, fun h' => ?_⟩
  obtain ⟨_ | i, hi⟩ := mem_iUnion.1 h'
  exacts [h1.1 hi, h2 (mem_iUnion.2 ⟨i, hi⟩)]

/-- A string meets a hole or the rim in its ends alone. -/
theorem eq_or_of_mem_rimHole {e : ε} {c : Option κ} {z : ℂ} (hz : z ∈ A e) (hc : z ∈ rimHole g c) :
    z = g (a e).1 (a e).2 ∧ (a e).1 = c ∨ z = g (b e).1 (b e).2 ∧ (b e).1 = c := by
  by_cases hz' : z ∈ ({g (a e).1 (a e).2, g (b e).1 (b e).2} : Set ℂ)
  · rcases hz' with rfl | rfl
    exacts [Or.inl ⟨rfl, h.eq_of_mem_rimHole hc⟩, Or.inr ⟨rfl, h.eq_of_mem_rimHole hc⟩]
  · exact absurd (mem_iUnion.2 ⟨c, hc⟩) (h.inner_subset e ⟨hz, hz'⟩).2

theorem mem_stringSurface {x : Option κ × Circle} (hx : g x.1 x.2 ∉ ⋃ e, A e) :
    g x.1 x.2 ∈ stringSurface g A := by
  refine ⟨?_, fun h' => h'.elim (fun h' => ?_) hx⟩
  · obtain ⟨_ | i, t⟩ := x
    exacts [subset_cell _ ⟨t, rfl⟩,
      inside_subset_cell _ (h.cell_subset i (subset_cell _ ⟨t, rfl⟩))]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    obtain ⟨c, t⟩ := x
    obtain rfl : c = some i := h.eq_of_mem_rimHole (x := (c, t)) (c := some i)
      (inside_subset_cell _ hi)
    exact hi.1 ⟨t, rfl⟩

/-- The points of the circles on strings are the ends of the strings. -/
theorem place_mem_iff {x : Option κ × Circle} :
    g x.1 x.2 ∈ ⋃ e, A e ↔ ∃ e, a e = x ∨ b e = x := by
  constructor
  · intro h'
    obtain ⟨e, he⟩ := mem_iUnion.1 h'
    rcases h.eq_or_of_mem_rimHole he (range_subset_rimHole g x.1 ⟨x.2, rfl⟩) with ⟨h1, -⟩ | ⟨h1, -⟩
    exacts [⟨e, Or.inl (h.eq_of_place_eq h1).symm⟩, ⟨e, Or.inr (h.eq_of_place_eq h1).symm⟩]
  · rintro ⟨e, rfl | rfl⟩
    exacts [mem_iUnion.2 ⟨e, (h.isArc e).left_mem⟩, mem_iUnion.2 ⟨e, (h.isArc e).right_mem⟩]

variable [Finite ε]

theorem isCompact_iUnion_strings : IsCompact (⋃ e, A e) :=
  isCompact_iUnion fun e => (h.isArc e).isCompact

variable [Finite κ]

theorem isCompact_union : IsCompact ((⋃ c, rimHole g c) ∪ ⋃ e, A e) :=
  (isCompact_iUnion h.isCompact_rimHole).union h.isCompact_iUnion_strings

theorem isOpen_openStringSurface : IsOpen (openStringSurface g A) :=
  (h.isJordanCurve none).isOpen_inside.sdiff h.isCompact_union.isClosed

/-- On the free side of a circle, the open surface looks like one side of a Jordan curve. -/
theorem exists_side {x : Option κ × Circle} (hx : g x.1 x.2 ∉ ⋃ e, A e) :
    ∃ V : Set ℂ, openStringSurface g A ⊆ V ∧
      (∃ r > 0, V ∩ ball (g x.1 x.2) r ⊆ openStringSurface g A) ∧
      (∀ r > 0, ∃ δ > 0, ∀ u ∈ V ∩ ball (g x.1 x.2) δ, ∀ v ∈ V ∩ ball (g x.1 x.2) δ,
        v ∈ connectedComponentIn (V ∩ ball (g x.1 x.2) r) u) ∧
      ∀ r > 0, ∃ u ∈ V, ∃ L, IsArc L u (g x.1 x.2) ∧
        L ⊆ (V ∪ {g x.1 x.2}) ∩ ball (g x.1 x.2) r := by
  obtain ⟨c, t⟩ := x
  have hF : IsClosed ((⋃ d ∈ {d | d ≠ c}, rimHole g d) ∪ ⋃ e, A e) :=
    ((toFinite _).isClosed_biUnion fun d _ => (h.isCompact_rimHole d).isClosed).union
      h.isCompact_iUnion_strings.isClosed
  have hcF : g c t ∉ (⋃ d ∈ {d | d ≠ c}, rimHole g d) ∪ ⋃ e, A e := by
    rintro (h' | h')
    · obtain ⟨d, hd, hd'⟩ := mem_iUnion₂.1 h'
      exact hd (h.eq_of_mem_rimHole (x := (c, t)) hd').symm
    · exact hx h'
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl _ hcF
  have hmem : ∀ z ∈ ball (g c t) r, z ∉ rimHole g c → z ∉ (⋃ c, rimHole g c) ∪ ⋃ e, A e := by
    rintro z hz hzc (h' | h')
    · obtain ⟨d, hd⟩ := mem_iUnion.1 h'
      by_cases hdc : d = c
      · exact hzc (hdc ▸ hd)
      · exact hball hz (Or.inl (mem_iUnion₂.2 ⟨d, hdc, hd⟩))
    · exact hball hz (Or.inr h')
  cases c with
  | none =>
    exact ⟨inside (range (g none)), sdiff_subset,
      ⟨r, hr, fun z hz => ⟨hz.1, hmem z hz.2 fun h' => hz.1.1 h'⟩⟩,
      fun r hr => exists_forall_mem_connectedComponentIn_inside_inter_ball (h.continuous _)
        (h.injective _) ⟨t, rfl⟩ hr,
      fun r hr => exists_isArc_inside_of_mem_range (h.continuous _) (h.injective _) ⟨t, rfl⟩ hr⟩
  | some i =>
    obtain ⟨r', hr', hball'⟩ := Metric.isOpen_iff.1 (h.isJordanCurve none).isOpen_inside _
      (h.cell_subset i (subset_cell _ ⟨t, rfl⟩))
    refine ⟨outside (range (g (some i))), fun z hz => ?_, ⟨min r r', lt_min hr hr', fun z hz => ?_⟩,
      fun r hr => exists_forall_mem_connectedComponentIn_outside_inter_ball (h.continuous _)
        (h.injective _) ⟨t, rfl⟩ hr,
      fun r hr => exists_isArc_outside_of_mem_range (h.continuous _) (h.injective _) ⟨t, rfl⟩ hr⟩
    · have hz' : z ∉ cell (range (g (some i))) := fun h' =>
        hz.2 (Or.inl (mem_iUnion.2 ⟨some i, h'⟩))
      exact (mem_inside_or_mem_outside fun h' => hz' (subset_cell _ h')).resolve_left
        fun h' => hz' (inside_subset_cell _ h')
    · exact ⟨hball' (ball_subset_ball (min_le_right _ _) hz.2),
        hmem z (ball_subset_ball (min_le_left _ _) hz.2) fun h' =>
          disjoint_left.1 (disjoint_cell_outside _) h' hz.1⟩

/-- A free point of a circle is accessible from the open surface. -/
theorem exists_isArc_openStringSurface {x : Option κ × Circle} (hx : g x.1 x.2 ∉ ⋃ e, A e) {r : ℝ}
    (hr : 0 < r) :
    ∃ u ∈ openStringSurface g A, ∃ L, IsArc L u (g x.1 x.2) ∧
      L ⊆ (openStringSurface g A ∪ {g x.1 x.2}) ∩ ball (g x.1 x.2) r := by
  obtain ⟨V, -, ⟨s, hs, hV⟩, -, hacc⟩ := h.exists_side hx
  obtain ⟨u, hu, L, hL, hLs⟩ := hacc (min r s) (lt_min hr hs)
  have hball : ball (g x.1 x.2) (min r s) ⊆ ball (g x.1 x.2) s :=
    ball_subset_ball (min_le_right _ _)
  exact ⟨u, hV ⟨hu, hball (hLs hL.left_mem).2⟩, L, hL, fun z hz =>
    ⟨(hLs hz).1.imp_left fun h' => hV ⟨h', hball (hLs hz).2⟩,
      ball_subset_ball (min_le_left _ _) (hLs hz).2⟩⟩

theorem mem_closure_openStringSurface {x : Option κ × Circle} (hx : g x.1 x.2 ∉ ⋃ e, A e) :
    g x.1 x.2 ∈ closure (openStringSurface g A) := by
  refine Metric.mem_closure_iff.2 fun r hr => ?_
  obtain ⟨u, hu, L, hL, hLs⟩ := h.exists_isArc_openStringSurface hx hr
  exact ⟨u, hu, by rw [dist_comm]; exact (hLs hL.left_mem).2⟩

/-- The open surface is locally connected at the points of the surface. -/
theorem exists_isPreconnected_mem_nhdsWithin {p : ℂ} (hp : p ∈ stringSurface g A) :
    ∃ W, IsPreconnected W ∧ W ⊆ openStringSurface g A ∧ W ∈ 𝓝[openStringSurface g A] p := by
  rcases mem_or_exists_place hp with hp' | ⟨x, rfl⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 h.isOpen_openStringSurface _ hp'
    exact ⟨ball p r, (convex_ball _ _).isPreconnected, hball,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)⟩
  · have hx : g x.1 x.2 ∉ ⋃ e, A e := fun h' => hp.2 (Or.inr h')
    obtain ⟨V, hUV, ⟨r, hr, hV⟩, hloc, hacc⟩ := h.exists_side hx
    obtain ⟨δ, hδ, hδr⟩ := hloc r hr
    obtain ⟨u, hu, L, hL, hLs⟩ := hacc δ hδ
    refine ⟨connectedComponentIn (V ∩ ball (g x.1 x.2) r) u, isPreconnected_connectedComponentIn,
      (connectedComponentIn_subset _ _).trans hV, mem_nhdsWithin.2 ⟨ball (g x.1 x.2) δ, isOpen_ball,
        mem_ball_self hδ, fun v hv => hδr u ⟨hu, (hLs hL.left_mem).2⟩ v ⟨hUV hv.2, hv.1⟩⟩⟩

theorem stringSurface_subset_closure : stringSurface g A ⊆ closure (openStringSurface g A) := by
  intro p hp
  rcases mem_or_exists_place hp with hp' | ⟨x, rfl⟩
  · exact subset_closure hp'
  · exact h.mem_closure_openStringSurface fun h' => hp.2 (Or.inr h')

/-- Two points of the open surface in one component of the surface are in one component of the open
surface. -/
theorem mem_connectedComponentIn_openStringSurface {z w : ℂ} (hz : z ∈ openStringSurface g A)
    (hw : w ∈ openStringSurface g A) (hzw : w ∈ connectedComponentIn (stringSurface g A) z) :
    w ∈ connectedComponentIn (openStringSurface g A) z :=
  mem_connectedComponentIn_of_forall_exists h.stringSurface_subset_closure
    (fun _ hp => h.exists_isPreconnected_mem_nhdsWithin hp) hz hw hzw

/-- A free point of a circle lies beside a component of the open surface, from which it is
accessible. -/
theorem exists_mem_connectedComponentIn {x : Option κ × Circle} (hx : g x.1 x.2 ∉ ⋃ e, A e) :
    ∃ u ∈ openStringSurface g A, u ∈ connectedComponentIn (stringSurface g A) (g x.1 x.2) ∧
      ∃ L, IsArc L u (g x.1 x.2) ∧
        L ⊆ connectedComponentIn (openStringSurface g A) u ∪ {g x.1 x.2} := by
  obtain ⟨u, hu, L, hL, hLs⟩ := h.exists_isArc_openStringSurface hx one_pos
  refine ⟨u, hu, hL.isPreconnected.subset_connectedComponentIn hL.right_mem (fun z hz => ?_)
    hL.left_mem, L, hL, fun z hz => ?_⟩
  · rcases (hLs hz).1 with h' | rfl
    exacts [openStringSurface_subset h', h.mem_stringSurface hx]
  · by_cases hzx : z = g x.1 x.2
    · exact Or.inr hzx
    · exact Or.inl (hL.isPreconnected_sdiff_singleton.subset_connectedComponentIn
        ⟨hL.left_mem, hL.ne⟩ (fun w hw => (hLs hw.1).1.resolve_right hw.2) ⟨hz, hzx⟩)

/-- Two free points of the circles in one region are joined by an arc that otherwise runs in the
open surface. -/
theorem exists_isArc {x y : Option κ × Circle} (hxy : x ≠ y) (hx : g x.1 x.2 ∉ ⋃ e, A e)
    (hy : g y.1 y.2 ∉ ⋃ e, A e)
    (hreg : g y.1 y.2 ∈ connectedComponentIn (stringSurface g A) (g x.1 x.2)) :
    ∃ L, IsArc L (g x.1 x.2) (g y.1 y.2) ∧
      L ⊆ openStringSurface g A ∪ {g x.1 x.2, g y.1 y.2} := by
  obtain ⟨u, hu, hux, L, hL, hLs⟩ := h.exists_mem_connectedComponentIn hx
  obtain ⟨v, hv, hvy, M, hM, hMs⟩ := h.exists_mem_connectedComponentIn hy
  have huv : v ∈ connectedComponentIn (openStringSurface g A) u := by
    refine h.mem_connectedComponentIn_openStringSurface hu hv ?_
    rwa [← connectedComponentIn_eq hux, connectedComponentIn_eq hreg]
  rw [← connectedComponentIn_eq huv] at hMs
  obtain ⟨N, hN, hNs⟩ := exists_isArc_subset_union_pair
    h.isOpen_openStringSurface.connectedComponentIn isPreconnected_connectedComponentIn
    (fun e => hxy (h.eq_of_place_eq e)) (fun h' => (connectedComponentIn_subset _ _ h').2
      (Or.inl (mem_iUnion.2 ⟨x.1, range_subset_rimHole g _ ⟨x.2, rfl⟩⟩)))
    ⟨u, mem_connectedComponentIn hu, L, hL, hLs⟩ ⟨v, huv, M, hM, hMs⟩
  exact ⟨N, hN, hNs.trans (union_subset_union_left _ (connectedComponentIn_subset _ _))⟩

end IsStrings

end Jordan
