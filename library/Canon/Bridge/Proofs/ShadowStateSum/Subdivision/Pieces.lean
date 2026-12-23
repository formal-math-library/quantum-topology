/-
The pieces of an edge in a refinement.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Subdivision.Carriers
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Contraction.FrameIndependence

/-!
# The pieces of an edge

A refinement cuts an edge into a row of edges, its pieces.  A point of the row other than the last
has one successor.  So the singular graph of a refinement is that of the complex with its edges cut:
a vertex of the complex keeps its branches and a new vertex on a singular edge has two.

## Main definitions

* `Geometry.SimplicialComplex.IsPiece`: an edge of one complex along an edge of another.
* `Geometry.SimplicialComplex.nextPoint`: the successor of a point on an edge.

## Main results

* `Geometry.SimplicialComplex.IsSurfaceRefinement.existsUnique_piece`
* `Geometry.SimplicialComplex.IsSurfaceRefinement.branches_vertex`
* `Geometry.SimplicialComplex.IsSurfaceRefinement.branches_inner`
-/

open Set Filter Topology Canon HandleCalculus.Shadow

noncomputable section

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T' T : SimplicialComplex ℝ E}

/-- The edge `x y` of `T'` lies on the edge `u v` of `T`, `x` on the side of `u`. -/
structure IsPiece (T' T : SimplicialComplex ℝ E) (x y u v : E) : Prop where
  mem_faces : ({x, y} : Finset E) ∈ T'.faces
  edge_mem : ({u, v} : Finset E) ∈ T.faces
  left_mem : x ∈ convexHull ℝ ({u, v} : Set E)
  right_mem : y ∈ convexHull ℝ ({u, v} : Set E)
  lt : bary T v x < bary T v y

section Edge

variable {u v x y : E} (he : ({u, v} : Finset E) ∈ T.faces)

include he

/-- The coordinates on an edge. -/
theorem bary_edge (huv : u ≠ v) (hx : x ∈ convexHull ℝ ({u, v} : Set E)) :
    0 ≤ bary T u x ∧ 0 ≤ bary T v x ∧ bary T u x + bary T v x = 1 ∧
      bary T u x • u + bary T v x • v = x := by
  obtain ⟨h₀, -, h₁, h₂⟩ := bary_spec (x := x) he (by simpa using hx)
  rw [Finset.sum_pair huv] at h₁ h₂
  exact ⟨h₀ u, h₀ v, h₁, h₂⟩

/-- A point of an edge with no coordinate at one end is the other end. -/
theorem eq_of_bary_eq_zero (huv : u ≠ v) (hx : x ∈ convexHull ℝ ({u, v} : Set E))
    (h : bary T v x = 0) : x = u := by
  obtain ⟨-, -, h₁, h₂⟩ := bary_edge he huv hx
  rw [h, add_zero] at h₁
  rw [← h₂, h, h₁, one_smul, zero_smul, add_zero]

/-- Points of an edge with one coordinate are equal. -/
theorem eq_of_bary_eq (huv : u ≠ v) (hx : x ∈ convexHull ℝ ({u, v} : Set E))
    (hy : y ∈ convexHull ℝ ({u, v} : Set E)) (h : bary T v x = bary T v y) : x = y := by
  obtain ⟨-, -, h₁, h₂⟩ := bary_edge he huv hx
  obtain ⟨-, -, h₁', h₂'⟩ := bary_edge he huv hy
  rw [← h₂, ← h₂', ← h, show bary T u x = bary T u y by linarith]

/-- The coordinates along a segment of an edge are affine. -/
theorem bary_combo (hx : x ∈ convexHull ℝ ({u, v} : Set E))
    (hy : y ∈ convexHull ℝ ({u, v} : Set E)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    bary T v (a • x + b • y) = a * bary T v x + b * bary T v y := by
  obtain ⟨h₀, -, h₁, h₂⟩ := bary_spec (x := x) he (by simpa using hx)
  obtain ⟨k₀, -, k₁, k₂⟩ := bary_spec (x := y) he (by simpa using hy)
  have h := bary_eq he (w := fun z => a * bary T z x + b * bary T z y)
    (fun z _ => add_nonneg (mul_nonneg ha (h₀ z)) (mul_nonneg hb (k₀ z)))
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h₁, k₁]; linarith) v
  simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, h₂, k₂] at h
  simpa using h

omit he [DecidableEq E] in
/-- The coordinate of a vertex at itself. -/
theorem bary_self {z : E} (hz : ({z} : Finset E) ∈ T.faces) : bary T z z = 1 := by
  simpa using (bary_spec (x := z) hz (by simp)).2.2.1

omit he [DecidableEq E] in
/-- The coordinate of a vertex at another point. -/
theorem bary_vertex {z v : E} (hz : ({z} : Finset E) ∈ T.faces) (h : v ≠ z) : bary T v z = 0 :=
  (bary_spec (x := z) hz (by simp)).2.1 v (by simpa using h)

end Edge

namespace IsPiece

variable {x y u v : E}

theorem ne (h : IsPiece T' T x y u v) : x ≠ y := fun e => h.lt.ne (by rw [e])

theorem ends_ne (h : IsPiece T' T x y u v) : u ≠ v := by
  rintro rfl
  exact h.ne (by
    have hx := h.left_mem
    have hy := h.right_mem
    simp_all)

/-- A piece read backwards. -/
theorem symm (h : IsPiece T' T x y u v) : IsPiece T' T y x v u := by
  have hx := bary_edge h.edge_mem h.ends_ne h.left_mem
  have hy := bary_edge h.edge_mem h.ends_ne h.right_mem
  refine ⟨Finset.pair_comm x y ▸ h.mem_faces, Finset.pair_comm u v ▸ h.edge_mem, ?_, ?_, ?_⟩
  · exact Set.pair_comm u v ▸ h.right_mem
  · exact Set.pair_comm u v ▸ h.left_mem
  · have := h.lt
    linarith [hx.2.2.1, hy.2.2.1]

/-- A piece passes through the inside of its edge. -/
theorem mid_mem_openFace (h : IsPiece T' T x y u v) :
    (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ openFace ({u, v} : Finset E) := by
  have huv := h.ends_ne
  obtain ⟨hux, hvx, h₁, h₂⟩ := bary_edge h.edge_mem huv h.left_mem
  obtain ⟨huy, hvy, k₁, k₂⟩ := bary_edge h.edge_mem huv h.right_mem
  have := h.lt
  refine ⟨fun z => (1 / 2) * bary T z x + (1 / 2) * bary T z y, fun z hz => ?_, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> linarith
  · rw [Finset.sum_pair huv]; linarith
  · simp only [Finset.sum_pair huv]
    conv_rhs => rw [← h₂, ← k₂]
    module

/-- A face around a piece contains its edge. -/
theorem subset_of_mem (h : IsPiece T' T x y u v) {t : Finset E} (ht : t ∈ T.faces)
    (hx : x ∈ convexHull ℝ (t : Set E)) (hy : y ∈ convexHull ℝ (t : Set E)) :
    ({u, v} : Finset E) ⊆ t :=
  face_subset_of_mem h.edge_mem ht h.mid_mem_openFace
    ((convex_convexHull ℝ _) hx hy (by norm_num) (by norm_num) (by norm_num))

/-- An edge lies along one edge, in one direction. -/
theorem ends_eq (h : IsPiece T' T x y u v) {u' v' : E} (h' : IsPiece T' T x y u' v') :
    u = u' ∧ v = v' := by
  have hs := h.subset_of_mem h'.edge_mem (by simpa using h'.left_mem) (by simpa using h'.right_mem)
  have huv := h.ends_ne
  have huv' := h'.ends_ne
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
    Finset.mem_singleton] at hs
  obtain ⟨rfl | rfl, rfl | rfl⟩ := hs
  · exact absurd rfl huv
  · exact ⟨rfl, rfl⟩
  · exact absurd h'.symm.lt h.lt.asymm
  · exact absurd rfl huv

end IsPiece

omit [DecidableEq E] in
/-- A singular edge is an edge. -/
theorem IsSingularEdge.pair_mem [DecidableEq E] {u v : E} (h : T.IsSingularEdge u v) :
    ({u, v} : Finset E) ∈ T.faces := by
  obtain ⟨t, ht, -, hu, hv⟩ := Set.encard_ne_zero.1 fun h0 => absurd (h0 ▸ h.2) (by norm_num)
  exact T.down_closed ht (by simp [Finset.insert_subset_iff, hu, hv]) (Finset.insert_nonempty _ _)

/-- A vertex of a complex on an edge is an end of it. -/
theorem eq_or_eq_of_singleton_mem {w u v : E} (hw : ({w} : Finset E) ∈ T.faces)
    (he : ({u, v} : Finset E) ∈ T.faces) (h : w ∈ convexHull ℝ ({u, v} : Set E)) :
    w = u ∨ w = v := by
  have := face_subset_of_mem (x := w) hw he (by simp [openFace_singleton]) (by simpa using h)
  simpa using this

/-- The successor of `x` on the edge from `u` to `v`, and `x` itself where there is none. -/
def nextPoint (T' T : SimplicialComplex ℝ E) (u v x : E) : E :=
  haveI := Classical.propDecidable (∃ y, IsPiece T' T x y u v)
  if h : ∃ y, IsPiece T' T x y u v then h.choose else x

namespace IsSurfaceRefinement

variable (h : IsSurfaceRefinement T' T)

include h

omit [DecidableEq E] in
/-- The vertices of a complex are vertices of a refinement. -/
theorem singleton_mem {z : E} (hz : ({z} : Finset E) ∈ T.faces) :
    ({z} : Finset E) ∈ T'.faces := by
  have hzo : z ∈ openFace ({z} : Finset E) := by simp [openFace_singleton]
  obtain ⟨r, hr, hzr⟩ := exists_face_mem_openFace T'
    (h.space_eq.symm ▸ openFace_subset_space (K := T) hz hzo)
  have hsub := (subset_convexHull ℝ (r : Set E)).trans
    (convexHull_subset_of_mem_openFace h.exists_face hr hz hzr (openFace_subset_convexHull _ hzo))
  obtain rfl : r = {z} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun a ha => by simpa using hsub ha⟩
    obtain ⟨a, ha⟩ := T'.nonempty_of_mem_faces hr
    rwa [show z = a by simpa [eq_comm] using hsub ha]
  exact hr

/-- **A point of the row along an edge has one successor.** -/
theorem existsUnique_piece {u v x : E} (he : ({u, v} : Finset E) ∈ T.faces)
    (hx : ({x} : Finset E) ∈ T'.faces) (hxe : x ∈ convexHull ℝ ({u, v} : Set E)) (hxv : x ≠ v) :
    ∃! y, IsPiece T' T x y u v := by
  have huv : u ≠ v := by rintro rfl; simp at hxe; exact hxv hxe
  have hve : v ∈ convexHull ℝ ({u, v} : Set E) := subset_convexHull ℝ _ (by simp)
  have hv1 : bary T v v = 1 := bary_self (T.down_closed he (by simp) (Finset.singleton_nonempty v))
  have hxlt : bary T v x < 1 := by
    obtain ⟨hu0, -, h₁, -⟩ := bary_edge he huv hxe
    refine lt_of_le_of_ne (by linarith) fun e => hxv (eq_of_bary_eq he huv hxe hve ?_)
    rw [hv1, e]
  obtain ⟨U, hU, hxU, hstar⟩ :=
    exists_star_nhds h.finite' hx (show x ∈ openFace {x} by simp [openFace_singleton])
  have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), (1 - e) • x + e • v ∈ U :=
    ((Continuous.tendsto' (by fun_prop) 0 x (by simp)).eventually
      (hU.mem_nhds hxU)).filter_mono nhdsWithin_le_nhds
  obtain ⟨e, hqU, he0, he1⟩ := (hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  have hqe : (1 - e) • x + e • v ∈ convexHull ℝ ({u, v} : Set E) :=
    (convex_convexHull ℝ _) hxe hve (by linarith) he0.le (by ring)
  have hqT : (1 - e) • x + e • v ∈ convexHull ℝ (({u, v} : Finset E) : Set E) := by simpa using hqe
  have hbq := bary_combo he hxe hve (show 0 ≤ 1 - e by linarith) he0.le (by ring)
  rw [hv1, mul_one] at hbq
  obtain ⟨r, hr, hxr, hqr⟩ := hstar _ ⟨h.space_eq ▸ T.convexHull_subset_space he hqT, hqU⟩
  have hsub := (subset_convexHull ℝ (r : Set E)).trans
    (convexHull_subset_of_mem_openFace h.exists_face hr he hqr hqT)
  have hr2 : r.card ≤ 2 := Finset.card_pair huv ▸ (T'.indep hr).card_le_card_of_subset_affineSpan
    (hsub.trans (convexHull_subset_affineSpan _))
  rw [Finset.singleton_subset_iff] at hxr
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ r, y ≠ x := by
    by_contra! hall
    obtain rfl : r = {x} := Finset.eq_singleton_iff_unique_mem.2 ⟨hxr, hall⟩
    rw [openFace_singleton] at hqr
    have hxq : bary T v x = (1 - e) * bary T v x + e := by
      conv_lhs => rw [← show (1 - e) • x + e • v = x from hqr]
      exact hbq
    nlinarith
  obtain rfl : r = {x, y} :=
    (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hxr, hy])
      (by rw [Finset.card_pair hyx.symm]; exact hr2)).symm
  have hye : y ∈ convexHull ℝ ({u, v} : Set E) := by
    simpa using hsub (show y ∈ (({x, y} : Finset E) : Set E) by simp)
  have hlt : bary T v x < bary T v y := by
    obtain ⟨w, hw, hw1, hwq⟩ := hqr
    rw [Finset.sum_pair hyx.symm] at hw1 hwq
    have hwy := hw y (by simp)
    have e' := bary_combo he hxe hye (hw x (by simp)).le hwy.le hw1
    rw [hwq, hbq] at e'
    nlinarith [mul_pos he0 (sub_pos.2 hxlt)]
  refine ⟨y, ⟨hr, he, hxe, hye, hlt⟩, fun z hz => ?_⟩
  have key : ∀ {y z}, IsPiece T' T x y u v → IsPiece T' T x z u v →
      bary T v y ≤ bary T v z → y = z := by
    intro y z hy hz hle
    set c := (bary T v y - bary T v x) / (2 * (bary T v z - bary T v x)) with hc
    have hpos : 0 < 2 * (bary T v z - bary T v x) := by linarith [hz.lt]
    have hc0 : 0 ≤ c := div_nonneg (sub_nonneg.2 hy.lt.le) hpos.le
    have hc1 : c ≤ 1 := by rw [hc, div_le_one hpos]; linarith [hz.lt]
    have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = (1 - c) • x + c • z := by
      refine eq_of_bary_eq he huv ((convex_convexHull ℝ _) hxe hy.right_mem (by norm_num)
        (by norm_num) (by norm_num)) ((convex_convexHull ℝ _) hxe hz.right_mem (by linarith) hc0
          (by ring)) ?_
      rw [bary_combo he hxe hy.right_mem (by norm_num) (by norm_num) (by norm_num),
        bary_combo he hxe hz.right_mem (by linarith) hc0 (by ring)]
      have hcd : c * (2 * (bary T v z - bary T v x)) = bary T v y - bary T v x := by
        rw [hc, div_mul_cancel₀ _ hpos.ne']
      linarith
    have hs := face_subset_of_mem (x := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) hy.mem_faces hz.mem_faces
      ⟨fun _ => 1 / 2, fun _ _ => by norm_num, by norm_num [Finset.sum_pair hy.ne],
        by rw [Finset.sum_pair hy.ne]⟩
      (hm ▸ (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) (by linarith) hc0 (by ring))
    have : y ∈ ({x, z} : Finset E) := hs (by simp)
    simpa [hy.ne.symm] using this
  rcases le_total (bary T v z) (bary T v y) with hle | hle
  · exact key hz ⟨hr, he, hxe, hye, hlt⟩ hle
  · exact (key ⟨hr, he, hxe, hye, hlt⟩ hz hle).symm

/-- The successor is a piece. -/
theorem nextPoint_spec {u v x : E} (he : ({u, v} : Finset E) ∈ T.faces)
    (hx : ({x} : Finset E) ∈ T'.faces) (hxe : x ∈ convexHull ℝ ({u, v} : Set E)) (hxv : x ≠ v) :
    IsPiece T' T x (nextPoint T' T u v x) u v := by
  have hex := (h.existsUnique_piece he hx hxe hxv).exists
  rw [nextPoint, dif_pos hex]
  exact hex.choose_spec

/-- A piece ends at the successor. -/
theorem eq_nextPoint {u v x y : E} (hp : IsPiece T' T x y u v) : y = nextPoint T' T u v x := by
  have hxv : x ≠ v := by
    rintro rfl
    obtain ⟨hu0, -, h₁, -⟩ := bary_edge hp.edge_mem hp.ends_ne hp.right_mem
    have := hp.lt
    rw [bary_self (T.down_closed hp.edge_mem (by simp) (Finset.singleton_nonempty x))] at this
    linarith
  have hx := T'.down_closed hp.mem_faces (by simp) (Finset.singleton_nonempty x)
  exact (h.existsUnique_piece hp.edge_mem hx hp.left_mem hxv).unique hp
    (h.nextPoint_spec hp.edge_mem hx hp.left_mem hxv)

/-- The singular edges of a refinement are the pieces along singular edges. -/
theorem isSingularEdge_iff_piece {x y : E} :
    T'.IsSingularEdge x y ↔ ∃ u v, T.IsSingularEdge u v ∧ IsPiece T' T x y u v := by
  rw [h.isSingularEdge_iff]
  constructor
  · rintro ⟨hxy, hxy', u, v, huv, hx, hy⟩
    have he := huv.pair_mem
    rcases lt_trichotomy (bary T v x) (bary T v y) with hlt | hlt | hlt
    · exact ⟨u, v, huv, hxy', he, hx, hy, hlt⟩
    · exact absurd (eq_of_bary_eq he huv.1 hx hy hlt) hxy
    · exact ⟨v, u, huv.symm, (IsPiece.symm ⟨Finset.pair_comm x y ▸ hxy', he, hy, hx, hlt⟩)⟩
  · rintro ⟨u, v, huv, hp⟩
    exact ⟨hp.ne, hp.mem_faces, u, v, huv, hp.left_mem, hp.right_mem⟩

/-- A singular point of a refinement is a vertex or lies inside a singular edge. -/
theorem singleton_mem_or_inner {w : E} (hw : (T'.branches w).Nonempty) :
    ({w} : Finset E) ∈ T.faces ∨ ∃ u v, T.IsSingularEdge u v ∧
      w ∈ convexHull ℝ ({u, v} : Set E) ∧ w ≠ u ∧ w ≠ v ∧ ({w} : Finset E) ∈ T'.faces := by
  obtain ⟨x, hx⟩ := hw
  obtain ⟨u, v, huv, hp⟩ := h.isSingularEdge_iff_piece.1 hx
  by_cases hu : w = u
  · exact .inl (hu ▸ T.down_closed hp.edge_mem (by simp) (Finset.singleton_nonempty u))
  by_cases hv : w = v
  · exact .inl (hv ▸ T.down_closed hp.edge_mem (by simp) (Finset.singleton_nonempty v))
  exact .inr ⟨u, v, huv, hp.left_mem, hu, hv,
    T'.down_closed hp.mem_faces (by simp) (Finset.singleton_nonempty w)⟩

/-- **A vertex keeps its branches.** -/
theorem branches_vertex {w : E} (hw : ({w} : Finset E) ∈ T.faces) :
    T'.branches w = (fun v => nextPoint T' T w v w) '' T.branches w ∧
      InjOn (fun v => nextPoint T' T w v w) (T.branches w) := by
  have hmem : ∀ v, w ∈ convexHull ℝ ({w, v} : Set E) := fun v => subset_convexHull ℝ _ (by simp)
  have hspec : ∀ v ∈ T.branches w, IsPiece T' T w (nextPoint T' T w v w) w v :=
    fun v (hv : T.IsSingularEdge w v) =>
      h.nextPoint_spec hv.pair_mem (h.singleton_mem hw) (hmem v) hv.1
  refine ⟨Set.ext fun x => ⟨fun hx => ?_, ?_⟩, fun v hv v' hv' e => ?_⟩
  · obtain ⟨u, v, huv, hp⟩ := h.isSingularEdge_iff_piece.1 hx
    rcases eq_or_eq_of_singleton_mem hw hp.edge_mem hp.left_mem with rfl | rfl
    · exact ⟨v, huv, (h.eq_nextPoint hp).symm⟩
    · obtain ⟨hu0, -, h₁, -⟩ := bary_edge hp.edge_mem hp.ends_ne hp.right_mem
      have := hp.lt
      rw [bary_self hw] at this
      linarith
  · rintro ⟨v, hv, rfl⟩
    exact h.isSingularEdge_iff_piece.2 ⟨w, v, hv, hspec v hv⟩
  · have e' : nextPoint T' T w v w = nextPoint T' T w v' w := e
    exact ((hspec v hv).ends_eq (e' ▸ hspec v' hv')).2

/-- A vertex keeps its valence. -/
theorem ncard_branches_vertex {w : E} (hw : ({w} : Finset E) ∈ T.faces) :
    (T'.branches w).ncard = (T.branches w).ncard := by
  rw [(h.branches_vertex hw).1, (h.branches_vertex hw).2.ncard_image]

/-- **A point inside a singular edge has two branches.** -/
theorem branches_inner {u v w : E} (huv : T.IsSingularEdge u v) (hw : ({w} : Finset E) ∈ T'.faces)
    (hwe : w ∈ convexHull ℝ ({u, v} : Set E)) (hwu : w ≠ u) (hwv : w ≠ v) :
    T'.branches w = {nextPoint T' T u v w, nextPoint T' T v u w} ∧
      nextPoint T' T u v w ≠ nextPoint T' T v u w := by
  have he := huv.pair_mem
  have he' := huv.symm.pair_mem
  have hwe' : w ∈ convexHull ℝ ({v, u} : Set E) := Set.pair_comm u v ▸ hwe
  have h₁ := h.nextPoint_spec he hw hwe hwv
  have h₂ := h.nextPoint_spec he' hw hwe' hwu
  refine ⟨Set.ext fun x => ⟨fun hx => ?_, ?_⟩, fun e => huv.1 (h₁.ends_eq (e ▸ h₂)).1⟩
  · obtain ⟨a, b, -, hp⟩ := h.isSingularEdge_iff_piece.1 hx
    have hwo : w ∈ openFace ({u, v} : Finset E) := by
      obtain ⟨hu0, hv0, hs, hs'⟩ := bary_edge he huv.1 hwe
      refine ⟨fun z => bary T z w, fun z hz => ?_, by rw [Finset.sum_pair huv.1, hs],
        by rw [Finset.sum_pair huv.1, hs']⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hu0.lt_of_ne fun h0 => hwv (eq_of_bary_eq_zero he' huv.1.symm hwe' h0.symm)
      · exact hv0.lt_of_ne fun h0 => hwu (eq_of_bary_eq_zero he huv.1 hwe h0.symm)
    have hs := face_subset_of_mem he hp.edge_mem hwo (by simpa using hp.left_mem)
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
      Finset.mem_singleton] at hs
    obtain ⟨rfl | rfl, rfl | rfl⟩ := hs
    · exact absurd rfl huv.1
    · exact .inl (h.eq_nextPoint hp)
    · exact .inr (h.eq_nextPoint hp)
    · exact absurd rfl huv.1
  · rintro (rfl | rfl)
    · exact h.isSingularEdge_iff_piece.2 ⟨u, v, huv, h₁⟩
    · exact h.isSingularEdge_iff_piece.2 ⟨v, u, huv.symm, h₂⟩

/-- The valences of a refinement. -/
theorem branches_ncard (hval : ∀ w x, T.IsSingularEdge w x →
      (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4) (w x : E) (hx : T'.IsSingularEdge w x) :
    (T'.branches w).ncard = 2 ∨ (T'.branches w).ncard = 4 := by
  rcases h.singleton_mem_or_inner ⟨x, hx⟩ with hw | ⟨u, v, huv, hwe, hwu, hwv, hw⟩
  · obtain ⟨v, hv, -⟩ := (h.branches_vertex hw).1.subset hx
    rw [h.ncard_branches_vertex hw]
    exact hval w v hv
  · obtain ⟨e, hne⟩ := h.branches_inner huv hw hwe hwu hwv
    exact .inl (e ▸ Set.ncard_pair hne)

end IsSurfaceRefinement

end Geometry.SimplicialComplex

end
