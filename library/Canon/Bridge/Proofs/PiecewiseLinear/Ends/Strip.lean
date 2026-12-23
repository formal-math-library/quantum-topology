/-
A piece to push out of a triangle at the vertex.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Cut
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.NormalPosition
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Weight

/-!
# A piece to push out of a triangle at the vertex

When a signed subdivision is not in normal form, in some triangle from the vertex a piece of one
sign avoids the vertex, the base and one of the two segments, has connected complement there, and
so makes with its edges and triangles a peelable subcomplex of the disc.  Changing its sign, in
the subdivision itself or in a derived one, makes the weight smaller.

## Main definitions and results

* `Canon.Ends.IsStrip`: such a piece.
* `Canon.Ends.exists_strip`: it exists out of normal form.
* `Canon.Ends.IsStrip.weight_derived_lt`: the change makes the weight smaller.
-/

noncomputable section

open Set Geometry
open Canon.TriangleSurface

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  {K₀ K : SimplicialComplex ℝ E} {v x : E} {P : E → ℝ} {pos : Prop} {s t L : Finset E}

/-- A piece of one sign in the triangle `s` from the vertex, off the vertex and the base, which
is peelable in the disc there. -/
structure IsStrip (K₀ K : SimplicialComplex ℝ E) (v : E) (P : E → ℝ) (hK : K.faces.Finite)
    (s L : Finset E) : Prop where
  mem : s ∈ K₀.faces
  vertex_mem : v ∈ s
  card_eq : s.card = 3
  nonempty : L.Nonempty
  mem_triangle : ∀ x ∈ L, ({x} : Finset E) ∈ K.faces ∧ x ∈ convexHull ℝ (s : Set E)
  ne_vertex : v ∉ L
  notMem_baseSet : ∀ x ∈ L, x ∉ baseSet K₀ v
  closed : ∀ t ∈ K.faces, (t : Set E) ⊆ convexHull ℝ (s : Set E) → ∀ x ∈ t, x ∈ L →
    ∀ y ∈ t, (0 < P x ↔ 0 < P y) → y ∈ L
  sign : ∀ x ∈ L, ∀ y ∈ L, (0 < P x ↔ 0 < P y)
  leaving : ∃ x ∈ L, ∃ y, y ∉ L ∧ ({x, y} : Finset E) ∈ K.faces ∧ y ∈ convexHull ℝ (s : Set E)
  peelable : IsPeelable (sideTriangles hK v (s.erase v))
    ((simplices (sideTriangles hK v (s.erase v))).filter (· ⊆ L))

/-- The values with the signs on a set changed. -/
def negOn (L : Finset E) (P : E → ℝ) (x : E) : ℝ := if x ∈ L then -P x else P x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The signs after the change. -/
theorem negOn_pos_iff (h0 : P x ≠ 0) : 0 < negOn L P x ↔ (x ∈ L ↔ ¬ 0 < P x) := by
  unfold negOn
  split_ifs with h
  · simp only [h, true_iff, neg_pos, not_lt]
    exact ⟨le_of_lt, fun h' ↦ lt_of_le_of_ne h' h0⟩
  · simp [h]

variable [FiniteDimensional ℝ E]

/-- The simplices of the disc in a triangle from the vertex. -/
theorem IsSignedSubdivision.mem_simplices_sideTriangles (h : IsSignedSubdivision K₀ K v P pos)
    (hK₀ : IsConeOnSurface K₀ v) (hs : s ∈ K₀.faces) (hvs : v ∈ s) (hs3 : s.card = 3) :
    t ∈ simplices (sideTriangles h.finite v (s.erase v)) ↔
      t ∈ K.faces ∧ (t : Set E) ⊆ convexHull ℝ (s : Set E) := by
  rw [mem_simplices]
  constructor
  · rintro ⟨hne, τ, hτ, htτ⟩
    obtain ⟨hτK, -, hτs⟩ := h.sideTriangle_subset hτ
    rw [Finset.insert_erase hvs] at hτs
    exact ⟨K.down_closed hτK htτ hne, (Finset.coe_subset.2 htτ).trans
      ((subset_convexHull ℝ _).trans (convexHull_subset_of_openFace_subset hτs))⟩
  · rintro ⟨ht, hts⟩
    obtain ⟨τ, hτ, htτ⟩ := h.exists_sideTriangle_superset hK₀ (hK₀.erase_mem_edges hs hvs hs3) ht
      (by rwa [Finset.insert_erase hvs])
    exact ⟨K.nonempty_of_mem_faces ht, τ, hτ, htτ⟩

/-- A vertex on a side of the triangle is on the rim of its disc. -/
theorem IsSignedSubdivision.mem_rim_of_mem_side (h : IsSignedSubdivision K₀ K v P pos)
    (hK₀ : IsConeOnSurface K₀ v) (hs : s ∈ K₀.faces) (hvs : v ∈ s) (hs3 : s.card = 3)
    {ρ : Finset E} (hρs : ρ ⊆ s) (hρ : ρ.card = 2) (hx : ({x} : Finset E) ∈ K.faces)
    (hxρ : x ∈ convexHull ℝ (ρ : Set E)) :
    x ∈ vertices (boundary (sideTriangles h.finite v (s.erase v))) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hρ
  obtain ⟨q, m, hq⟩ := exists_segmentChain h.subdivision h.finite hab
    (K₀.down_closed hs hρs (Finset.insert_nonempty _ _))
  obtain ⟨j, hj, rfl⟩ := hq.exists_eq x hx (by rw [← convexHull_pair]; simpa using hxρ)
  have hm : 0 < m := by
    by_contra hm
    obtain rfl : m = 0 := by omega
    exact hab (hq.start.symm.trans hq.last)
  obtain ⟨i, hi, hji⟩ : ∃ i < m, j = i ∨ j = i + 1 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨0, hm, .inl rfl⟩
    · exact ⟨j - 1, by omega, .inr (by omega)⟩
  obtain ⟨hd, hd2, hdρ⟩ := (hq.edge_iff {q i, q (i + 1)}).1 ⟨i, hi, rfl⟩
  exact mem_vertices.2 ⟨_, (h.mem_boundary_sideTriangles hK₀ (hK₀.erase_mem_edges hs hvs hs3)).2
    ⟨hd, hd2, _, hρs.trans (Finset.insert_erase hvs).ge, hρ, hdρ⟩,
    by rcases hji with rfl | rfl <;> simp⟩

/-- Out of normal form there is a piece to push out. -/
theorem exists_strip (hK₀ : IsConeOnSurface K₀ v) (h : IsSignedSubdivision K₀ K v P pos)
    (hn : ¬ IsNormal K₀ K v P) : ∃ s L, IsStrip K₀ K v P h.finite s L := by
  simp only [IsNormal] at hn
  push Not at hn
  obtain ⟨s, hs, hvs, hs3, ⟨a, haK, haA⟩, hbad, w, hws, hwv, hmiss⟩ := hn
  set A := convexHull ℝ (s : Set E) with hA
  have he := hK₀.erase_mem_edges hs hvs hs3
  set D := sideTriangles h.finite v (s.erase v) with hD
  have hT : IsDisc D := (h.isDisc_sideTriangles hK₀ he).1
  have hins : insert v (s.erase v) = s := Finset.insert_erase hvs
  have hV : ∀ {y}, y ∈ vertices D ↔ ({y} : Finset E) ∈ K.faces ∧ y ∈ A := by
    intro y
    rw [h.mem_vertices_sideTriangles hK₀ he, hins]
  have hedge : ∀ {d : Finset E}, d ∈ edges D ↔ d ∈ K.faces ∧ d.card = 2 ∧ (d : Set E) ⊆ A := by
    intro d
    rw [h.mem_edges_sideTriangles hK₀ he, hins]
  obtain ⟨w', hw'⟩ := Finset.card_eq_one.1 (show ((s.erase v).erase w).card = 1 by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hwv, hws⟩),
      Finset.card_erase_of_mem hvs, hs3])
  obtain ⟨hw'w, hw's⟩ := Finset.mem_erase.1 (hw' ▸ Finset.mem_singleton_self w')
  have hbase : s.erase v = {w, w'} := by
    rw [← Finset.insert_erase (Finset.mem_erase.2 ⟨hwv, hws⟩ : w ∈ s.erase v), hw']
  have hsegK : ({v, w} : Finset E) ∈ K₀.faces := K₀.down_closed hs
    (by simp [Finset.insert_subset_iff, hvs, hws]) (Finset.insert_nonempty _ _)
  have hbaseK : ({w, w'} : Finset E) ∈ K₀.faces :=
    hbase ▸ K₀.down_closed hs (Finset.erase_subset v s) (hbase ▸ Finset.insert_nonempty _ _)
  obtain ⟨q₁, m₁, hq₁⟩ := exists_segmentChain h.subdivision h.finite (Ne.symm hwv) hsegK
  obtain ⟨q₂, m₂, hq₂⟩ := exists_segmentChain h.subdivision h.finite hw'w.symm hbaseK
  -- the vertices on the segment and on the base, joined along them
  classical
  set W := (vertices D).filter fun y ↦
    y ∈ segment ℝ v w ∨ y ∈ convexHull ℝ ((s.erase v : Finset E) : Set E)
  have hsegA : segment ℝ v w ⊆ A :=
    segment_subset_convexHull (Finset.mem_coe.2 hvs) (Finset.mem_coe.2 hws)
  have hbaseA : convexHull ℝ ((s.erase v : Finset E) : Set E) ⊆ A :=
    convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset v s))
  have hchain : ∀ {p q : E} {r : ℕ → E} {m : ℕ}, IsSegmentChain K p q r m →
      (∀ y ∈ segment ℝ p q, y ∈ segment ℝ v w ∨
        y ∈ convexHull ℝ ((s.erase v : Finset E) : Set E)) →
      ∀ j ≤ m, Relation.ReflTransGen (EdgeLinked ((edges D).filter (· ⊆ W))) p (r j) := by
    intro p q r m hr hpq j hj
    induction j with
    | zero => exact hr.start ▸ .refl
    | succ j ih =>
      obtain ⟨hd, hd2, hdp⟩ := (hr.edge_iff {r j, r (j + 1)}).1 ⟨j, by omega, rfl⟩
      have hin : ∀ y ∈ ({r j, r (j + 1)} : Finset E), y ∈ segment ℝ p q := fun y hy ↦ by
        rw [← convexHull_pair]
        simpa using convexHull_subset_of_openFace_subset hdp
          (subset_convexHull ℝ _ (Finset.mem_coe.2 hy))
      have hsub : (({r j, r (j + 1)} : Finset E) : Set E) ⊆ A := fun y hy ↦
        (hpq y (hin y hy)).elim (fun h' ↦ hsegA h') fun h' ↦ hbaseA h'
      refine (ih (by omega)).tail ⟨_, Finset.mem_filter.2 ⟨hedge.2 ⟨hd, hd2, hsub⟩,
        fun y hy ↦ Finset.mem_filter.2 ⟨hV.2 ⟨K.down_closed hd
          (Finset.singleton_subset_iff.2 hy) (Finset.singleton_nonempty y), hsub hy⟩,
          hpq y (hin y hy)⟩⟩, by simp, by simp⟩
  have hbase' : ∀ y, y ∈ convexHull ℝ ((s.erase v : Finset E) : Set E) ↔ y ∈ segment ℝ w w' :=
    fun y ↦ by rw [hbase, Finset.coe_pair, convexHull_pair]
  have hreach : ∀ y ∈ W,
      Relation.ReflTransGen (EdgeLinked ((edges D).filter (· ⊆ W))) v y := by
    intro y hy
    obtain ⟨hyV, hy | hy⟩ := Finset.mem_filter.1 hy
    · obtain ⟨j, hj, rfl⟩ := hq₁.exists_eq y (hV.1 hyV).1 hy
      exact hchain hq₁ (fun z hz ↦ .inl hz) j hj
    · obtain ⟨j, hj, rfl⟩ := hq₂.exists_eq y (hV.1 hyV).1 ((hbase' y).1 hy)
      exact (hq₁.last ▸ hchain hq₁ (fun z hz ↦ .inl hz) m₁ le_rfl).trans
        (hchain hq₂ (fun z hz ↦ .inr ((hbase' z).2 hz)) j hj)
  have hvK : ({v} : Finset E) ∈ K.faces :=
    singleton_mem_of_isSubdivision h.subdivision hK₀.vertex_mem
  have hvW : v ∈ W := Finset.mem_filter.2
    ⟨hV.2 ⟨hvK, hsegA (left_mem_segment ℝ v w)⟩, .inl (left_mem_segment ℝ v w)⟩
  -- the piece of the given vertex misses them
  set Linked := Relation.ReflTransGen (SameSignAdj K P A) a
  obtain ⟨L, hLV, hLne, hLW, hclosed, hsign, ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩, hLconn, hUconn⟩ :=
    exists_cut hT.connected (0 < P ·) (W := W) (Finset.filter_subset _ _) ⟨v, hvW⟩
      (fun y hy z hz ↦ (reflTransGen_edgeLinked_symm (hreach y hy)).trans (hreach z hz))
      (hV.2 ⟨haK, haA⟩) fun b hb hbW ↦ by
        have hlink : Linked b := by
          clear hbW
          induction hb with
          | refl => exact .refl
          | @tail p q _ hpq ih =>
            obtain ⟨hd, -, hdA⟩ := hedge.1 hpq.1
            exact ih.tail ⟨hdA (by simp), hdA (by simp), hd, hpq.2⟩
        obtain ⟨-, hb' | hb'⟩ := Finset.mem_filter.1 hbW
        · exact hmiss b hlink hb'
        · exact (hbad b hlink).2 hb'
  have hLnot : ∀ y ∈ L, y ∉ W := fun y hy ↦ Finset.disjoint_left.1 hLW hy
  have hnb : ∀ y ∈ L, y ∉ baseSet K₀ v := by
    intro y hy hyb
    obtain ⟨hyK, hyA⟩ := hV.1 (hLV hy)
    obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.1 hyb
    obtain ⟨ρ, hρ, hyρ⟩ := h.subdivision.exists_openFace_subset hyK
    have hyo : y ∈ openFace ρ := hyρ (by rw [openFace_singleton]; rfl)
    refine hLnot y hy (Finset.mem_filter.2 ⟨hLV hy, .inr ?_⟩)
    refine convexHull_mono (Finset.coe_subset.2 fun z hz ↦ Finset.mem_erase.2
      ⟨fun (hzv : z = v) ↦ hr.2 (hzv ▸ face_subset_of_mem hρ hr.1 hyo hyr hz),
        face_subset_of_mem hρ hs hyo hyA hz⟩) (openFace_subset_convexHull ρ hyo)
  have hsimp : ∀ {t}, t ∈ simplices D ↔ t ∈ K.faces ∧ (t : Set E) ⊆ A := fun {t} ↦
    h.mem_simplices_sideTriangles hK₀ hs hvs hs3
  have hconv : ∀ {S : Finset E} (p : Finset E → Prop) [DecidablePred p],
      (∀ d ∈ edges D, (d ⊆ S ↔ p d)) → IsConnectedSet D S →
      (∀ y, p {y} → ({y} : Finset E) ∈ simplices D → y ∈ S) →
      IsEdgeConnected ((simplices D).filter p) := by
    intro S p _ hiff hS hmem y z hy hz
    rw [filter_card_two_filter_simplices, ← Finset.filter_congr hiff]
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
    exact hS y (hmem y hy2 hy1) z (hmem z hz2 hz1)
  refine ⟨s, L, hs, hvs, hs3, hLne, fun y hy ↦ hV.1 (hLV hy),
    fun hvL ↦ hLnot v hvL hvW, hnb, fun t ht htA y hy hyL z hz hyz ↦ ?_, hsign,
    ⟨x₀, hx₀, y₀, hy₀, (hedge.1 hxy₀).1, (hedge.1 hxy₀).2.2 (by simp)⟩,
    isPeelable_side hT hLV hLne (a₀ := v) ?_ (fun hvL ↦ hLnot v hvL hvW) ?_ ?_⟩
  · rcases eq_or_ne y z with rfl | hne
    · exact hyL
    refine hclosed y hyL z (hedge.2 ⟨K.down_closed ht (Finset.insert_subset hy
      (Finset.singleton_subset_iff.2 hz)) (Finset.insert_nonempty _ _), Finset.card_pair hne,
      subset_trans ?_ htA⟩) hyz
    exact Finset.coe_subset.2 (Finset.insert_subset hy (Finset.singleton_subset_iff.2 hz))
  · exact h.mem_rim_of_mem_side hK₀ hs hvs hs3 (ρ := {v, w})
      (by simp [Finset.insert_subset_iff, hvs, hws]) (Finset.card_pair (Ne.symm hwv)) hvK
      (subset_convexHull ℝ _ (by simp))
  · exact hconv (S := L) (· ⊆ L) (fun _ _ ↦ Iff.rfl) hLconn
      fun y hy _ ↦ Finset.singleton_subset_iff.1 hy
  · refine hconv (S := vertices D \ L) (Disjoint · L) (fun d hd ↦ ?_) hUconn fun y hy hyS ↦ ?_
    · exact ⟨fun hd' ↦ Finset.disjoint_left.2 fun z hz ↦ (Finset.mem_sdiff.1 (hd' hz)).2,
        fun hd' z hz ↦ Finset.mem_sdiff.2
          ⟨edge_subset_vertices hd hz, Finset.disjoint_left.1 hd' hz⟩⟩
    · obtain ⟨hyK, hyA⟩ := hsimp.1 hyS
      exact Finset.mem_sdiff.2 ⟨hV.2 ⟨hyK, hyA (by simp)⟩,
        Finset.disjoint_singleton_left.1 hy⟩

namespace IsStrip

variable (hK₀ : IsConeOnSurface K₀ v) (h : IsSignedSubdivision K₀ K v P pos)
  (hst : IsStrip K₀ K v P h.finite s L)
include hst

omit [FiniteDimensional ℝ E] in
/-- A face of the cone at the vertex with a vertex of the piece is a side or the triangle. -/
theorem carrier_spec {σ : Finset E} (hσ : σ ∈ K₀.faces) (hx : x ∈ L)
    (hxσ : x ∈ convexHull ℝ (σ : Set E)) :
    ∃ ρ ∈ K₀.faces, ρ ⊆ σ ∧ ρ ⊆ s ∧ v ∈ ρ ∧ 2 ≤ ρ.card ∧ x ∈ convexHull ℝ (ρ : Set E) := by
  obtain ⟨hxK, hxA⟩ := hst.mem_triangle x hx
  obtain ⟨ρ, hρ, hxρ⟩ := h.subdivision.exists_openFace_subset hxK
  have hxo : x ∈ openFace ρ := hxρ (by rw [openFace_singleton]; rfl)
  have hvρ : v ∈ ρ := by
    by_contra hvρ
    exact hst.notMem_baseSet x hx (mem_biUnion (show ρ ∈ {r ∈ K₀.faces | v ∉ r} from ⟨hρ, hvρ⟩)
      (openFace_subset_convexHull ρ hxo))
  refine ⟨ρ, hρ, face_subset_of_mem hρ hσ hxo hxσ, face_subset_of_mem hρ hst.mem hxo hxA, hvρ, ?_,
    openFace_subset_convexHull ρ hxo⟩
  by_contra hc
  have hρv : ρ = {v} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2 hvρ)
    (by rw [Finset.card_singleton]; omega)).symm
  rw [hρv, openFace_singleton, mem_singleton_iff] at hxo
  exact hst.ne_vertex (hxo ▸ hx)

include hK₀ in
/-- A rim vertex of the piece is on a segment from the vertex. -/
theorem exists_side (hx : x ∈ L)
    (hxb : x ∈ vertices (boundary (sideTriangles h.finite v (s.erase v)))) :
    ∃ ρ ⊆ s, v ∈ ρ ∧ ρ.card = 2 ∧ x ∈ convexHull ℝ (ρ : Set E) := by
  obtain ⟨d, hd, hxd⟩ := mem_vertices.1 hxb
  obtain ⟨-, -, ρ, hρs, hρ2, hdρ⟩ := (h.mem_boundary_sideTriangles hK₀
    (hK₀.erase_mem_edges hst.mem hst.vertex_mem hst.card_eq)).1 hd
  rw [Finset.insert_erase hst.vertex_mem] at hρs
  have hxρ := convexHull_subset_of_openFace_subset hdρ
    (subset_convexHull ℝ _ (Finset.mem_coe.2 hxd))
  refine ⟨ρ, hρs, ?_, hρ2, hxρ⟩
  obtain ⟨ρ', -, hρ'ρ, -, hvρ', -⟩ := hst.carrier_spec h
    (K₀.down_closed hst.mem hρs (Finset.card_pos.1 (by omega))) hx hxρ
  exact hρ'ρ hvρ'

include hK₀

/-- A derived subdivision with the sign of a changed vertex at each centre, where that is
meant, has smaller weight. -/
theorem weight_derived_lt {c : Finset E → E} {hc : IsCentreMap K c} {Q : E → ℝ}
    (hQ : ∀ t ∈ K.faces, Q (c t) ≠ 0)
    (hsign : ∀ t ∈ K.faces, (t : Set E) ⊆ convexHull ℝ (s : Set E) ∨ Disjoint t L →
      ∃ a ∈ t, (0 < Q (c t) ↔ 0 < negOn L P a))
    (hK' : (derived K c hc).faces.Finite) :
    weight K₀ (derived K c hc) v Q hK₀.finite hK' < weight K₀ K v P hK₀.finite h.finite := by
  classical
  set A := convexHull ℝ (s : Set E)
  set D := sideTriangles h.finite v (s.erase v)
  set P₁ := negOn L P
  have hP := h.ne_zero
  have hP₁ : ∀ t ∈ K.faces, ∀ w ∈ t, P₁ w ≠ 0 := fun t ht w hw ↦ by
    simp only [P₁, negOn]
    split_ifs
    · exact neg_ne_zero.2 (hP t ht w hw)
    · exact hP t ht w hw
  have hsame : ∀ t ∈ K.faces, (t : Set E) ⊆ A ∨ Disjoint t L → ∀ a ∈ t, ∀ b ∈ t,
      (0 < P a ↔ 0 < P b) → (0 < P₁ a ↔ 0 < P₁ b) := fun t ht htA a ha b hb hab ↦ by
    have hL : a ∈ L ↔ b ∈ L := by
      rcases htA with htA | htL
      · exact ⟨fun h' ↦ hst.closed t ht htA a ha h' b hb hab,
          fun h' ↦ hst.closed t ht htA b hb h' a ha hab.symm⟩
      · exact iff_of_false (Finset.disjoint_left.1 htL ha) (Finset.disjoint_left.1 htL hb)
    rw [negOn_pos_iff (hP t ht a ha), negOn_pos_iff (hP t ht b hb), hL, hab]
  have hseg : ∀ t : Finset E, OnSegment K₀ v t → (t : Set E) ⊆ A ∨ Disjoint t L := by
    rintro t ⟨σ, hσ, -, hσ2, htσ⟩
    by_contra! hno
    obtain ⟨x, hxt, hxL⟩ := Finset.not_disjoint_iff.1 hno.2
    obtain ⟨ρ, -, hρσ, hρs, -, hρ2, -⟩ := hst.carrier_spec h hσ hxL
      (htσ (Finset.mem_coe.2 hxt))
    obtain rfl := Finset.eq_of_subset_of_card_le hρσ (by omega)
    exact hno.1 (htσ.trans (convexHull_mono (Finset.coe_subset.2 hρs)))
  have hle : crossedEdges K₀ v P₁ h.finite ⊆ crossedEdges K₀ v P h.finite :=
    crossedEdges_subset hP hP₁ fun e he hs' ↦ hsame e he (hseg e hs')
  have hcross : (crossedEdges K₀ v Q hK').card ≤ (crossedEdges K₀ v P₁ h.finite).card :=
    card_crossedEdges_derived_le h.subdivision hP₁ hQ (fun t ht hs' ↦ hsign t ht (hseg t hs')) hK'
  rw [weight_eq, weight_eq, Prod.Lex.toLex_lt_toLex]
  by_cases hrim : ∃ x ∈ L, x ∈ vertices (boundary D)
  · obtain ⟨x, hxL, hxb⟩ := hrim
    obtain ⟨ρ, hρs, hvρ, hρ2, hxρ⟩ := hst.exists_side hK₀ h hxL hxb
    obtain ⟨a, b, hab, hρab⟩ := Finset.card_eq_two.1 hρ2
    subst hρab
    have hρK : ({a, b} : Finset E) ∈ K₀.faces :=
      K₀.down_closed hst.mem hρs (Finset.insert_nonempty _ _)
    obtain ⟨q, m, hq⟩ := exists_segmentChain h.subdivision h.finite hab hρK
    obtain ⟨j, hj, rfl⟩ := hq.exists_eq x (hst.mem_triangle x hxL).1
      (by rw [← convexHull_pair]; simpa using hxρ)
    obtain ⟨k, hk, hqk⟩ := hq.exists_eq v
      (singleton_mem_of_isSubdivision h.subdivision hK₀.vertex_mem)
      (by rw [← convexHull_pair]; exact subset_convexHull ℝ _ (by simpa using hvρ))
    -- some edge of the chain leaves the piece
    obtain ⟨i, hi, hne⟩ : ∃ i < m, ¬ (q i ∈ L ↔ q (i + 1) ∈ L) := by
      by_contra! hno
      have : ∀ n ≤ m, (q n ∈ L ↔ q 0 ∈ L) := fun n hn ↦ by
        induction n with
        | zero => exact Iff.rfl
        | succ n ih => exact (hno n (by omega)).symm.trans (ih (by omega))
      exact hst.ne_vertex (hqk ▸ ((this k hk).2 ((this j hj).1 hxL)))
    obtain ⟨hd, hd2, hdρ⟩ := (hq.edge_iff {q i, q (i + 1)}).1 ⟨i, hi, rfl⟩
    have hdsub : (({q i, q (i + 1)} : Finset E) : Set E) ⊆
        convexHull ℝ (({a, b} : Finset E) : Set E) :=
      (subset_convexHull ℝ _).trans (convexHull_subset_of_openFace_subset hdρ)
    have hon : OnSegment K₀ v {q i, q (i + 1)} := ⟨_, hρK, hvρ, hρ2, hdsub⟩
    have hA : (({q i, q (i + 1)} : Finset E) : Set E) ⊆ A :=
      hdsub.trans (convexHull_mono (Finset.coe_subset.2 hρs))
    have hdiff : ¬ (0 < P (q i) ↔ 0 < P (q (i + 1))) := fun hs' ↦ hne
      ⟨fun h' ↦ hst.closed _ hd hA _ (by simp) h' _ (by simp) hs',
        fun h' ↦ hst.closed _ hd hA _ (by simp) h' _ (by simp) hs'.symm⟩
    left
    refine hcross.trans_lt (Finset.card_lt_card ((Finset.ssubset_iff_of_subset hle).2
      ⟨_, (mem_crossedEdges hP).2 ⟨hd, hd2, hon, q i, by simp, q (i + 1), by simp, hdiff⟩,
        fun hmem ↦ ?_⟩))
    obtain ⟨-, -, -, y, hy, z, hz, hyz⟩ := (mem_crossedEdges hP₁).1 hmem
    apply hyz
    have key : 0 < P₁ (q i) ↔ 0 < P₁ (q (i + 1)) := by
      rw [negOn_pos_iff (hP _ hd _ (by simp)), negOn_pos_iff (hP _ hd _ (by simp))]
      revert hne hdiff
      tauto
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    exacts [Iff.rfl, key, key.symm, Iff.rfl]
  · push Not at hrim
    have htri : ∀ σ ∈ K₀.faces, v ∈ σ → σ.card = 3 → σ = s ∨
        ∀ t : Finset E, (t : Set E) ⊆ convexHull ℝ (σ : Set E) → Disjoint t L := by
      intro σ hσ hvσ hσ3
      refine or_iff_not_imp_left.2 fun hne t ht ↦ Finset.disjoint_left.2 fun x hxt hxL ↦ ?_
      obtain ⟨ρ, -, hρσ, hρs, -, hρ2, hxρ⟩ := hst.carrier_spec h hσ hxL
        (ht (Finset.mem_coe.2 hxt))
      have hρ3 : ρ.card ≤ 3 := hσ3 ▸ Finset.card_le_card hρσ
      rcases (show ρ.card = 2 ∨ ρ.card = 3 by omega) with h2 | h3
      · exact hrim x hxL (h.mem_rim_of_mem_side hK₀ hst.mem hst.vertex_mem hst.card_eq hρs h2
          (hst.mem_triangle x hxL).1 hxρ)
      · exact hne ((Finset.eq_of_subset_of_card_le hρσ (by omega)).symm.trans
          (Finset.eq_of_subset_of_card_le hρs (by have := hst.card_eq; omega)))
    have hok : ∀ σ ∈ K₀.faces, v ∈ σ → σ.card = 3 → ∀ t : Finset E,
        (t : Set E) ⊆ convexHull ℝ (σ : Set E) → (t : Set E) ⊆ A ∨ Disjoint t L :=
      fun σ hσ hvσ hσ3 t ht ↦ (htri σ hσ hvσ hσ3).elim (fun e ↦ .inl (by rw [e] at ht; exact ht))
        fun h' ↦ .inr (h' t ht)
    have hcount : ∀ σ ∈ hK₀.finite.toFinset.filter (fun σ ↦ v ∈ σ ∧ σ.card = 3),
        pieceCount (derived K c hc) Q (convexHull ℝ (σ : Set E)) ≤
          pieceCount K P₁ (convexHull ℝ (σ : Set E)) := fun σ hσ ↦ by
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hσ
      exact pieceCount_derived_le h.finite h.subdivision hσ.1 fun t ht htσ ↦
        hsign t ht (hok σ hσ.1 hσ.2.1 hσ.2.2 t htσ)
    rcases (hcross.trans (Finset.card_le_card hle)).lt_or_eq with hlt | heq
    · exact .inl hlt
    refine .inr ⟨heq, lt_of_le_of_lt (Finset.sum_le_sum hcount) ?_⟩
    have hadj : ∀ (σ : Finset E), σ ∈ K₀.faces → v ∈ σ → σ.card = 3 → ∀ a b,
        SameSignAdj K P (convexHull ℝ (σ : Set E)) a b → (0 < P₁ a ↔ 0 < P₁ b) :=
      fun σ hσ hvσ hσ3 a b hab ↦ hsame {a, b} hab.2.2.1
        (hok σ hσ hvσ hσ3 _ (by simp [Set.insert_subset_iff, hab.1, hab.2.1]))
        a (by simp) b (by simp) hab.2.2.2
    refine Finset.sum_lt_sum (fun σ hσ ↦ ?_) ⟨s, by simp [hst.mem, hst.vertex_mem, hst.card_eq], ?_⟩
    · simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hσ
      exact pieceCount_le h.finite (hadj σ hσ.1 hσ.2.1 hσ.2.2)
    obtain ⟨x, hxL, y, hyL, hxy, hyA⟩ := hst.leaving
    have hxA := (hst.mem_triangle x hxL).2
    have hA : (({x, y} : Finset E) : Set E) ⊆ A := by simp [Set.insert_subset_iff, hxA, hyA, A]
    have hdiff : ¬ (0 < P x ↔ 0 < P y) := fun hs' ↦
      hyL (hst.closed _ hxy hA x (by simp) hxL y (by simp) hs')
    refine pieceCount_lt h.finite (hadj s hst.mem hst.vertex_mem hst.card_eq) (a := x) (b := y)
      ⟨hxA, hyA, hxy, ?_⟩ hdiff
    rw [negOn_pos_iff (hP _ hxy _ (by simp)), negOn_pos_iff (hP _ hxy _ (by simp))]
    revert hdiff hxL hyL
    tauto

end IsStrip

end Canon.Ends
