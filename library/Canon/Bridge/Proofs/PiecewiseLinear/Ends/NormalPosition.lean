import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Complex
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.NormalTriangle
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.PuncturedSphere
import Canon.Other.Proofs.Lemmas.Manifold.PL.SubdividedSurface

/-!
# A level in normal position on the triangles from the vertex

Above each edge of the base stands a triangle from the vertex, cut by the subdivision into a disc.
If the level is in normal form, it crosses each segment from the vertex the same number of times,
and the vertices in these triangles have heights which rise or fall by one across the level.

## Main definitions

* `Canon.Ends.IsSegmentChain`: the edges of the subdivision along a segment from the vertex.
* `Canon.Ends.sideTriangles`, `carriedBy`: the faces of the subdivision inside a face of the cone.
* `Canon.Ends.IsCrossingHeight`: the number of crossings and the heights.

## Main results

* `Canon.Ends.IsSignedSubdivision.exists_crossingHeight`
-/

noncomputable section

open Set Geometry

namespace Canon.Ends

open TriangleSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  {K₀ K : SimplicialComplex ℝ E} {v w x : E} {P : E → ℝ} {pos : Prop} {d e s ρ : Finset E}

/-- The triangles of the subdivision in the triangle from `v` over an edge. -/
abbrev sideTriangles (hK : K.faces.Finite) (v : E) (e : Finset E) : Finset (Finset E) :=
  refinedTriangles hK {insert v e}

open Classical in
/-- The faces of the subdivision whose open faces lie in that of a given face. -/
def carriedBy (hK : K.faces.Finite) (ρ : Finset E) : Finset (Finset E) :=
  hK.toFinset.filter (openFace · ⊆ openFace ρ)

omit [LinearOrder E] in
/-- Membership among the carried faces. -/
theorem mem_carriedBy {hK : K.faces.Finite} :
    d ∈ carriedBy hK ρ ↔ d ∈ K.faces ∧ openFace d ⊆ openFace ρ := by
  classical
  simp [carriedBy]

/-- The edges of the subdivision along the segment from `v` to `w`, in order. -/
structure IsSegmentChain (K : SimplicialComplex ℝ E) (v w : E) (q : ℕ → E) (m : ℕ) : Prop where
  start : q 0 = v
  last : q m = w
  injOn : InjOn q (Iic m)
  edge_iff : ∀ d, IsSideEdge q m d ↔ d ∈ K.faces ∧ d.card = 2 ∧ openFace d ⊆ openFace {v, w}
  exists_eq : ∀ x, {x} ∈ K.faces → x ∈ segment ℝ v w → ∃ j ≤ m, q j = x

/-- The number `k` of crossings of each segment from `v`, and heights of the vertices in the
triangles from `v`, rising or falling by one across the cut between `A` and the other vertices. -/
structure IsCrossingHeight [FiniteDimensional ℝ E] (hK : K.faces.Finite) (v : E)
    (L : Finset (Finset E)) (A : Finset E) (k : ℕ) (N : E → ℕ) : Prop where
  step : ∀ e ∈ edges L, ∀ a b, a ≠ b → {a, b} ∈ edges (sideTriangles hK v e) →
    if IsMixed A ({a, b} : Finset E) then N a = N b + 1 ∨ N b = N a + 1 else N a = N b
  sup_mem : ∀ e ∈ edges L, ∀ d ∈ edges (sideTriangles hK v e), IsMixed A d →
    d.sup N ∈ Finset.Icc 1 k
  joined : ∀ e ∈ edges L, ∀ d ∈ edges (sideTriangles hK v e), IsMixed A d →
    ∀ d' ∈ edges (sideTriangles hK v e), IsMixed A d' → d.sup N = d'.sup N →
    Relation.ReflTransGen (CutAdj (sideTriangles hK v e) A) d d'
  segment_sup : ∀ w ∈ vertices L, ∀ i ∈ Finset.Icc 1 k,
    ∃ d ∈ carriedBy hK {v, w}, d.card = 2 ∧ IsMixed A d ∧ d.sup N = i
  segment_card : ∀ w ∈ vertices L, ((carriedBy hK {v, w}).filter (IsMixed A ·)).card = k

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- An edge of the base lies in a triangle of the cone at `v`. -/
theorem IsConeOnSurface.sideTriangle (hK₀ : IsConeOnSurface K₀ v)
    (he : e ∈ edges (baseTriangles K₀ v hK₀.finite)) :
    insert v e ∈ K₀.faces ∧ (insert v e).card = 3 ∧ v ∉ e ∧ e ∈ K₀.faces := by
  obtain ⟨he2, t, ht, het⟩ := mem_edges.1 he
  simp only [baseTriangles, Finset.mem_filter, Set.Finite.mem_toFinset] at ht
  have hef : e ∈ K₀.faces := K₀.down_closed ht.1 het (Finset.card_pos.1 (by omega))
  have hve : v ∉ e := fun h ↦ ht.2.1 (het h)
  exact ⟨hK₀.insert_mem e hef, by rw [Finset.card_insert_of_notMem hve, he2], hve, hef⟩

omit [FiniteDimensional ℝ E] in
/-- A vertex of the base is the end of a segment of the cone from `v`. -/
theorem IsConeOnSurface.segment_mem (hK₀ : IsConeOnSurface K₀ v)
    (hw : w ∈ vertices (baseTriangles K₀ v hK₀.finite)) : {v, w} ∈ K₀.faces ∧ v ≠ w := by
  obtain ⟨t, ht, hwt⟩ := mem_vertices.1 hw
  simp only [baseTriangles, Finset.mem_filter, Set.Finite.mem_toFinset] at ht
  exact ⟨hK₀.insert_mem _ (K₀.down_closed ht.1 (Finset.singleton_subset_iff.2 hwt)
    (Finset.singleton_nonempty w)), fun h ↦ ht.2.1 (h ▸ hwt)⟩

omit [FiniteDimensional ℝ E] in
/-- Each triangle of the cone at `v` stands over an edge of the base. -/
theorem IsConeOnSurface.erase_mem_edges (hK₀ : IsConeOnSurface K₀ v) (hs : s ∈ K₀.faces)
    (hvs : v ∈ s) (hc : s.card = 3) : s.erase v ∈ edges (baseTriangles K₀ v hK₀.finite) := by
  have he : (s.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvs, hc]
  obtain ⟨t, ht, hst⟩ := hK₀.exists_triangle _
    (K₀.down_closed hs (Finset.erase_subset v s) (Finset.card_pos.1 (by omega)))
    (Finset.notMem_erase v s)
  exact mem_edges.2 ⟨he, t, ht, hst⟩

omit [FiniteDimensional ℝ E] in
/-- The two ends of a segment of the complex are joined by a chain of edges of the subdivision. -/
theorem exists_segmentChain (hsub : IsSubdivision K K₀) (hK : K.faces.Finite) {a b : E}
    (hab : a ≠ b) (h : {a, b} ∈ K₀.faces) : ∃ q m, IsSegmentChain K a b q m := by
  let p : ℕ → E := fun i ↦ if i = 0 then a else b
  have hinj : InjOn p (Iic 1) := by
    intro i hi j hj hij
    simp only [mem_Iic] at hi hj
    interval_cases i <;> interval_cases j <;> simp_all [p]
  obtain ⟨q, m, -, hq0, hqm, hq, hedge, hv⟩ := IsSubdivision.exists_chain (p := p) one_pos hinj
    (fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      simpa [p] using h) hsub hK
  refine ⟨q, m, by simpa [p] using hq0, by simpa [p] using hqm, hq, fun d ↦ ?_,
    fun x hx hxs ↦ hv x hx ⟨0, one_pos, by simpa [p] using hxs⟩⟩
  refine (hedge d).trans (and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_)
  constructor
  · rintro ⟨i, hi, h'⟩
    obtain rfl : i = 0 := by omega
    simpa [p] using h'
  · exact fun h' ↦ ⟨0, one_pos, by simpa [p] using h'⟩

namespace IsSignedSubdivision

variable (hK₀ : IsConeOnSurface K₀ v) (h : IsSignedSubdivision K₀ K v P pos)
include hK₀ h

/-- The triangles over an edge of the base form a disc on the triangle from `v`. -/
theorem isDisc_sideTriangles (he : e ∈ edges (baseTriangles K₀ v hK₀.finite)) :
    IsDisc (sideTriangles h.finite v e) ∧
      ⋃ τ ∈ sideTriangles h.finite v e, convexHull ℝ (τ : Set E) =
        convexHull ℝ ((insert v e : Finset E) : Set E) := by
  obtain ⟨hs, hc, -, -⟩ := hK₀.sideTriangle he
  obtain ⟨hd, hU⟩ := h.subdivision.isDisc_refinedTriangles h.finite (A := {insert v e})
    (fun t ht ↦ (Finset.mem_singleton.1 ht).symm ▸ hs) (isDisc_singleton hc).1
  exact ⟨hd, hU.trans (by simp)⟩

omit [FiniteDimensional ℝ E] hK₀ in
/-- A triangle over an edge of the base is a face inside the triangle from `v`. -/
theorem sideTriangle_subset {τ : Finset E} (hτ : τ ∈ sideTriangles h.finite v e) :
    τ ∈ K.faces ∧ τ.card = 3 ∧ openFace τ ⊆ openFace (insert v e) := by
  obtain ⟨⟨hτK, hτc⟩, t, ht, hτt⟩ := mem_refinedTriangles.1 hτ
  exact ⟨hτK, hτc, (Finset.mem_singleton.1 ht) ▸ hτt⟩

/-- A face inside a triangle from `v` lies in one of the triangles there. -/
theorem exists_sideTriangle_superset (he : e ∈ edges (baseTriangles K₀ v hK₀.finite))
    (hd : d ∈ K.faces) (hds : (d : Set E) ⊆ convexHull ℝ ((insert v e : Finset E) : Set E)) :
    ∃ τ ∈ sideTriangles h.finite v e, d ⊆ τ := by
  obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces hd)
  have hxs := convexHull_min hds (convex_convexHull ℝ _) (openFace_subset_convexHull d hx)
  rw [← (h.isDisc_sideTriangles hK₀ he).2] at hxs
  obtain ⟨τ, hτ, hxτ⟩ := mem_iUnion₂.1 hxs
  exact ⟨τ, hτ, face_subset_of_mem hd (h.sideTriangle_subset hτ).1 hx hxτ⟩

/-- The edges over an edge of the base are the edges inside the triangle from `v`. -/
theorem mem_edges_sideTriangles (he : e ∈ edges (baseTriangles K₀ v hK₀.finite)) :
    d ∈ edges (sideTriangles h.finite v e) ↔
      d ∈ K.faces ∧ d.card = 2 ∧
        (d : Set E) ⊆ convexHull ℝ ((insert v e : Finset E) : Set E) := by
  rw [mem_edges]
  constructor
  · rintro ⟨hc, τ, hτ, hdτ⟩
    obtain ⟨hτK, -, hτs⟩ := h.sideTriangle_subset hτ
    exact ⟨K.down_closed hτK hdτ (Finset.card_pos.1 (by omega)), hc,
      (Finset.coe_subset.2 hdτ).trans
        ((subset_convexHull ℝ _).trans (convexHull_subset_of_openFace_subset hτs))⟩
  · rintro ⟨hd, hc, hds⟩
    exact ⟨hc, h.exists_sideTriangle_superset hK₀ he hd hds⟩

/-- The vertices over an edge of the base are the vertices inside the triangle from `v`. -/
theorem mem_vertices_sideTriangles (he : e ∈ edges (baseTriangles K₀ v hK₀.finite)) :
    x ∈ vertices (sideTriangles h.finite v e) ↔
      {x} ∈ K.faces ∧ x ∈ convexHull ℝ ((insert v e : Finset E) : Set E) := by
  rw [mem_vertices]
  constructor
  · rintro ⟨τ, hτ, hxτ⟩
    obtain ⟨hτK, -, hτs⟩ := h.sideTriangle_subset hτ
    exact ⟨K.down_closed hτK (Finset.singleton_subset_iff.2 hxτ) (Finset.singleton_nonempty x),
      convexHull_subset_of_openFace_subset hτs (subset_convexHull ℝ _ hxτ)⟩
  · rintro ⟨hx, hxs⟩
    obtain ⟨τ, hτ, hxτ⟩ := h.exists_sideTriangle_superset hK₀ he hx (by simpa using hxs)
    exact ⟨τ, hτ, Finset.singleton_subset_iff.1 hxτ⟩

/-- The rim over an edge of the base consists of the edges carried by the sides. -/
theorem mem_boundary_sideTriangles (he : e ∈ edges (baseTriangles K₀ v hK₀.finite)) :
    d ∈ boundary (sideTriangles h.finite v e) ↔
      d ∈ K.faces ∧ d.card = 2 ∧
        ∃ ρ, ρ ⊆ insert v e ∧ ρ.card = 2 ∧ openFace d ⊆ openFace ρ := by
  obtain ⟨hs, hsc, -, -⟩ := hK₀.sideTriangle he
  have hcount : ∀ {d ρ}, d ∈ K.faces → d.card = 2 → ρ ⊆ insert v e → ρ ∈ K₀.faces →
      openFace d ⊆ openFace ρ →
      degree (sideTriangles h.finite v e) d = if ρ.card = 3 then 2 else 1 := by
    intro d ρ hd hc hρs hρ hdρ
    rw [degree, h.subdivision.card_refinedTriangles_filter h.finite
      (fun t ht ↦ (Finset.mem_singleton.1 ht).symm ▸ hs)
      (fun t ht ↦ (Finset.mem_singleton.1 ht).symm ▸ hsc) hd hc hρ hdρ]
    split_ifs with h3 hm
    · rfl
    · exact absurd (Finset.mem_singleton.2
        (Finset.eq_of_subset_of_card_le hρs (by rw [h3, hsc]))) hm
    · simp [Finset.filter_singleton, hρs]
  rw [mem_boundary, h.mem_edges_sideTriangles hK₀ he]
  constructor
  · rintro ⟨⟨hd, hc, hds⟩, hdeg⟩
    obtain ⟨ρ, hρ, hdρ⟩ := h.subdivision.exists_openFace_subset hd
    have hρs := IsSubdivision.carrier_subset hd hρ hdρ hs (convexHull_min hds (convex_convexHull ℝ _))
    refine ⟨hd, hc, ρ, hρs, ?_, hdρ⟩
    have h2 := card_le_of_openFace_subset (K.indep hd) hdρ
    have h3 := Finset.card_le_card hρs
    by_contra hne
    rw [hcount hd hc hρs hρ hdρ, if_pos (by omega)] at hdeg
    omega
  · rintro ⟨hd, hc, ρ, hρs, hρc, hdρ⟩
    refine ⟨⟨hd, hc, (subset_convexHull ℝ _).trans
      ((convexHull_subset_of_openFace_subset hdρ).trans
        (convexHull_mono (Finset.coe_subset.2 hρs)))⟩, ?_⟩
    rw [hcount hd hc hρs (K₀.down_closed hs hρs (Finset.card_pos.1 (by omega))) hdρ,
      if_neg (by omega)]

omit [FiniteDimensional ℝ E] [LinearOrder E] hK₀ in
/-- The vertices of a face have the sign `pos` when its carrier avoids `v`. -/
theorem mem_posVertices_iff_of_carrier (hd : d ∈ K.faces) (hρ : ρ ∈ K₀.faces) (hvρ : v ∉ ρ)
    (hdρ : openFace d ⊆ openFace ρ) (hx : x ∈ d) : x ∈ posVertices K P h.finite ↔ pos := by
  have hxB : x ∈ baseSet K₀ v := mem_biUnion (show ρ ∈ {r ∈ K₀.faces | v ∉ r} from ⟨hρ, hvρ⟩)
    (convexHull_subset_of_openFace_subset hdρ (subset_convexHull ℝ _ hx))
  rw [mem_posVertices, ← h.base_sign d hd x hx hxB]
  exact ⟨fun hx' ↦ hx'.2, fun hx' ↦ ⟨⟨d, hd, hx⟩, hx'⟩⟩

omit [FiniteDimensional ℝ E] hK₀ in
/-- A cut face is carried by a face at `v`. -/
theorem vertex_mem_of_isMixed (hd : d ∈ K.faces) (hρ : ρ ∈ K₀.faces)
    (hdρ : openFace d ⊆ openFace ρ) (hm : IsMixed (posVertices K P h.finite) d) : v ∈ ρ := by
  by_contra hvρ
  obtain ⟨a, ha⟩ := hm.1
  obtain ⟨b, hb⟩ := hm.2
  rw [Finset.mem_inter, h.mem_posVertices_iff_of_carrier hd hρ hvρ hdρ ha.1] at ha
  rw [Finset.mem_sdiff, h.mem_posVertices_iff_of_carrier hd hρ hvρ hdρ hb.1] at hb
  exact hb.2 ha.2

/-- A triangle from `v` over `{a, b}` is cut in normal position. -/
theorem isNormalCut (hn : IsNormal K₀ K v P) {a b : E}
    (he : {a, b} ∈ edges (baseTriangles K₀ v hK₀.finite)) {qa qb : ℕ → E} {ma mb : ℕ}
    (ha : IsSegmentChain K v a qa ma) (hb : IsSegmentChain K v b qb mb) :
    IsNormalCut (sideTriangles h.finite v {a, b}) (posVertices K P h.finite) v qa ma qb mb := by
  obtain ⟨hs, hsc, hve, hef⟩ := hK₀.sideTriangle he
  have hab : a ≠ b := fun hab ↦ by simpa [hab] using (mem_edges.1 he).1
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hve
  have hva : {v, a} ⊆ insert v ({a, b} : Finset E) := by grind
  have hvb : {v, b} ⊆ insert v ({a, b} : Finset E) := by grind
  have hne : ∀ {d ρ ρ' : Finset E}, d ∈ K.faces → ρ ⊆ insert v {a, b} → ρ' ⊆ insert v {a, b} →
      ρ.Nonempty → ρ'.Nonempty → openFace d ⊆ openFace ρ → openFace d ⊆ openFace ρ' → ρ = ρ' := by
    intro d ρ ρ' hd hρ hρ' hne hne' h1 h2
    obtain ⟨x, hx⟩ := openFace_nonempty (K.nonempty_of_mem_faces hd)
    exact face_eq_of_mem_openFace (K₀.down_closed hs hρ hne) (K₀.down_closed hs hρ' hne')
      (h1 hx) (h2 hx)
  obtain ⟨qc, mc, hc⟩ := exists_segmentChain h.subdivision h.finite hab hef
  have hside : ∀ {w q m}, IsSegmentChain K v w q m → {v, w} ⊆ insert v ({a, b} : Finset E) →
      v ≠ w → ∀ d, IsSideEdge q m d → d ∈ boundary (sideTriangles h.finite v {a, b}) := by
    intro w q m hq hsub hne d hd
    obtain ⟨hd, hdc, hdw⟩ := (hq.edge_iff d).1 hd
    exact (h.mem_boundary_sideTriangles hK₀ he).2
      ⟨hd, hdc, _, hsub, Finset.card_pair hne, hdw⟩
  have hbase : ∀ d, d ∈ K.faces → openFace d ⊆ openFace {a, b} →
      ¬IsSideEdge qa ma d ∧ ¬IsSideEdge qb mb d := by
    refine fun d hd hdc ↦ ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩
    · have := hne hd hva (Finset.subset_insert _ _) (by simp) (by simp)
        ((ha.edge_iff d).1 h').2.2 hdc
      have : v ∈ ({a, b} : Finset E) := this ▸ Finset.mem_insert_self v {a}
      grind
    · have := hne hd hvb (Finset.subset_insert _ _) (by simp) (by simp)
        ((hb.edge_iff d).1 h').2.2 hdc
      have : v ∈ ({a, b} : Finset E) := this ▸ Finset.mem_insert_self v {b}
      grind
  -- the chain along the base
  have hjoin : ∀ j ≤ mc, Relation.ReflTransGen
      (BaseAdj (sideTriangles h.finite v {a, b}) qa ma qb mb) a (qc j) := by
    intro j hj
    induction j with
    | zero => rw [hc.start]
    | succ j ih =>
      obtain ⟨hd, hdc, hdρ⟩ := (hc.edge_iff _).1 ⟨j, hj, rfl⟩
      exact (ih (by omega)).tail ⟨(h.mem_boundary_sideTriangles hK₀ he).2
        ⟨hd, hdc, _, Finset.subset_insert _ _, Finset.card_pair hab, hdρ⟩, hbase _ hd hdρ⟩
  -- links of one sign
  have hlink : ∀ x y : E,
      x ∈ vertices (sideTriangles h.finite v {a, b}) →
      Relation.ReflTransGen (SameSignAdj K P
        (convexHull ℝ ((insert v {a, b} : Finset E) : Set E))) x y →
      Relation.ReflTransGen
        (UncutAdj (sideTriangles h.finite v {a, b}) (posVertices K P h.finite)) x y ∧
      y ∈ vertices (sideTriangles h.finite v {a, b}) := by
    intro x y hx hxy
    induction hxy with
    | refl => exact ⟨.refl, hx⟩
    | @tail y z _ hyz ih =>
      obtain ⟨hy, hz, hyzK, hsign⟩ := hyz
      refine ⟨?_, (h.mem_vertices_sideTriangles hK₀ he).2 ⟨K.down_closed hyzK (by simp)
        (Finset.singleton_nonempty z), hz⟩⟩
      rcases eq_or_ne y z with rfl | hne'
      · exact ih.1
      refine ih.1.tail ⟨(h.mem_edges_sideTriangles hK₀ he).2 ⟨hyzK, Finset.card_pair hne', ?_⟩, ?_⟩
      · rw [Finset.coe_pair]
        exact Set.insert_subset hy (Set.singleton_subset_iff.2 hz)
      · rw [mem_posVertices, mem_posVertices]
        exact ⟨fun hy' ↦ ⟨⟨_, hyzK, by simp⟩, hsign.1 hy'.2⟩,
          fun hz' ↦ ⟨⟨_, hyzK, by simp⟩, hsign.2 hz'.2⟩⟩
  refine ⟨(h.isDisc_sideTriangles hK₀ he).1, ha.start, hb.start, ha.injOn, hb.injOn,
    hside ha hva (Ne.symm fun h' ↦ hve.1 h'.symm), hside hb hvb (Ne.symm fun h' ↦ hve.2 h'.symm),
    fun d h1 h2 ↦ ?_, fun d hd h1 h2 hm ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · obtain ⟨hd, -, hda⟩ := (ha.edge_iff d).1 h1
    have := hne hd hva hvb (by simp) (by simp) hda ((hb.edge_iff d).1 h2).2.2
    have : a ∈ ({v, b} : Finset E) := this ▸ by simp
    grind
  · obtain ⟨hdK, hdc, ρ, hρs, hρc, hdρ⟩ := (h.mem_boundary_sideTriangles hK₀ he).1 hd
    have hvρ := h.vertex_mem_of_isMixed hdK
      (K₀.down_closed hs hρs (Finset.card_pos.1 (by omega))) hdρ hm
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1
      (show (ρ.erase v).card = 1 by rw [Finset.card_erase_of_mem hvρ, hρc])
    have hρ : ρ = {v, y} := by rw [← Finset.insert_erase hvρ, hy]
    have hys : y ∈ insert v ({a, b} : Finset E) :=
      hρs (Finset.mem_of_mem_erase (hy ▸ Finset.mem_singleton_self y))
    have hyv : y ≠ v := Finset.ne_of_mem_erase (hy ▸ Finset.mem_singleton_self y)
    simp only [Finset.mem_insert, Finset.mem_singleton, hyv, false_or] at hys
    subst hρ
    rcases hys with rfl | rfl
    · exact h1 ((ha.edge_iff d).2 ⟨hdK, hdc, hdρ⟩)
    · exact h2 ((hb.edge_iff d).2 ⟨hdK, hdc, hdρ⟩)
  · rw [ha.last, hb.last]
    simpa [hc.last] using hjoin mc le_rfl
  · have hx' := (h.mem_vertices_sideTriangles hK₀ he).1 hx
    rw [ha.last]
    rcases hn _ hs (Finset.mem_insert_self v _) hsc ⟨x, hx'⟩ with ⟨y, hxy, hy⟩ | hsides
    · obtain ⟨hxy', hyT⟩ := hlink x y hx hxy
      refine .inl ⟨y, hxy', hy.imp id fun hy ↦ ?_⟩
      rw [Finset.erase_insert (by simp [hve]), Finset.coe_pair, convexHull_pair] at hy
      obtain ⟨j, hj, rfl⟩ := hc.exists_eq y ((h.mem_vertices_sideTriangles hK₀ he).1 hyT).1 hy
      exact hjoin j hj
    · refine .inr ⟨?_, ?_⟩
      · obtain ⟨y, hxy, hy⟩ := hsides a (by simp) (fun h' ↦ hve.1 h'.symm)
        obtain ⟨hxy', hyT⟩ := hlink x y hx hxy
        obtain ⟨j, hj, rfl⟩ := ha.exists_eq y ((h.mem_vertices_sideTriangles hK₀ he).1 hyT).1 hy
        exact ⟨j, hj, hxy'⟩
      · obtain ⟨y, hxy, hy⟩ := hsides b (by simp) (fun h' ↦ hve.2 h'.symm)
        obtain ⟨hxy', hyT⟩ := hlink x y hx hxy
        obtain ⟨j, hj, rfl⟩ := hb.exists_eq y ((h.mem_vertices_sideTriangles hK₀ he).1 hyT).1 hy
        exact ⟨j, hj, hxy'⟩

/-- **A level in normal form crosses each segment from the vertex the same number of times.** -/
theorem exists_crossingHeight (hn : IsNormal K₀ K v P) :
    ∃ k N, IsCrossingHeight h.finite v (baseTriangles K₀ v hK₀.finite) (posVertices K P h.finite)
      k N ∧ (Odd k ↔ pos) := by
  classical
  set L := baseTriangles K₀ v hK₀.finite
  set A := posVertices K P h.finite
  have hch : ∀ w, ∃ q m, w ∈ vertices L → IsSegmentChain K v w q m := fun w ↦ by
    by_cases hw : w ∈ vertices L
    · obtain ⟨q, m, hq⟩ := exists_segmentChain h.subdivision h.finite (hK₀.segment_mem hw).2
        (hK₀.segment_mem hw).1
      exact ⟨q, m, fun _ ↦ hq⟩
    · exact ⟨fun _ ↦ v, 0, fun h' ↦ absurd h' hw⟩
  choose q m hq using hch
  have hend : ∀ {e}, e ∈ edges L → ∀ {w}, w ∈ e → w ∈ vertices L := fun he _ hw ↦
    vertices_edges_subset (mem_vertices.2 ⟨_, he, hw⟩)
  -- the heights in one triangle
  have hloc : ∀ e, ∃ N : E → ℕ, e ∈ edges L → N v = 0 ∧
      (∀ w ∈ e, ∀ j ≤ m w, N (q w j) = crossCount A (q w) j) ∧
      (∀ a ∈ e, ∀ b ∈ e, crossCount A (q a) (m a) = crossCount A (q b) (m b)) ∧
      (∀ a b, a ≠ b → {a, b} ∈ edges (sideTriangles h.finite v e) →
        if IsMixed A ({a, b} : Finset E) then N a = N b + 1 ∨ N b = N a + 1 else N a = N b) ∧
      (∀ d ∈ edges (sideTriangles h.finite v e), IsMixed A d →
        ∃ w ∈ e, 1 ≤ d.sup N ∧ d.sup N ≤ crossCount A (q w) (m w)) ∧
      ∀ d ∈ edges (sideTriangles h.finite v e), IsMixed A d →
        ∀ d' ∈ edges (sideTriangles h.finite v e), IsMixed A d' → d.sup N = d'.sup N →
        Relation.ReflTransGen (CutAdj (sideTriangles h.finite v e) A) d d' := by
    intro e
    by_cases he : e ∈ edges L
    swap
    · exact ⟨0, fun h' ↦ absurd h' he⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (mem_edges.1 he).1
    obtain ⟨N, hNv, hstep, ha, hb, htot, hsup, hjoin⟩ :=
      (h.isNormalCut hK₀ hn he (hq a (hend he (by simp))) (hq b (hend he (by simp))))
        |>.exists_potential
    refine ⟨N, fun _ ↦ ⟨hNv, fun w hw ↦ ?_, fun x hx y hy ↦ ?_, hstep, fun d hd hm ↦ ?_, hjoin⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | rfl | exact htot | exact htot.symm
    · obtain ⟨i, hi, him, hsup⟩ := hsup d hd hm
      refine ⟨a, by simp, by omega, ?_⟩
      rw [hsup]
      calc crossCount A (q a) i + 1 = crossCount A (q a) (i + 1) := by
            rw [crossCount_succ, if_pos him]
        _ ≤ _ := crossCount_mono _ hi
  choose Ne hNe using hloc
  let N : E → ℕ := fun x ↦
    if hx : ∃ e ∈ edges L, x ∈ vertices (sideTriangles h.finite v e) then Ne hx.choose x else 0
  have hN : ∀ e ∈ edges L, ∀ x ∈ vertices (sideTriangles h.finite v e), N x = Ne e x := by
    intro e he x hx
    have hex : ∃ e ∈ edges L, x ∈ vertices (sideTriangles h.finite v e) := ⟨e, he, hx⟩
    simp only [N, dif_pos hex]
    obtain ⟨he', hx'⟩ := hex.choose_spec
    set e' := hex.choose
    by_cases hee : e' = e
    · rw [hee]
    rw [h.mem_vertices_sideTriangles hK₀ he] at hx
    rw [h.mem_vertices_sideTriangles hK₀ he'] at hx'
    have hmeet := K₀.inter_subset_convexHull (hK₀.sideTriangle he').1 (hK₀.sideTriangle he).1
      ⟨hx'.2, hx.2⟩
    have hinter : (e' ∩ e).card ≤ 1 := by
      by_contra hlt
      have h2 := (mem_edges.1 he).1
      have h2' := (mem_edges.1 he').1
      have h3 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := e') (s₂ := e))
        (by omega)
      have h4 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := e') (s₂ := e))
        (by omega)
      exact hee (h3.symm.trans h4)
    rw [← Finset.coe_inter, ← Finset.insert_inter_distrib] at hmeet
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hinter with h0 | h1
    · rw [Finset.card_eq_zero.1 h0] at hmeet
      simp only [insert_empty_eq, Finset.coe_singleton, convexHull_singleton,
        Set.mem_singleton_iff] at hmeet
      rw [hmeet, (hNe e' he').1, (hNe e he).1]
    · obtain ⟨w, hw⟩ := Finset.card_eq_one.1 h1
      have hw' := Finset.mem_inter.1 (hw ▸ Finset.mem_singleton_self w : w ∈ e' ∩ e)
      rw [hw, Finset.coe_pair, convexHull_pair] at hmeet
      obtain ⟨j, hj, rfl⟩ := (hq w (hend he hw'.2)).exists_eq x hx.1 hmeet
      rw [(hNe e' he').2.1 w hw'.1 j hj, (hNe e he).2.1 w hw'.2 j hj]
  -- one number of crossings
  obtain ⟨t₀, ht₀⟩ := hK₀.isConnected.1
  obtain ⟨w₀, hw₀⟩ : t₀.Nonempty := by
    rw [← Finset.card_pos, hK₀.isSurface.card_eq t₀ ht₀]; omega
  set k := crossCount A (q w₀) (m w₀)
  have hk : ∀ w ∈ vertices L, crossCount A (q w) (m w) = k := fun w hw ↦
    vertex_induction hK₀.isConnected (P := fun w ↦ crossCount A (q w) (m w) = k)
      (fun e he a ha b hb hP ↦ ((hNe e he).2.2.1 b hb a ha).trans hP)
      (mem_vertices.2 ⟨t₀, ht₀, hw₀⟩) rfl hw
  have hsupN : ∀ e ∈ edges L, ∀ d ∈ edges (sideTriangles h.finite v e),
      d.sup N = d.sup (Ne e) := fun e he d hd ↦ Finset.sup_congr rfl fun x hx ↦
    hN e he x (vertices_edges_subset (mem_vertices.2 ⟨d, hd, hx⟩))
  have hcarried : ∀ w ∈ vertices L, ∀ d,
      (d ∈ carriedBy h.finite {v, w} ∧ IsMixed A d) ↔
        IsSideEdge (q w) (m w) d ∧ IsMixed A d := fun w hw d ↦ by
    rw [mem_carriedBy, (hq w hw).edge_iff]
    refine and_congr_left fun hm ↦ ⟨fun hd ↦ ⟨hd.1, ?_, hd.2⟩, fun hd ↦ ⟨hd.1, hd.2.2⟩⟩
    have := card_le_of_openFace_subset (K.indep hd.1) hd.2
    rw [Finset.card_pair (hK₀.segment_mem hw).2] at this
    have := hm.1.card_pos
    have := hm.2.card_pos
    have := card_inter_add_card_sdiff' A d
    omega
  refine ⟨k, N, ⟨fun e he a b hab hd ↦ ?_, fun e he d hd hm ↦ ?_,
    fun e he d hd hm d' hd' hm' hsup ↦ ?_, fun w hw i hi ↦ ?_, fun w hw ↦ ?_⟩, ?_⟩
  · rw [hN e he a (vertices_edges_subset (mem_vertices.2 ⟨_, hd, by simp⟩)),
      hN e he b (vertices_edges_subset (mem_vertices.2 ⟨_, hd, by simp⟩))]
    exact (hNe e he).2.2.2.1 a b hab hd
  · obtain ⟨w, hw, h1, h2⟩ := (hNe e he).2.2.2.2.1 d hd hm
    rw [hsupN e he d hd, Finset.mem_Icc]
    exact ⟨h1, h2.trans_eq (hk w (hend he hw))⟩
  · rw [hsupN e he d hd, hsupN e he d' hd'] at hsup
    exact (hNe e he).2.2.2.2.2 d hd hm d' hd' hm' hsup
  · obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
    obtain ⟨j, hj, hjm, hjc⟩ := exists_crossCount_eq
      (show i - 1 < crossCount A (q w) (m w) by rw [hk w hw]; omega)
    obtain ⟨t, ht, hwt⟩ := mem_vertices.1 hw
    obtain ⟨y, hy, hyw⟩ := Finset.exists_mem_ne
      (show 1 < t.card by rw [hK₀.isSurface.card_eq t ht]; omega) w
    have he : {w, y} ∈ edges L :=
      mem_edges.2 ⟨Finset.card_pair hyw.symm, t, ht, by simp [Finset.insert_subset_iff, hwt, hy]⟩
    have hside : IsSideEdge (q w) (m w) {q w j, q w (j + 1)} := ⟨j, hj, rfl⟩
    obtain ⟨hd, hd2, hdw⟩ := ((hq w hw).edge_iff _).1 hside
    have hdT : {q w j, q w (j + 1)} ∈ edges (sideTriangles h.finite v {w, y}) :=
      (h.mem_edges_sideTriangles hK₀ he).2 ⟨hd, hd2, (subset_convexHull ℝ _).trans
        ((convexHull_subset_of_openFace_subset hdw).trans
          (convexHull_mono (Finset.coe_subset.2 (by grind))))⟩
    refine ⟨_, mem_carriedBy.2 ⟨hd, hdw⟩, hd2, hjm, ?_⟩
    rw [hsupN _ he _ hdT, Finset.sup_insert, Finset.sup_singleton,
      (hNe _ he).2.1 w (by simp) j hj.le, (hNe _ he).2.1 w (by simp) (j + 1) hj,
      crossCount_succ, if_pos hjm, hjc]
    exact (max_eq_right (Nat.le_succ _)).trans (by omega)
  · rw [← hk w hw, crossCount]
    symm
    refine Finset.card_bij (fun j _ ↦ ({q w j, q w (j + 1)} : Finset E)) (fun j hj ↦ ?_)
      (fun i hi j hj hij ↦ eq_of_seq_pair_eq (hq w hw).injOn
        (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)
        (Finset.mem_range.1 (Finset.mem_filter.1 hj).1) hij) (fun d hd ↦ ?_)
    · obtain ⟨hj, hjm⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_filter.2
        ((hcarried w hw _).2 ⟨⟨j, Finset.mem_range.1 hj, rfl⟩, hjm⟩)
    · obtain ⟨⟨j, hj, rfl⟩, hm⟩ := (hcarried w hw d).1 (Finset.mem_filter.1 hd)
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hm⟩, rfl⟩
  · have hw := mem_vertices.2 ⟨t₀, ht₀, hw₀⟩
    have ht₀' := ht₀
    simp only [baseTriangles, Finset.mem_filter, Set.Finite.mem_toFinset] at ht₀'
    have hwf : {w₀} ∈ K₀.faces := K₀.down_closed ht₀'.1 (Finset.singleton_subset_iff.2 hw₀)
      (Finset.singleton_nonempty _)
    have hwA : w₀ ∈ A ↔ pos := h.mem_posVertices_iff_of_carrier
      (singleton_mem_of_isSubdivision h.subdivision hwf) hwf
      (by simpa using (hK₀.segment_mem hw).2) subset_rfl (Finset.mem_singleton_self _)
    have hvA : v ∉ A := fun hv ↦ by
      have := (mem_posVertices.1 hv).2
      linarith [h.vertex_neg]
    rw [show k = crossCount A (q w₀) (m w₀) from rfl, odd_crossCount_iff, (hq w₀ hw).start,
      (hq w₀ hw).last]
    tauto

end IsSignedSubdivision

end Canon.Ends
