/-
The boundary of a refinement mirrored on the surface at the other end of a map of boundaries.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Linear
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.ShortEdges

/-!
# Mirrored boundaries

Two placed surfaces have their boundaries matched linearly on each edge.  When an edge of one is
split at its midpoint, the edge of the other over it is split at its midpoint, with the anchor of
an end and the given value; a split off the boundary changes nothing there.

## Main definitions

* `LowDimensionalTopology.Tower.IsMirror`: a refinement of one surface with the boundary of a refinement of
  the other.

## Main results

* `LowDimensionalTopology.Tower.isMirror_refl`: the triangles themselves.
* `LowDimensionalTopology.Tower.IsMirror.exists_split`: **a split is mirrored**.
-/

open Set Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The boundary vertices after a split of a boundary edge. -/
theorem vertices_boundary_splitEdge {α : Type*} [DecidableEq α] {T : Finset (Finset α)}
    {a b p : α} (hsp : IsSplittable T a b p) (hb : ({a, b} : Finset α) ∈ boundary T) :
    TriangleSurface.vertices (boundary (splitEdge T a b p)) =
      insert p (TriangleSurface.vertices (boundary T)) := by
  ext v
  rw [hsp.boundary_splitEdge, if_pos hb]
  simp only [TriangleSurface.mem_vertices, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨e, ⟨-, he⟩ | rfl | rfl, hv⟩
    · exact .inr ⟨e, he, hv⟩
    all_goals
      rcases Finset.mem_insert.1 hv with rfl | hv
      exacts [.inl rfl, .inr ⟨_, hb, by simp [Finset.mem_singleton.1 hv]⟩]
  · rintro (rfl | ⟨e, he, hv⟩)
    · exact ⟨_, .inr (.inl rfl), by simp⟩
    by_cases hab : e = {a, b}
    · subst hab
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact ⟨{p, v}, .inr (.inl rfl), by simp⟩
      · obtain rfl := Finset.mem_singleton.1 hv
        exact ⟨{p, v}, .inr (.inr rfl), by simp⟩
    · exact ⟨e, .inl ⟨hab, he⟩, hv⟩

/-- The boundary edges after a split of a boundary edge: the old other ones, and the two from the
new vertex to the ends. -/
theorem pair_mem_boundary_splitEdge {α : Type*} [DecidableEq α] {T : Finset (Finset α)}
    {a b p : α} (hsp : IsSplittable T a b p) (hb : ({a, b} : Finset α) ∈ boundary T) :
    (∀ v, ({p, v} : Finset α) ∈ boundary (splitEdge T a b p) ↔ v = a ∨ v = b) ∧
      ∀ u v, u ≠ p → v ≠ p → (({u, v} : Finset α) ∈ boundary (splitEdge T a b p) ↔
        ({u, v} : Finset α) ≠ {a, b} ∧ ({u, v} : Finset α) ∈ boundary T) := by
  obtain ⟨hpa, hpb⟩ := hsp.ne_ends
  rw [hsp.boundary_splitEdge, if_pos hb]
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun v => ⟨fun h => ?_, ?_⟩, fun u v hu hv => or_iff_left fun h => ?_⟩
  · rcases h with ⟨-, h⟩ | h | h
    · exact absurd (TriangleSurface.mem_vertices.2 ⟨_, h, Finset.mem_insert_self p {v}⟩)
        fun hp => hsp.notMem (vertices_boundary_subset hp)
    · have : a ∈ ({p, v} : Finset α) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton, hpa.symm, false_or] at this
      exact .inl this.symm
    · have : b ∈ ({p, v} : Finset α) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton, hpb.symm, false_or] at this
      exact .inr this.symm
  · rintro (rfl | rfl)
    exacts [.inr (.inl rfl), .inr (.inr rfl)]
  · rcases h with h | h <;>
    · have : p ∈ ({u, v} : Finset α) := h ▸ by simp
      simp [hu.symm, hv.symm] at this

variable {V W G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [DecidableEq W] [Group G]

omit [DecidableEq V] in
/-- A segment is made of its two halves. -/
theorem convexHull_pair_eq_halves (x y : V) :
    convexHull ℝ ({x, y} : Set V) =
      convexHull ℝ {midpoint ℝ x y, x} ∪ convexHull ℝ {midpoint ℝ x y, y} := by
  refine Set.Subset.antisymm ?_ (Set.union_subset ?_ ?_)
  · rw [convexHull_pair, segment_eq_image_lineMap]
    rintro _ ⟨t, ht, rfl⟩
    have half : ∀ (a b : V) (c : ℝ), 0 ≤ c → c ≤ ⅟2 →
        AffineMap.lineMap a b c ∈ convexHull ℝ ({midpoint ℝ a b, a} : Set V) := by
      intro a b c h₀ h₁
      rw [Set.pair_comm, convexHull_pair, segment_eq_image_lineMap]
      refine ⟨2 * c, ⟨by linarith, by norm_num at h₁; linarith⟩, ?_⟩
      rw [midpoint, AffineMap.lineMap_lineMap_right,
        show 2 * c * (⅟2 : ℝ) = c by rw [invOf_eq_inv]; ring]
    rcases le_total t (⅟2 : ℝ) with h | h
    · exact .inl (half x y t ht.1 h)
    · refine .inr ?_
      have := half y x (1 - t) (by linarith [ht.2]) (by norm_num at h ⊢; linarith)
      rwa [AffineMap.lineMap_apply_one_sub, midpoint_comm y x] at this
  all_goals
    refine convexHull_min (fun z hz => ?_) (convex_convexHull ℝ _)
    rcases hz with rfl | hz
    · rw [convexHull_pair]
      exact midpoint_mem_segment x y
    · exact subset_convexHull ℝ _ (by simp [Set.mem_singleton_iff.1 hz])

omit [DecidableEq V] [DecidableEq W] in
/-- The extension keeps the midpoints of two points of one hull. -/
theorem linearExtend_midpoint {T : Finset (Finset V)} {h : V → W} {t : Finset V} {x y : V}
    (hT : HasUniqueWeights T) (ht : t ∈ T) (hx : x ∈ convexHull ℝ (t : Set V))
    (hy : y ∈ convexHull ℝ (t : Set V)) :
    linearExtend T h (midpoint ℝ x y) =
      midpoint ℝ (linearExtend T h x) (linearExtend T h y) := by
  obtain ⟨u, hu, rfl⟩ := mem_convexHull_iff_exists_weight.1 hx
  obtain ⟨v, hv, rfl⟩ := mem_convexHull_iff_exists_weight.1 hy
  have hw : IsWeight t (fun z => (⅟2 : ℝ) * u z + (⅟2 : ℝ) * v z) := by
    refine ⟨fun z => ?_, fun z hz => by simp [hu.support z hz, hv.support z hz], ?_⟩
    · have := hu.nonneg z
      have := hv.nonneg z
      simp only [invOf_eq_inv]
      positivity
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu.sum, hv.sum]
      norm_num
  rw [linearExtend_sum hT ht hu, linearExtend_sum hT ht hv, midpoint_eq_smul_add,
    midpoint_eq_smul_add, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [smul_smul, ← add_smul]
  exact linearExtend_sum hT ht hw

/-- The boundary of a refinement `T₁` of `T`, carried linearly to that of `S`, with the anchors
and values of its boundary vertices those of their images. -/
structure IsMirror (T : Finset (Finset V)) (h f : V → W) (S : Finset (Finset W)) (ρ : W → W)
    (ω : W → G) (T₁ : Finset (Finset V)) (ρ₁ : V → V) (ω₁ : V → G) : Prop where
  /-- The mirrored triangles are a surface. -/
  surface : IsSurface T₁
  /-- They are placed without overlap. -/
  placed : HasUniqueWeights T₁
  /-- They are connected. -/
  connected : IsConnected T₁
  /-- They have a boundary. -/
  boundary_nonempty : (boundary T₁).Nonempty
  /-- Each is anchored in an old triangle. -/
  anchored : IsAnchored T T₁ ρ₁
  /-- They carry the cocycles of the old triangles. -/
  carries : CarriesCocycles T T₁ ρ₁
  /-- Together they fill the old triangles. -/
  union : (⋃ t ∈ T₁, convexHull ℝ (t : Set V)) = ⋃ t ∈ T, convexHull ℝ (t : Set V)
  /-- Their number grows by the vertices at the other end. -/
  card_le : T₁.card ≤ T.card + 2 * (TriangleSurface.vertices S).card
  /-- The old vertices are kept. -/
  vertices_old : TriangleSurface.vertices T ⊆ TriangleSurface.vertices T₁
  /-- An inner vertex is old and stays. -/
  old : ∀ x ∈ TriangleSurface.vertices T₁, x ∉ TriangleSurface.vertices (boundary T₁) →
    x ∈ TriangleSurface.vertices T ∧ ρ₁ x = x ∧ ω₁ x = 1
  /-- An edge of the rim is inside an old edge of the rim. -/
  inside : ∀ e ∈ boundary T₁, ∃ e₀ ∈ boundary T, e.image ρ₁ ⊆ e₀ ∧
    convexHull ℝ (e : Set V) ⊆ convexHull ℝ (e₀ : Set V)
  /-- The rim as a set is the old one. -/
  rim : (⋃ e ∈ boundary T₁, convexHull ℝ (e : Set V)) = ⋃ e ∈ boundary T, convexHull ℝ (e : Set V)
  /-- The map of the rim is one to one on vertices. -/
  bijOn : Set.BijOn (linearExtend (boundary T) h) (TriangleSurface.vertices (boundary T₁))
    (TriangleSurface.vertices (boundary S))
  /-- Edges of the rim match those at the other end. -/
  edge : ∀ x ∈ TriangleSurface.vertices (boundary T₁),
    ∀ y ∈ TriangleSurface.vertices (boundary T₁), ({x, y} : Finset V) ∈ boundary T₁ ↔
      ({linearExtend (boundary T) h x, linearExtend (boundary T) h y} : Finset W) ∈ boundary S
  /-- On the rim the values agree with those at the other end. -/
  agree : ∀ x ∈ TriangleSurface.vertices (boundary T₁),
    f (ρ₁ x) = ρ (linearExtend (boundary T) h x) ∧ ω₁ x = ω (linearExtend (boundary T) h x)

/-- Triangles mirror the triangles at the other end. -/
theorem isMirror_refl {T : Finset (Finset V)} {R : Finset (Finset W)} {h f : V → W}
    (hT : IsSurface T) (hTc : IsConnected T) (hTb : (boundary T).Nonempty)
    (hTP : HasUniqueWeights T)
    (hbij : Set.BijOn h (TriangleSurface.vertices (boundary T))
      (TriangleSurface.vertices (boundary R)))
    (hedge : ∀ x ∈ TriangleSurface.vertices (boundary T),
      ∀ y ∈ TriangleSurface.vertices (boundary T),
        ({x, y} : Finset V) ∈ boundary T ↔ ({h x, h y} : Finset W) ∈ boundary R)
    (hf : ∀ x ∈ TriangleSurface.vertices (boundary T), f x = h x) :
    IsMirror T h f R id (1 : W → G) T id 1 := by
  have hH : ∀ x ∈ TriangleSurface.vertices (boundary T), linearExtend (boundary T) h x = h x := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := TriangleSurface.mem_vertices.1 hx
    exact linearExtend_apply (hasUniqueWeights_boundary hTP) he hxe
  exact
    { surface := hT
      placed := hTP
      connected := hTc
      boundary_nonempty := hTb
      anchored := fun s hs => ⟨s, hs, by simp, subset_rfl⟩
      carries := carriesCocycles_refl T
      union := rfl
      card_le := Nat.le_add_right _ _
      vertices_old := subset_rfl
      old := fun x hx _ => ⟨hx, rfl, rfl⟩
      inside := fun e he => ⟨e, he, by simp, subset_rfl⟩
      rim := rfl
      bijOn := hbij.congr fun x hx => (hH x hx).symm
      edge := fun x hx y hy => by rw [hH x hx, hH y hy]; exact hedge x hx y hy
      agree := fun x hx => ⟨(hf x hx).trans (hH x hx).symm, rfl⟩ }

variable {T : Finset (Finset V)} {h f : V → W} {S : Finset (Finset W)} {ρ : W → W} {ω : W → G}
  {T₁ : Finset (Finset V)} {ρ₁ : V → V} {ω₁ : V → G}

/-- **A split is mirrored.**  After a split at a midpoint on one side, with the anchor of an end
and a given value, the other side mirrors it again, split at most once. -/
theorem IsMirror.exists_split (hM : IsMirror T h f S ρ ω T₁ ρ₁ ω₁) (hTP : HasUniqueWeights T)
    (hS : IsSurface S) (hP : HasUniqueWeights S) {a b : W} (hab : a ≠ b)
    (he : ({a, b} : Finset W) ∈ edges S) (g : G) :
    ∃ (T₂ : Finset (Finset V)) (ρ₂ : V → V) (ω₂ : V → G),
      IsMirror T h f (splitEdge S a b (midpoint ℝ a b))
        (Function.update ρ (midpoint ℝ a b) (ρ a)) (Function.update ω (midpoint ℝ a b) g)
        T₂ ρ₂ ω₂ := by
  set p := midpoint ℝ a b with hp
  obtain ⟨hsp, -⟩ := hP.exists_split hS hab he
  have hpv : ∀ {z}, z ∈ TriangleSurface.vertices (boundary T₁) →
      linearExtend (boundary T) h z ≠ p := fun {z} hz e =>
    hsp.notMem (vertices_boundary_subset (hp ▸ e ▸ hM.bijOn.mapsTo hz))
  have hcard : (TriangleSurface.vertices (splitEdge S a b p)).card =
      (TriangleSurface.vertices S).card + 1 := by
    rw [hsp.vertices_splitEdge, Finset.card_insert_of_notMem hsp.notMem]
  by_cases hbd : ({a, b} : Finset W) ∈ boundary S
  swap
  · have hB : boundary (splitEdge S a b p) = boundary S := by
      rw [hsp.boundary_splitEdge, if_neg hbd]
    exact ⟨T₁, ρ₁, ω₁,
      { surface := hM.surface
        placed := hM.placed
        connected := hM.connected
        boundary_nonempty := hM.boundary_nonempty
        anchored := hM.anchored
        carries := hM.carries
        union := hM.union
        card_le := by have := hM.card_le; omega
        vertices_old := hM.vertices_old
        old := hM.old
        inside := hM.inside
        rim := hM.rim
        bijOn := hB ▸ hM.bijOn
        edge := by rw [hB]; exact hM.edge
        agree := fun z hz => by
          rw [Function.update_of_ne (hpv hz), Function.update_of_ne (hpv hz)]
          exact hM.agree z hz }⟩
  -- the edge over it
  obtain ⟨x, hx, hxa⟩ := hM.bijOn.surjOn
    (TriangleSurface.mem_vertices.2 ⟨_, hbd, Finset.mem_insert_self a {b}⟩)
  obtain ⟨y, hy, hyb⟩ := hM.bijOn.surjOn (TriangleSurface.mem_vertices.2
    ⟨_, hbd, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩)
  have hxy : ({x, y} : Finset V) ∈ boundary T₁ := (hM.edge x hx y hy).2 (by rwa [hxa, hyb])
  have hne : x ≠ y := fun e =>
    hab (hxa.symm.trans ((congrArg (linearExtend (boundary T) h) e).trans hyb))
  obtain ⟨hsp₁, hP₁, hU₁, hc₁⟩ :=
    hM.placed.exists_split hM.surface hne (boundary_subset_edges hxy)
  set q := midpoint ℝ x y with hq
  obtain ⟨e₀, he₀, hρe₀, hhull⟩ := hM.inside _ hxy
  have hxh := hhull (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_insert_self x {y})))
  have hyh := hhull (subset_convexHull ℝ _ (Finset.mem_coe.2
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))))
  have hHq : linearExtend (boundary T) h q = p := by
    rw [hq, linearExtend_midpoint (hasUniqueWeights_boundary hTP) he₀ hxh hyh, hxa, hyb]
  have hqne : ∀ {z}, z ∈ TriangleSurface.vertices T₁ → z ≠ q := fun {z} hz e =>
    hsp₁.notMem (e ▸ hz)
  have hV₂ := vertices_boundary_splitEdge hsp₁ hxy
  have hVS := vertices_boundary_splitEdge hsp hbd
  obtain ⟨hq₁, hold₁⟩ := pair_mem_boundary_splitEdge hsp₁ hxy
  obtain ⟨hpS, holdS⟩ := pair_mem_boundary_splitEdge hsp hbd
  refine ⟨splitEdge T₁ x y q, Function.update ρ₁ q (ρ₁ x), Function.update ω₁ q g,
    { surface := hsp₁.isSurface hM.surface
      placed := hP₁
      connected := hsp₁.isConnected hM.connected
      boundary_nonempty := ⟨_, (hq₁ x).2 (.inl rfl)⟩
      anchored := hM.anchored.split hsp₁
      carries := hM.carries.split hsp₁
      union := hU₁.trans hM.union
      card_le := by have := hM.card_le; omega
      vertices_old := by
        rw [hsp₁.vertices_splitEdge]
        exact hM.vertices_old.trans (Finset.subset_insert _ _)
      old := ?_, inside := ?_, rim := ?_, bijOn := ?_, edge := ?_, agree := ?_ }⟩
  · intro z hz hzb
    rw [hV₂, Finset.mem_insert, not_or] at hzb
    rw [hsp₁.vertices_splitEdge, Finset.mem_insert] at hz
    obtain ⟨h₁, h₂, h₃⟩ := hM.old z (hz.resolve_left hzb.1) hzb.2
    exact ⟨h₁, by rw [Function.update_of_ne hzb.1, h₂],
      by rw [Function.update_of_ne hzb.1, h₃]⟩
  · intro e he'
    rw [hsp₁.boundary_splitEdge, if_pos hxy] at he'
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton] at he'
    rcases he' with ⟨-, he'⟩ | he'
    · obtain ⟨e₁, he₁, hρ, hh⟩ := hM.inside e he'
      exact ⟨e₁, he₁, (Finset.image_congr fun z hz => Function.update_of_ne
        (hqne (vertices_boundary_subset (TriangleSurface.mem_vertices.2 ⟨e, he', hz⟩)))
          _ _).trans_subset hρ, hh⟩
    refine ⟨e₀, he₀, fun z hz => ?_, convexHull_min (fun z hz => ?_) (convex_convexHull ℝ _)⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz
      have hu' : u = q ∨ u = x ∨ u = y := by
        rcases he' with rfl | rfl <;> simp at hu <;> tauto
      rcases hu' with rfl | rfl | rfl
      · rw [Function.update_self]
        exact hρe₀ (Finset.mem_image_of_mem _ (Finset.mem_insert_self x {y}))
      · rw [Function.update_of_ne (hqne (vertices_boundary_subset hx))]
        exact hρe₀ (Finset.mem_image_of_mem _ (Finset.mem_insert_self u {y}))
      · rw [Function.update_of_ne (hqne (vertices_boundary_subset hy))]
        exact hρe₀ (Finset.mem_image_of_mem _
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)))
    · have hz' : z = q ∨ z = x ∨ z = y := by
        rcases he' with rfl | rfl <;> simp at hz <;> tauto
      rcases hz' with rfl | rfl | rfl
      exacts [(convex_convexHull ℝ _).midpoint_mem hxh hyh, hxh, hyh]
  · rw [← hM.rim, hsp₁.boundary_splitEdge, if_pos hxy, Finset.set_biUnion_union,
      Finset.set_biUnion_insert, Finset.set_biUnion_singleton,
      show (⋃ e ∈ boundary T₁, convexHull ℝ (e : Set V)) =
        ⋃ e ∈ insert ({x, y} : Finset V) ((boundary T₁).erase {x, y}), convexHull ℝ (e : Set V) by
        rw [Finset.insert_erase hxy],
      Finset.set_biUnion_insert, Finset.coe_pair, Finset.coe_pair, Finset.coe_pair,
      convexHull_pair_eq_halves x y, ← hq, Set.union_comm]
  · rw [hV₂, hVS, Finset.coe_insert, Finset.coe_insert]
    have := hM.bijOn.insert (a := q) (by
      rw [hHq]; exact fun hm => hsp.notMem (vertices_boundary_subset hm))
    rwa [hHq] at this
  · intro u hu v hv
    rw [hV₂, Finset.mem_insert] at hu hv
    have hinj : ∀ {c d}, c ∈ TriangleSurface.vertices (boundary T₁) →
        d ∈ TriangleSurface.vertices (boundary T₁) →
          (c = d ↔ linearExtend (boundary T) h c = linearExtend (boundary T) h d) :=
      fun hc hd => (hM.bijOn.injOn.eq_iff hc hd).symm
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · refine iff_of_false (fun hb => ?_) fun hb => ?_ <;>
        simpa using (TriangleSurface.mem_edges.1 (boundary_subset_edges hb)).1
    · rw [hq₁, hHq, hpS, hinj hv hx, hinj hv hy, hxa, hyb]
    · rw [Finset.pair_comm, hq₁, Finset.pair_comm (linearExtend (boundary T) h u), hHq, hpS,
        hinj hu hx, hinj hu hy, hxa, hyb]
    · rw [hold₁ u v (hqne (vertices_boundary_subset hu)) (hqne (vertices_boundary_subset hv)),
        holdS _ _ (hpv hu) (hpv hv), hM.edge u hu v hv]
      refine and_congr_left fun _ => not_congr ?_
      simp only [← Finset.coe_inj, Finset.coe_pair, Set.pair_eq_pair_iff]
      rw [hinj hu hx, hinj hu hy, hinj hv hx,
        hinj hv hy, hxa, hyb]
  · intro z hz
    rw [hV₂, Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · rw [hHq, Function.update_self, Function.update_self, Function.update_self,
        Function.update_self, (hM.agree x hx).1, hxa]
      exact ⟨rfl, rfl⟩
    · rw [Function.update_of_ne (hqne (vertices_boundary_subset hz)),
        Function.update_of_ne (hqne (vertices_boundary_subset hz)),
        Function.update_of_ne (hpv hz), Function.update_of_ne (hpv hz)]
      exact hM.agree z hz

end LowDimensionalTopology.Tower
