/-
The Euler characteristic and the connectedness of the level and of the base as sets.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Complex
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.LevelSphere
import Canon.Other.Proofs.Lemmas.Manifold.PL.LevelEuler

/-!
# Levels and bases as polyhedra

Triangles realised on affinely independent points and meeting in common faces fill a polyhedron
whose Euler characteristic is that of the triangles, and for a surface it is connected exactly
when they are.  This applies to the cuts of the level of a signed subdivision and to the
triangles of the base of a cone on a surface.

## Main results

* `Canon.Ends.hasPLEulerChar_of_realised`, `isConnected_iff_of_realised`: realised triangles.
* `Canon.Ends.hasPLEulerChar_levelSet`, `isConnected_levelSurface_iff`: the level.
* `Canon.Ends.hasPLEulerChar_baseSet`, `isConnected_baseSet`: the base.
-/

noncomputable section

open Set Geometry
open Canon.TriangleSurface

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Realised

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)} {g : α → E}

/-- The alternating count of the nonempty subsets of some triangles is their Euler
characteristic. -/
theorem sum_simplices_eq_eulerChar (h3 : ∀ t ∈ T, t.card = 3) :
    ∑ s ∈ simplices T, (-1 : ℤ) ^ (s.card - 1) = eulerChar T := by
  have hle : ∀ s ∈ simplices T, s.card ∈ ({1, 2, 3} : Finset ℕ) := fun s hs ↦ by
    obtain ⟨hne, t, ht, hst⟩ := mem_simplices.1 hs
    have := Finset.card_le_card hst
    have := hne.card_pos
    rw [h3 t ht] at *
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hle fun s : Finset α ↦ (-1 : ℤ) ^ (s.card - 1)]
  have key : ∀ k : ℕ, (∑ s ∈ (simplices T).filter (fun s ↦ s.card = k),
      (-1 : ℤ) ^ (s.card - 1)) =
      (-1) ^ (k - 1) * ((simplices T).filter (fun s ↦ s.card = k)).card := fun k ↦ by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.1 hs).2]
  simp only [key, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, not_false_eq_true, Nat.reduceEqDiff, or_self]
  have h1 : (simplices T).filter (fun s ↦ s.card = 1) = (vertices T).image ({·}) := by
    ext s
    simp only [Finset.mem_filter, mem_simplices, Finset.mem_image, mem_vertices, Finset.card_eq_one]
    constructor
    · rintro ⟨⟨-, t, ht, hst⟩, a, rfl⟩
      exact ⟨a, ⟨t, ht, Finset.singleton_subset_iff.1 hst⟩, rfl⟩
    · rintro ⟨a, ⟨t, ht, hat⟩, rfl⟩
      exact ⟨⟨Finset.singleton_nonempty a, t, ht, Finset.singleton_subset_iff.2 hat⟩, a, rfl⟩
  have h2 : (simplices T).filter (fun s ↦ s.card = 2) = edges T := by
    ext s
    simp only [Finset.mem_filter, mem_simplices, edges, Finset.mem_biUnion, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨_, t, ht, hst⟩, hc⟩ ↦ ⟨t, ht, hst, hc⟩,
      fun ⟨t, ht, hst, hc⟩ ↦ ⟨⟨Finset.card_pos.1 (by omega), t, ht, hst⟩, hc⟩⟩
  have h3' : (simplices T).filter (fun s ↦ s.card = 3) = T := by
    ext s
    simp only [Finset.mem_filter, mem_simplices]
    refine ⟨fun ⟨⟨_, t, ht, hst⟩, hc⟩ ↦ ?_,
      fun hs ↦ ⟨⟨Finset.card_pos.1 (by rw [h3 s hs]; omega), s, hs, subset_rfl⟩, h3 s hs⟩⟩
    rwa [Finset.eq_of_subset_of_card_le hst (by rw [h3 t ht, hc])]
  rw [h1, h2, h3', Finset.card_image_of_injective _ Finset.singleton_injective, eulerChar]
  ring

variable [DecidableEq E]

/-- Realised triangles fill a polyhedron with their Euler characteristic. -/
theorem hasPLEulerChar_of_realised (h3 : ∀ t ∈ T, t.card = 3)
    (hind : ∀ t ∈ T, AffineIndependent ℝ fun x : t ↦ g x)
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (g '' s) ∩ convexHull ℝ (g '' t) ⊆
      convexHull ℝ (g '' ↑(s ∩ t))) :
    HasPLEulerChar (⋃ t ∈ T, convexHull ℝ (g '' t)) (eulerChar T) := by
  obtain ⟨L, hL⟩ := exists_complex_of_realised hind hint
  have hr := injOn_vertices hind hint
  have hmem : ∀ u ∈ (simplices T).image (Finset.image g), u ∈ L.faces := fun u hu ↦ by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨hne, t, ht, hst⟩ := mem_simplices.1 hs
    exact L.down_closed (hL t ht (hne.mono hst)) (Finset.image_subset_image hst) (hne.image g)
  have hdown : ∀ u ∈ (simplices T).image (Finset.image g), ∀ w ⊆ u, w.Nonempty →
      w ∈ (simplices T).image (Finset.image g) := fun u hu w hw hne ↦ by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨-, t, ht, hst⟩ := mem_simplices.1 hs
    obtain ⟨r, hrs, rfl⟩ := Finset.subset_image_iff.1 hw
    exact Finset.mem_image.2 ⟨r, mem_simplices.2
      ⟨Finset.image_nonempty.1 hne, t, ht, (Finset.coe_subset.1 hrs).trans hst⟩, rfl⟩
  refine ⟨
    { faces := ↑((simplices T).image (Finset.image g))
      isRelLowerSet_faces := fun u hu ↦
        ⟨L.nonempty_of_mem_faces (hmem u hu), fun w hw hne ↦
          Finset.mem_coe.2 (hdown u (Finset.mem_coe.1 hu) w hw hne)⟩
      indep := fun hu ↦ L.indep (hmem _ hu)
      inter_subset_convexHull := fun hu hw ↦
        L.inter_subset_convexHull (hmem _ hu) (hmem _ hw) },
    Finset.finite_toSet _, ?_, ?_⟩
  · ext x
    simp only [SimplicialComplex.mem_space_iff, Finset.mem_coe, Finset.mem_image, mem_iUnion₂]
    constructor
    · rintro ⟨u, ⟨s, hs, rfl⟩, hx⟩
      obtain ⟨-, t, ht, hst⟩ := mem_simplices.1 hs
      rw [Finset.coe_image] at hx
      exact ⟨t, ht, convexHull_mono (image_mono (Finset.coe_subset.2 hst)) hx⟩
    · rintro ⟨t, ht, hx⟩
      exact ⟨t.image g, ⟨t, mem_simplices.2
        ⟨Finset.card_pos.1 (by rw [h3 t ht]; omega), t, ht, subset_rfl⟩, rfl⟩,
        by rwa [Finset.coe_image]⟩
  · have hsub : ∀ s ∈ simplices T, (s : Set α) ⊆ (vertices T : Set α) := fun s hs x hx ↦ by
      obtain ⟨-, t, ht, hst⟩ := mem_simplices.1 hs
      exact mem_vertices.2 ⟨t, ht, hst hx⟩
    have key : InjOn (Finset.image g) (simplices T : Set (Finset α)) := fun s hs s' hs' he ↦ by
      refine Finset.coe_injective ((hr.image_eq_image_iff (hsub s hs) (hsub s' hs')).1 ?_)
      rw [← Finset.coe_image, ← Finset.coe_image, he]
    rw [← sum_simplices_eq_eulerChar h3]
    rw [Finset.finite_toSet_toFinset]
    rw [Finset.sum_image key]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.card_image_of_injOn (hr.mono (hsub s hs))]

omit [DecidableEq E] in
/-- A realised surface is connected exactly when its triangles are. -/
theorem isConnected_iff_of_realised (hS : IsSurface T)
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (g '' s) ∩ convexHull ℝ (g '' t) ⊆
      convexHull ℝ (g '' ↑(s ∩ t))) :
    TriangleSurface.IsConnected T ↔ _root_.IsConnected (⋃ t ∈ T, convexHull ℝ (g '' t)) := by
  have hne : ∀ t ∈ T, (convexHull ℝ (g '' (t : Set α))).Nonempty := fun t ht ↦
    ((Finset.coe_nonempty.2 (Finset.card_pos.1 (by rw [hS.card_eq t ht]; omega))).image g).mono
      (subset_convexHull ℝ _)
  constructor
  · rintro ⟨hT, hj⟩
    refine IsConnected.biUnion_of_reflTransGen (t := (T : Set (Finset α))) hT
      (fun t ht ↦ ⟨hne t ht, (convex_convexHull ℝ _).isPreconnected⟩) fun s hs t ht ↦ ?_
    refine Relation.ReflTransGen.mono (fun a b hab ↦ ?_) _ _ (hj s hs t ht)
    obtain ⟨ha, -, e, he, -, hea, heb⟩ := hab
    obtain ⟨r, -, her⟩ := Finset.mem_biUnion.1 he
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < e.card by
      rw [(Finset.mem_powersetCard.1 her).2]; omega)
    exact ⟨⟨g x, subset_convexHull ℝ _ ⟨x, hea hx, rfl⟩, subset_convexHull ℝ _ ⟨x, heb hx, rfl⟩⟩,
      ha⟩
  · rintro ⟨⟨x₀, hx₀⟩, hpre⟩
    obtain ⟨s, hs, -⟩ := mem_iUnion₂.1 hx₀
    classical
    let A := T.filter fun t ↦ Relation.ReflTransGen (Adj T fun _ ↦ True) s t
    let B := T.filter fun t ↦ ¬ Relation.ReflTransGen (Adj T fun _ ↦ True) s t
    suffices hB : B = ∅ by
      refine ⟨⟨s, hs⟩, fun a ha b hb ↦ ?_⟩
      have hall : ∀ t ∈ T, Relation.ReflTransGen (Adj T fun _ ↦ True) s t := fun t ht ↦
        by_contra fun h ↦ by
          have : t ∈ B := Finset.mem_filter.2 ⟨ht, h⟩
          simp [hB] at this
      have : Std.Symm (Adj T fun _ : Finset α ↦ True) :=
        ⟨fun a b ⟨h1, h2, e, h3, h4, h5, h6⟩ ↦ ⟨h2, h1, e, h3, h4, h6, h5⟩⟩
      exact ((Relation.ReflTransGen.stdSymm).symm _ _ (hall a ha)).trans
        (hall b hb)
    by_contra hB
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 hB
    have hcl : ∀ C : Finset (Finset α), IsClosed (⋃ t ∈ C, convexHull ℝ (g '' (t : Set α))) :=
      fun C ↦ C.finite_toSet.isClosed_biUnion fun t _ ↦
        (t.finite_toSet.image g).isClosed_convexHull ℝ
    obtain ⟨x, -, hxA, hxB⟩ := isPreconnected_closed_iff.1 hpre _ _ (hcl A) (hcl B)
      (iUnion₂_subset fun t ht y hy ↦ (em (Relation.ReflTransGen (Adj T fun _ ↦ True) s t)).imp
        (fun h ↦ mem_iUnion₂.2 ⟨t, Finset.mem_filter.2 ⟨ht, h⟩, hy⟩)
        fun h ↦ mem_iUnion₂.2 ⟨t, Finset.mem_filter.2 ⟨ht, h⟩, hy⟩)
      (by
        obtain ⟨y, hy⟩ := hne s hs
        exact ⟨y, mem_iUnion₂.2 ⟨s, hs, hy⟩,
          mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hs, .refl⟩, hy⟩⟩)
      (by
        obtain ⟨y, hy⟩ := hne b (Finset.mem_filter.1 hb).1
        exact ⟨y, mem_iUnion₂.2 ⟨b, (Finset.mem_filter.1 hb).1, hy⟩, mem_iUnion₂.2 ⟨b, hb, hy⟩⟩)
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hxA
    obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 hxB
    rw [Finset.mem_filter] at ht hr
    obtain ⟨_, p, hp, rfl⟩ :=
      convexHull_nonempty_iff.1 ⟨x, hint t ht.1 r hr.1 ⟨hxt, hxr⟩⟩
    obtain ⟨hpt, hpr⟩ := Finset.mem_inter.1 (Finset.mem_coe.1 hp)
    exact hr.2 (ht.2.trans (Relation.ReflTransGen.mono
      (fun a b ⟨h1, h2, e, h3, _, h4, h5⟩ ↦ ⟨h1, h2, e, h3, trivial, h4, h5⟩) _ _
      (hS.star_connected p t ht.1 hpt r hr.1 hpr)))

end Realised

section Cone

variable [FiniteDimensional ℝ E] [LinearOrder E] {K₀ K : SimplicialComplex ℝ E} {v : E}
  {P : E → ℝ} {pos : Prop}

/-- The level has the Euler characteristic of its surface of cuts. -/
theorem hasPLEulerChar_levelSet (hK₀ : IsConeOnSurface K₀ v)
    (h : IsSignedSubdivision K₀ K v P pos) :
    HasPLEulerChar (levelSet K P) (eulerChar (levelSurface K P h.finite)) := by
  obtain ⟨hind, hint⟩ := frontier_realised h.finite h.ne_zero
  rw [← iUnion_frontier_eq_levelSet h.finite h.ne_zero
    fun s hs ↦ hK₀.exists_topFace h.subdivision h.finite hs]
  exact hasPLEulerChar_of_realised (fun Y hY ↦ card_of_mem_frontier hY) hind hint

/-- The surface of cuts is connected exactly when the level is. -/
theorem isConnected_levelSurface_iff (hK₀ : IsConeOnSurface K₀ v)
    (h : IsSignedSubdivision K₀ K v P pos) :
    TriangleSurface.IsConnected (levelSurface K P h.finite) ↔
      _root_.IsConnected (levelSet K P) := by
  obtain ⟨-, hint⟩ := frontier_realised h.finite h.ne_zero
  rw [← iUnion_frontier_eq_levelSet h.finite h.ne_zero
    fun s hs ↦ hK₀.exists_topFace h.subdivision h.finite hs]
  exact isConnected_iff_of_realised (h.isSurface_levelSurface hK₀) hint

omit [FiniteDimensional ℝ E] in
/-- The base is the union of its triangles, which are realised by their vertices. -/
theorem baseTriangles_realised (hK₀ : IsConeOnSurface K₀ v) :
    (∀ t ∈ baseTriangles K₀ v hK₀.finite, AffineIndependent ℝ fun x : t ↦ id (x : E)) ∧
      (∀ s ∈ baseTriangles K₀ v hK₀.finite, ∀ t ∈ baseTriangles K₀ v hK₀.finite,
        convexHull ℝ (id '' (s : Set E)) ∩ convexHull ℝ (id '' (t : Set E)) ⊆
          convexHull ℝ (id '' (↑(s ∩ t) : Set E))) ∧
      ⋃ t ∈ baseTriangles K₀ v hK₀.finite, convexHull ℝ (id '' (t : Set E)) = baseSet K₀ v := by
  classical
  have hmem : ∀ t ∈ baseTriangles K₀ v hK₀.finite, t ∈ K₀.faces ∧ v ∉ t := fun t ht ↦ by
    simp only [baseTriangles, Finset.mem_filter, Finite.mem_toFinset] at ht
    exact ⟨ht.1, ht.2.1⟩
  refine ⟨fun t ht ↦ K₀.indep (hmem t ht).1, fun s hs t ht ↦ ?_, ?_⟩
  · simp only [image_id, Finset.coe_inter]
    exact K₀.inter_subset_convexHull (hmem s hs).1 (hmem t ht).1
  · simp only [image_id]
    refine Subset.antisymm (iUnion₂_subset fun t ht ↦ subset_biUnion_of_mem (u := fun s : Finset E ↦
      convexHull ℝ (s : Set E)) (s := {r ∈ K₀.faces | v ∉ r}) (hmem t ht)) ?_
    refine iUnion₂_subset fun s hs ↦ ?_
    obtain ⟨t, ht, hst⟩ := hK₀.exists_triangle s hs.1 hs.2
    exact (convexHull_mono (Finset.coe_subset.2 hst)).trans
      (subset_biUnion_of_mem (u := fun s : Finset E ↦ convexHull ℝ (s : Set E)) ht)

omit [FiniteDimensional ℝ E] in
/-- The base has the Euler characteristic of its triangles. -/
theorem hasPLEulerChar_baseSet (hK₀ : IsConeOnSurface K₀ v) :
    HasPLEulerChar (baseSet K₀ v) (eulerChar (baseTriangles K₀ v hK₀.finite)) := by
  obtain ⟨hind, hint, hU⟩ := baseTriangles_realised hK₀
  rw [← hU]
  exact hasPLEulerChar_of_realised hK₀.isSurface.card_eq hind hint

omit [FiniteDimensional ℝ E] in
/-- The base is connected. -/
theorem isConnected_baseSet (hK₀ : IsConeOnSurface K₀ v) :
    _root_.IsConnected (baseSet K₀ v) := by
  obtain ⟨-, hint, hU⟩ := baseTriangles_realised hK₀
  rw [← hU]
  exact (isConnected_iff_of_realised hK₀.isSurface hint).1 hK₀.isConnected

end Cone

end Canon.Ends
