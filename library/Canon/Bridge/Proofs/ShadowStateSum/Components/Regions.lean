/-
Regions and line fields of a shadow in two pieces.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Realised
import Canon.Bridge.Proofs.ShadowStateSum.Components.Split
import Canon.Topology.PiecewiseLinear.Shadow.Gleam
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.FacetConnected
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Pieces

/-!
# Shadows in two pieces

The models of the points of a simple polyhedron and the cubes of charts are connected, so when two
disjoint closed sets cover a manifold with a shadow in it, the part of the shadow in either set is
a shadow there, with the same regions, each carrying the same line fields.

## Main results

* `Canon.ShadowRow.IsSplit.isFlatSimpleSubpolyhedron`: the shadows of the pieces.
* `Canon.ShadowRow.IsSplit.discPoints_inter`, `Canon.ShadowRow.IsSplit.regionAt_inter`: regions.
* `Canon.ShadowRow.IsSplit.isPositiveCube`: positive cubes of a piece.
* `Canon.ShadowRow.IsSplit.exists_regionLineField`: line fields.
-/

open Set Geometry Geometry.SimplicialComplex Canon Canon.GluingSpines Topology Filter SpineModel

noncomputable section

namespace Canon.ShadowRow

/-- The three models are connected. -/
theorem isPreconnected_model {m : Set (Fin 3 → ℝ)}
    (hm : m ∈ ({disc, tripleLine, vertexCone} : Set _)) : IsPreconnected m := by
  refine isPreconnected_of_forall 0 fun y hy => ⟨segment ℝ 0 y, ?_, left_mem_segment ℝ 0 y,
    right_mem_segment ℝ 0 y, (convex_segment 0 y).isPreconnected⟩
  rw [segment_eq_image]
  rintro _ ⟨c, ⟨hc0, hc1⟩, rfl⟩
  simp only [smul_zero, zero_add]
  rcases hm with rfl | rfl | rfl
  · obtain ⟨h2, h0, h1⟩ := hy
    refine ⟨by simp [h2], ?_, ?_⟩ <;>
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc0]
    exacts [mul_le_one₀ hc1 (abs_nonneg _) h0, mul_le_one₀ hc1 (abs_nonneg _) h1]
  · obtain ⟨t, k, s, ht, hs0, hs1, rfl⟩ := hy
    refine ⟨c * t, k, c * s, ?_, by positivity, mul_le_one₀ hc1 hs0 hs1,
      by rw [smul_add, smul_smul, smul_smul]⟩
    rw [abs_mul, abs_of_nonneg hc0]
    exact mul_le_one₀ hc1 (abs_nonneg _) ht
  · simp only [vertexCone, mem_iUnion] at hy ⊢
    obtain ⟨i, j, hij, hy⟩ := hy
    refine ⟨i, j, hij, ?_⟩
    exact (convex_convexHull ℝ _).smul_mem_of_zero_mem (subset_convexHull ℝ _ (by simp)) hy
      ⟨hc0, hc1⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P A B X : Set E}

omit [NormedSpace ℝ E] in
/-- A piece is a neighbourhood of its points in the whole. -/
theorem IsSplit.nhdsWithin_inter (h : IsSplit P A B) {x : E} (hxA : x ∈ A) :
    𝓝[P ∩ A] x = 𝓝[P] x := by
  refine le_antisymm (nhdsWithin_mono x inter_subset_left) ?_
  refine nhdsWithin_le_iff.2 (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (h.isClosed_right.isOpen_compl.mem_nhds
      (h.disjoint.notMem_of_mem_left hxA)))) fun y hy => ⟨hy.1, ?_⟩)
  exact (h.subset_union hy.1).resolve_right hy.2

/-- The kind of a point in the piece is its kind in the whole. -/
theorem IsSplit.isPLPointOfKind_inter (h : IsSplit X A B) {x : E} (hxA : x ∈ A)
    {m : Set (Fin 3 → ℝ)} (hm : m ∈ ({disc, tripleLine, vertexCone} : Set _)) :
    IsPLPointOfKind (X ∩ A) m x ↔ IsPLPointOfKind X m x := by
  refine ⟨fun ⟨f, hf, h0, hsub, hn⟩ => ⟨f, hf, h0, hsub.trans inter_subset_left,
    h.nhdsWithin_inter hxA ▸ hn⟩, fun ⟨f, hf, h0, hsub, hn⟩ => ⟨f, hf, h0,
      subset_inter hsub ?_, (h.nhdsWithin_inter hxA).symm ▸ hn⟩⟩
  exact h.subset_left ((isPreconnected_model hm).image f
    (HandleCalculus.Shadow.isPiecewiseAffineOn_of_isPLEmbeddingOn hf).1) hsub
    (h0 ▸ mem_image_of_mem f (by
      rcases hm with rfl | rfl | rfl
      · simp [disc]
      · exact ⟨0, 0, 0, by simp, le_rfl, zero_le_one, by simp⟩
      · exact mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨by decide,
          subset_convexHull ℝ _ (by simp)⟩⟩⟩)) hxA

/-- The disc points of a piece. -/
theorem IsSplit.discPoints_inter (h : IsSplit X A B) :
    discPoints (X ∩ A) = discPoints X ∩ A :=
  Set.ext fun _ => ⟨fun ⟨⟨hx, hxA⟩, hk⟩ =>
      ⟨⟨hx, (h.isPLPointOfKind_inter hxA (by simp)).1 hk⟩, hxA⟩,
    fun ⟨⟨hx, hk⟩, hxA⟩ => ⟨⟨hx, hxA⟩, (h.isPLPointOfKind_inter hxA (by simp)).2 hk⟩⟩

/-- A region with a point in a piece is the region of the piece. -/
theorem IsSplit.regionAt_inter (h : IsSplit X A B) {x : E} (hx : x ∈ discPoints X) (hxA : x ∈ A) :
    regionAt (X ∩ A) x = regionAt X x ∧ regionAt X x ⊆ A := by
  have hsub : discPoints X ⊆ X := fun _ hy => hy.1
  have hA : regionAt X x ⊆ A := h.subset_left isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans hsub) (mem_connectedComponentIn hx) hxA
  refine ⟨?_, hA⟩
  rw [regionAt, regionAt, h.discPoints_inter]
  exact Subset.antisymm (connectedComponentIn_mono x inter_subset_left)
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hx)
      (subset_inter (connectedComponentIn_subset _ _) hA))

variable [DecidableEq E] {W : SimplicialComplex ℝ E}

omit [DecidableEq E] in
/-- **The shadow of a piece.** -/
theorem IsSplit.isFlatSimpleSubpolyhedron (h : IsSplit W.space A B) (hXW : X ⊆ W.space)
    (hX : IsFlatSimpleSubpolyhedron X W.space) (hne : (X ∩ A).Nonempty)
    (hpoly : IsCompactPolyhedron (X ∩ A)) :
    IsFlatSimpleSubpolyhedron (X ∩ A) (restrict W A).space := by
  have hXs := h.mono hXW
  refine ⟨⟨hne, hpoly, fun x hx => ?_⟩, fun x hx => ?_⟩
  · exact (hX.1.2.2 x hx.1).imp (hXs.isPLPointOfKind_inter hx.2 (by simp)).2
      (Or.imp (hXs.isPLPointOfKind_inter hx.2 (by simp)).2
        (hXs.isPLPointOfKind_inter hx.2 (by simp)).2)
  obtain ⟨g, m, hm, hg, h0, hgW, hgn, hgX⟩ := hX.2 x hx.1
  have hcube : (0 : Fin 4 → ℝ) ∈ Icc (-1 : Fin 4 → ℝ) 1 := ⟨fun _ => by simp, fun _ => by simp⟩
  have hA : g '' Icc (-1) 1 ⊆ A := h.subset_left ((convex_Icc _ _).isPreconnected.image g
    (HandleCalculus.Shadow.isPiecewiseAffineOn_of_isPLEmbeddingOn hg).1) hgW
    (h0 ▸ mem_image_of_mem g hcube) hx.2
  rw [h.space_restrict, h.nhdsWithin_inter hx.2]
  exact ⟨g, m, hm, hg, h0, subset_inter hgW hA, hgn, fun p hp =>
    ⟨fun hp' => (hgX p hp).1 hp'.1, fun hp' => ⟨(hgX p hp).2 hp', hA (mem_image_of_mem g hp)⟩⟩⟩

/-- A positive cube inside a piece is positive for the orientation of the piece. -/
theorem IsSplit.isPositiveCube (h : IsSplit W.space A B) {oW : W.Orientation 4}
    {g : (Fin 4 → ℝ) → E} (hg : oW.IsPositiveCube g) (hA : g '' Icc (-1) 1 ⊆ A) :
    (restrictOrientation oW A).IsPositiveCube g := by
  classical
  obtain ⟨hPL, ⟨S, hS, hcov⟩, hpos⟩ := hg
  refine ⟨hPL, ⟨S.filter fun u => range u ⊆ A, fun u hu => ?_, fun x hx => ?_⟩,
    fun p c hp haff hc => hpos p c hp haff ?_⟩
  · obtain ⟨hu, huA⟩ := Finset.mem_filter.1 hu
    exact ⟨(hS u hu).1, (hS u hu).2, by simpa using huA⟩
  · obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 (hcov hx)
    have hxu' : x ∈ convexHull ℝ (↑(Finset.univ.image u) : Set E) := by simpa using hxu
    refine mem_biUnion (Finset.mem_filter.2 ⟨hu, ?_⟩) hxu
    simpa using (subset_convexHull ℝ _).trans
      (h.convexHull_subset_left (hS u hu).2 hxu' (hA hx))
  · obtain ⟨u, M, hu, h₁, h₂, h₃, h₄⟩ := hc
    exact ⟨u, M, ⟨hu.1, hu.2.1⟩, h₁, h₂, h₃, by rw [h₄, restrictOrientation_apply oW hu]⟩

omit [DecidableEq E] in
/-- An adapted chart at a point of a piece is one of the piece. -/
theorem IsSplit.isAdaptedChart (h : IsSplit W.space A B) {k : ℕ} {C : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → E} {x : Fin k → ℝ} {g : (Fin 4 → ℝ) → E} {N : Set (Fin k → ℝ)}
    (hg : IsAdaptedChart W.space X C f x g N) (hxA : f x ∈ A) :
    g '' Icc (-1) 1 ⊆ A ∧ IsAdaptedChart (restrict W A).space (X ∩ A) C f x g N := by
  obtain ⟨hPL, hgW, hgn, h0, hrest⟩ := hg
  have hcube : (0 : Fin 4 → ℝ) ∈ Icc (-1 : Fin 4 → ℝ) 1 := ⟨fun _ => by simp, fun _ => by simp⟩
  have hA : g '' Icc (-1) 1 ⊆ A := h.subset_left ((convex_Icc _ _).isPreconnected.image g
    (HandleCalculus.Shadow.isPiecewiseAffineOn_of_isPLEmbeddingOn hPL).1) hgW
    (h0 ▸ mem_image_of_mem g hcube) (h0.symm ▸ hxA)
  refine ⟨hA, ?_⟩
  rw [IsAdaptedChart, h.space_restrict, h.nhdsWithin_inter hxA]
  obtain ⟨hNC, hN, hinj, hpl, hX3⟩ := hrest
  exact ⟨hPL, subset_inter hgW hA, hgn, h0, hNC, hN, hinj, hpl, fun q hq hqX => hX3 q hq hqX.1⟩

/-- **The line fields of a piece.**  A line field of a region in a piece is one there, with the
same surface and gleam. -/
theorem IsSplit.exists_regionLineField (h : IsSplit W.space A B) (hXW : X ⊆ W.space)
    {oW : W.Orientation 4} {D : Set E} (L : RegionLineField oW X D) (hDX : D ⊆ X) (hD : D ⊆ A) :
    ∃ L' : RegionLineField (restrictOrientation oW A) (X ∩ A) D,
      L'.gleam = L.gleam ∧ L'.surface.eulerChar = L.surface.eulerChar := by
  classical
  set M := L.surface
  have hfin := L.surface_manifold.1
  have hcont : ContinuousOn L.map M.space :=
    (TetrahedralGluing.isPiecewiseAffineOn_of_isPLMap L.map_isPL (g := L.map) fun _ => rfl).1
  -- the surface goes into the piece
  have hA : ∀ y ∈ M.space, L.map y ∈ A := by
    intro y hy
    obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 hy
    obtain ⟨t, ht, hst, htc⟩ := HandleCalculus.exists_topFace L.surface_manifold hs
    obtain ⟨z, hz⟩ := openFace_nonempty (M.nonempty_of_mem_faces ht)
    have hzM : z ∈ M.space := M.convexHull_subset_space ht (openFace_subset_convexHull t hz)
    have hzint : z ∈ M.space \ (M.boundary 2).space := ⟨hzM, fun hzb => by
      obtain ⟨b, ⟨hb, u, -, hbu, huc, -⟩, hzb⟩ := SimplicialComplex.mem_space_iff.1 hzb
      have := Finset.card_le_card ((face_subset_of_mem ht hb hz hzb).trans hbu)
      omega⟩
    have hzX : L.map '' convexHull ℝ (t : Set _) ⊆ X := by
      rintro _ ⟨w, hw, rfl⟩
      have hwM := M.convexHull_subset_space ht hw
      by_cases hwb : w ∈ (M.boundary 2).space
      · exact (L.map_boundary hwb).1
      · exact hDX (L.map_interior.mapsTo ⟨hwM, hwb⟩)
    exact h.subset_left ((convex_convexHull ℝ _).isPreconnected.image _
      (hcont.mono (M.convexHull_subset_space ht))) (hzX.trans hXW)
      (mem_image_of_mem _ (openFace_subset_convexHull t hz)) (hD (L.map_interior.mapsTo hzint))
      (mem_image_of_mem _ (convexHull_mono (Finset.coe_subset.2 hst) hys))
  refine ⟨{
    ambientDim := L.ambientDim
    surface := M
    map := L.map
    singular := L.singular
    pair := L.pair
    index := L.index
    surface_manifold := L.surface_manifold
    map_isPL := L.map_isPL
    map_immersive := L.map_immersive
    map_interior := L.map_interior
    map_boundary := fun y hy => ⟨⟨(L.map_boundary hy).1, hA y
      ((iUnion₂_subset fun s hs => M.convexHull_subset_space hs.1) hy)⟩,
      fun hd => (L.map_boundary hy).2 ((h.mono hXW).discPoints_inter.subset hd).1⟩
    singular_interior := L.singular_interior
    isPushOffAt := fun y hy hys => ?_
    hasIndexAt := fun y hy => ?_ }, rfl, rfl⟩
  · obtain ⟨g, N, ε, a, b, hg, htwo, hε, hcab, hab, hpush⟩ := L.isPushOffAt y hy hys
    obtain ⟨hgA, hg'⟩ := h.isAdaptedChart hg (hA y hy)
    refine ⟨g, N, ε, a, b, hg', fun hyB => ?_, hε, hcab, hab, fun z hz s hs => ?_⟩
    · filter_upwards [htwo hyB, Ioc_mem_nhdsGT zero_lt_one] with δ hδ hδ1
      have hin : ∀ q : Fin 4 → ℝ, ‖q‖ ≤ δ → (g q ∈ X ∩ A ↔ g q ∈ X) := fun q hq =>
        ⟨fun hq' => hq'.1, fun hq' => ⟨hq', hgA (mem_image_of_mem g ⟨fun i =>
          (abs_le.1 ((norm_le_pi_norm q i).trans (hq.trans hδ1.2))).1, fun i =>
          (abs_le.1 ((norm_le_pi_norm q i).trans (hq.trans hδ1.2))).2⟩)⟩⟩
      convert hδ using 2 <;> (ext q; exact and_congr_right fun hq => and_congr_left' (hin q hq))
    · obtain ⟨ha, hb, hP, hna, hnb, hB, hnB⟩ := hpush z hz s hs
      exact ⟨ha, hb, hP, hna, hnb, fun hzB => ⟨⟨(hB hzB).1, hgA (mem_image_of_mem g ha)⟩,
        ⟨(hB hzB).2.1, hgA (mem_image_of_mem g hb)⟩, (hB hzB).2.2⟩,
        fun hzB => ⟨fun h' => (hnB hzB).1 h'.1, fun h' => (hnB hzB).2.1 h'.1, (hnB hzB).2.2⟩⟩
  · obtain ⟨g, N, r, hg, hpos, hr, hN, hdisc, hev⟩ := L.hasIndexAt y hy
    obtain ⟨hgA, hg'⟩ := h.isAdaptedChart hg (hA y (L.singular_interior hy).1)
    exact ⟨g, N, r, hg', h.isPositiveCube hpos hgA, hr, hN, hdisc, hev⟩

end Canon.ShadowRow

end
