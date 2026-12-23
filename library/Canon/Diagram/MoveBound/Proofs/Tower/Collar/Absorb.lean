/-
Absorbing an external collar vertex by vertex, with a count of affine pieces.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Collar.StarChart

/-!
# Absorbing an external collar

Let `K` be a finite complex of at most `n` faces whose space is a three-manifold with boundary.  For
a set of vertices of the boundary triangles the collar below the boundary has as height the sum of
the barycentric coordinates at the vertices of the set.  Adding one vertex is one push in the chart
of its star, so the collar of height one is carried onto the space by a bijection with boundedly
many pieces, the bottom by the projection.

## Main definitions

* `LowDimensionalTopology.Tower.boundarySet`: the union of the boundary triangles.
* `LowDimensionalTopology.Tower.weightOn`: the sum of the coordinates at the vertices of a set.
* `LowDimensionalTopology.Tower.pushPieces`: the pieces of one push.

## Main results

* `LowDimensionalTopology.Tower.exists_absorption`: **the absorption of the collar**.
-/

open Set
open Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E}

/-- The union of the boundary triangles. -/
def boundarySet (hK : K.faces.Finite) : Set E :=
  ⋃ t ∈ boundaryTriangles (topFaces hK 3), convexHull ℝ (t : Set E)

variable (K) in
/-- The sum of the coordinates at the vertices in `S`. -/
def weightOn (S : Finset E) : E → ℝ :=
  vertexMap K fun u => if u ∈ S then (1 : ℝ) else 0

/-- The pieces of one push in a complex with `n` faces in a space of dimension `d`. -/
def pushPieces (d n : ℕ) : ℕ :=
  25 * ((n + 1) * 3 ^ ((d + 20) * 16 ^ n)) *
    (1 + 4 * ((n + 1) * 3 ^ ((d + 20) * 16 ^ n)) * n) *
      ((n + 1) * 3 ^ ((d + 20) * 16 ^ n)) + 1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] in
/-- Collars of heights that agree below are equal. -/
theorem collared_congr {X B : Set E} {G G' : E → ℝ} (h : EqOn G G' B) :
    collared X B G = collared X B G' := by
  ext p
  refine or_congr Iff.rfl (and_congr_right fun hp => ?_)
  rw [h hp]

omit [FiniteDimensional ℝ E] in
/-- The weight on a face is the sum of the coordinates at its vertices in the set. -/
theorem weightOn_eq {t : Finset E} (ht : t ∈ K.faces) {x : E}
    (hx : x ∈ convexHull ℝ (t : Set E)) (S : Finset E) :
    weightOn K S x = ∑ u ∈ t ∩ S, bary K u x := by
  rw [weightOn, vertexMap_eq_sum ht hx, ← Finset.sum_ite_mem]
  simp

omit [FiniteDimensional ℝ E] in
/-- The weight is not negative. -/
theorem weightOn_nonneg {t : Finset E} (ht : t ∈ K.faces) {x : E}
    (hx : x ∈ convexHull ℝ (t : Set E)) (S : Finset E) : 0 ≤ weightOn K S x := by
  rw [weightOn_eq ht hx]
  exact Finset.sum_nonneg fun u _ => (bary_spec ht hx).1 u

omit [FiniteDimensional ℝ E] in
/-- A further vertex adds its coordinate. -/
theorem weightOn_insert {t : Finset E} (ht : t ∈ K.faces) {x : E}
    (hx : x ∈ convexHull ℝ (t : Set E)) {S : Finset E} {v : E} (hv : v ∉ S) :
    weightOn K (insert v S) x = weightOn K S x + bary K v x := by
  rw [weightOn_eq ht hx, weightOn_eq ht hx]
  by_cases hvt : v ∈ t
  · rw [Finset.inter_insert_of_mem hvt, Finset.sum_insert (by simp [hv]), add_comm]
  · rw [Finset.inter_insert_of_notMem hvt, (bary_spec ht hx).2.1 v hvt, add_zero]

/-- A map affine on each face has as many pieces as there are faces. -/
theorem hasPiecesOn_weightOn (hK : K.faces.Finite) {n : ℕ} (hn : hK.toFinset.card ≤ n)
    (S : Finset E) : HasPiecesOn n (weightOn K S) K.space := by
  choose g hg using fun t : hK.toFinset =>
    exists_affine_interpolation (K.indep (hK.mem_toFinset.1 t.2))
      (fun u => if u ∈ S then (1 : ℝ) else 0)
  refine HasPiecesOn.mono ⟨fun j => (g (hK.toFinset.equivFin.symm j) : E →ᵃ[ℝ] ℝ),
    fun x hx => ?_⟩ hn
  obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
  refine ⟨hK.toFinset.equivFin ⟨t, hK.mem_toFinset.2 ht⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact vertexMap_eq_affine ht hxt (hg ⟨t, hK.mem_toFinset.2 ht⟩)

omit [FiniteDimensional ℝ E] in
/-- The boundary triangles are faces. -/
theorem mem_faces_of_mem_boundaryTriangles (hK : K.faces.Finite) {t : Finset E}
    (ht : t ∈ boundaryTriangles (topFaces hK 3)) : t ∈ K.faces :=
  ((mem_boundaryTriangles_topFaces hK).1 ht).1

omit [FiniteDimensional ℝ E] in
/-- The union of the boundary triangles lies in the space. -/
theorem boundarySet_subset (hK : K.faces.Finite) : boundarySet hK ⊆ K.space :=
  iUnion₂_subset fun _ ht => K.convexHull_subset_space (mem_faces_of_mem_boundaryTriangles hK ht)

omit [FiniteDimensional ℝ E] in
/-- On the boundary the weight of all the boundary vertices is one. -/
theorem weightOn_vertices (hK : K.faces.Finite) {x : E} (hx : x ∈ boundarySet hK) :
    weightOn K (vertices (boundaryTriangles (topFaces hK 3))) x = 1 := by
  obtain ⟨t, ht, hx⟩ := mem_iUnion₂.1 hx
  have htK := mem_faces_of_mem_boundaryTriangles hK ht
  rw [weightOn_eq htK hx, Finset.inter_eq_left.2 fun u hu => mem_vertices.2 ⟨t, ht, hu⟩,
    (bary_spec htK hx).2.2.1]

/-- **The absorption of the collar.**  The collar with the weight of a set of boundary vertices as
height is carried onto the space by a bijection with boundedly many pieces, its bottom by the
projection. -/
theorem exists_absorption (hK : K.faces.Finite)
    (hM : IsTopologicalManifoldWithBoundary 3 K.space) {n : ℕ} (hn : hK.toFinset.card ≤ n)
    (S : Finset E) (hS : S ⊆ vertices (boundaryTriangles (topFaces hK 3))) :
    ∃ Ψ : E × ℝ → E × ℝ,
      HasPiecesOn (pushPieces (Module.finrank ℝ E) n ^ S.card) Ψ
        (collared K.space (boundarySet hK) (weightOn K S)) ∧
      ContinuousOn Ψ (collared K.space (boundarySet hK) (weightOn K S)) ∧
      BijOn Ψ (collared K.space (boundarySet hK) (weightOn K S))
        (collared K.space (boundarySet hK) fun _ => 0) ∧
      ∀ x ∈ boundarySet hK, Ψ (x, -weightOn K S x) = (x, 0) := by
  induction S using Finset.induction_on with
  | empty =>
    have hz : EqOn (weightOn K ∅) (fun _ => (0 : ℝ)) (boundarySet hK) := fun x hx => by
      obtain ⟨t, ht, hx⟩ := mem_iUnion₂.1 hx
      rw [weightOn_eq (mem_faces_of_mem_boundaryTriangles hK ht) hx]
      simp
    rw [collared_congr hz]
    exact ⟨id, (hasPiecesOn_affine (AffineMap.id ℝ (E × ℝ)) _).mono (by simp), continuousOn_id,
      bijOn_id _, fun x hx => by simp [hz hx]⟩
  | @insert v S hv ih =>
    obtain ⟨Φ, hΦK, hΦc, hΦ, hΦ0⟩ := ih ((Finset.subset_insert v S).trans hS)
    obtain ⟨t, ht, hvt⟩ := mem_vertices.1 (hS (Finset.mem_insert_self v S))
    set C := starAt hK v
    set R : Set E := ⋃ s ∈ hK.toFinset.filter (v ∉ ·), convexHull ℝ (s : Set E)
    set Br : Set E :=
      ⋃ s ∈ (boundaryTriangles (topFaces hK 3)).filter (v ∉ ·), convexHull ℝ (s : Set E)
    set Λ := boundaryStarAt hK v
    have hlink : (linkTriangles hK v).card ≤ n := by
      refine (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_))
      exact (Finset.card_filter_le _ _).trans hn
    obtain ⟨b, chart, e, hch, hchc, hchK, hinv, hec, heK, hh, hΛ⟩ :=
      exists_starChart hK hM ht hvt hlink
    have hhull : ∀ (F : Finset (Finset E)), IsClosed (⋃ s ∈ F, convexHull ℝ (s : Set E)) :=
      fun F => F.finite_toSet.isClosed_biUnion fun s _ => s.finite_toSet.isClosed_convexHull ℝ
    have hCc : IsClosed C :=
      (linkTriangles hK v).finite_toSet.isClosed_biUnion fun s _ =>
        (insert v s).finite_toSet.isClosed_convexHull ℝ
    have hX : C ∪ R = K.space := by
      refine Subset.antisymm (union_subset (iUnion₂_subset fun q hq =>
        K.convexHull_subset_space ((mem_linkTriangles hK).1 hq).2.1) (iUnion₂_subset fun s hs =>
          K.convexHull_subset_space (hK.mem_toFinset.1 (Finset.mem_filter.1 hs).1))) fun x hx => ?_
      obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
      by_cases hvs : v ∈ s
      · obtain ⟨q, hq, hsq⟩ := exists_topFace_superset_of_manifold hK hM hs
        obtain ⟨hqK, hqc⟩ := (mem_topFaces hK).1 hq
        refine Or.inl (mem_iUnion₂.2 ⟨q.erase v, (mem_linkTriangles hK).2
          ⟨Finset.notMem_erase v q, by rwa [Finset.insert_erase (hsq hvs)],
            by rw [Finset.card_erase_of_mem (hsq hvs), hqc]⟩, ?_⟩)
        rw [Finset.insert_erase (hsq hvs)]
        exact convexHull_mono (Finset.coe_subset.2 hsq) hxs
      · exact Or.inr (mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hK.mem_toFinset.2 hs, hvs⟩, hxs⟩)
    have hB : Λ ∪ Br = boundarySet hK := by
      simp only [Λ, Br, boundaryStarAt, boundarySet]
      rw [← Finset.set_biUnion_union, Finset.filter_union_filter_not_eq]
    have hR0 : ∀ x ∈ R, bary K v x = 0 := fun x hx => by
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
      obtain ⟨hs, hvs⟩ := Finset.mem_filter.1 hs
      exact (bary_spec (hK.mem_toFinset.1 hs) hxs).2.1 v hvs
    have hBrR : Br ⊆ R := iUnion₂_subset fun s hs => by
      obtain ⟨hs, hvs⟩ := Finset.mem_filter.1 hs
      exact subset_biUnion_of_mem (u := fun s : Finset E => convexHull ℝ (s : Set E))
        (Finset.mem_filter.2 ⟨hK.mem_toFinset.2 (mem_faces_of_mem_boundaryTriangles hK hs), hvs⟩)
    have hBX : Λ ∪ Br ⊆ K.space := hB ▸ boundarySet_subset hK
    have hΛC : Λ ⊆ C := fun x hx => (hΛ.subset hx).1
    obtain ⟨Ψ, hΨK, hΨc, hΨ, hΨ0⟩ := exists_collarPush (b := b) (N := _) (M := n)
      (F := weightOn K S) (δ := bary K v) hCc (hhull _) hBrR (hhull _) hch hchc hchK hinv hec heK
      (fun x hx => by rw [hh x hx.1, hR0 x hx.2]) hΛ
      ((isPiecewiseAffineOn_vertexMap hK _).1.mono hBX)
      (fun x hx => by
        obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (hB ▸ hx : x ∈ boundarySet hK)
        exact weightOn_nonneg (mem_faces_of_mem_boundaryTriangles hK hs) hxs S)
      ((hasPiecesOn_weightOn hK hn S).mono_set hBX)
      (fun x hx => (hh x (hΛC hx)).symm) (fun x hx => hR0 x (hBrR hx))
    rw [hX, hB] at hΨK hΨc hΨ
    rw [hB] at hΨ0
    have hadd : EqOn (weightOn K (insert v S)) (fun x => weightOn K S x + bary K v x)
        (boundarySet hK) := fun x hx => by
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
      exact weightOn_insert (mem_faces_of_mem_boundaryTriangles hK hs) hxs hv
    rw [collared_congr hadd]
    refine ⟨Φ ∘ Ψ, ?_, hΦc.comp hΨc hΨ.mapsTo, hΦ.comp hΨ, fun x hx => ?_⟩
    · rw [Finset.card_insert_of_notMem hv, pow_succ]
      exact hΦK.comp hΨK hΨ.mapsTo
    · rw [Function.comp_apply, hadd hx, hΨ0 x hx, hΦ0 x hx]

end LowDimensionalTopology.Tower
