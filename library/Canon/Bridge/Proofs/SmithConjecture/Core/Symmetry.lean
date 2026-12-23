/-
Maps affine on the faces of a symmetric complex, and their flows, commute with the symmetry.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.Setting
import Canon.Other.Proofs.Lemmas.Manifold.PL.CollarLevel

/-!
# The symmetry on maps affine on the faces

Let a linear map carry the faces of a complex to faces. The maps with invariant values at the
vertices, the flows across their levels and the means towards invariant parts of the boundary
commute with it. In a periodic polyhedron the fixed points fill open faces, so a point slid along
a flow is fixed exactly when the point is.

## Main results

* `SmithConjecture.vertexMap_symm`, `levelFlow_symm`, `towardPart_symm`: the equivariance.
* `SmithConjecture.IsPeriodicPolyhedron.apply_eq_iff`: fixed points and fixed vertices.
* `SmithConjecture.IsPeriodicPolyhedron.apply_levelFlow_eq_iff`: flows keep the axis.
* `SmithConjecture.IsPeriodicPolyhedron.image_eq_of_mapsTo`: invariant sets.
-/

open Set Function Topology Geometry
open scoped Classical

namespace SmithConjecture

open Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {K : SimplicialComplex ℝ E} {g : E ≃L[ℝ] E} {x : E}

/-- An open face is carried onto the open face of the image. -/
theorem apply_mem_openFace {s : Finset E} (hx : x ∈ openFace s) :
    g x ∈ openFace (s.image g) := by
  obtain ⟨w, hw, hw₁, rfl⟩ := hx
  refine ⟨fun b ↦ w (g.symm b), fun b hb ↦ ?_, ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    simpa using hw a ha
  · rw [Finset.sum_image g.injective.injOn]
    simpa using hw₁
  · rw [Finset.sum_image g.injective.injOn, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by simp

variable (hg : ∀ s ∈ K.faces, s.image g ∈ K.faces)
include hg

/-- A map affine on the faces, after the symmetry, has the moved values at the vertices. -/
theorem vertexMap_symm (hx : x ∈ K.space) (f : E → F) :
    vertexMap K f (g x) = vertexMap K (f ∘ g) x := by
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hx
  obtain ⟨w, hw, hw₁, rfl⟩ := hxs
  have hxs : ∑ v ∈ s, w v • v ∈ openFace s := ⟨w, hw, hw₁, rfl⟩
  have hgs := hg s hs
  have hgx := apply_mem_openFace (g := g) hxs
  rw [vertexMap_eq_sum hgs (openFace_subset_convexHull _ hgx),
    vertexMap_eq_sum hs (openFace_subset_convexHull _ hxs), Finset.sum_image g.injective.injOn]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hsum : g (∑ y ∈ s, w y • y) = ∑ b ∈ s.image g, w (g.symm b) • b := by
    rw [Finset.sum_image g.injective.injOn, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by simp
  have hw' : ∀ b ∈ s.image g, 0 < w (g.symm b) := fun b hb ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    simpa using hw a ha
  have hw₁' : ∑ b ∈ s.image g, w (g.symm b) = 1 := by
    rw [Finset.sum_image g.injective.injOn]
    simpa using hw₁
  rw [bary_eq_of_pos hs hw hw₁, if_pos hv, hsum, bary_eq_of_pos hgs hw' hw₁',
    if_pos (Finset.mem_image_of_mem g hv), ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- A map affine on the faces with invariant values at the vertices is invariant. -/
theorem vertexMap_symm_eq (hx : x ∈ K.space) {f : E → F}
    (hf : ∀ v, {v} ∈ K.faces → f (g v) = f v) : vertexMap K f (g x) = vertexMap K f x := by
  rw [vertexMap_symm hg hx]
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  rw [vertexMap_eq_sum hs hxs, vertexMap_eq_sum hs hxs]
  exact Finset.sum_congr rfl fun v hv ↦ by
    rw [comp_apply, hf v (K.down_closed hs (Finset.singleton_subset_iff.2 hv) (by simp))]

/-- A map affine on the faces with equivariant values at the vertices is equivariant. -/
theorem vertexMap_symm_apply (hx : x ∈ K.space) {f : E → E}
    (hf : ∀ v, {v} ∈ K.faces → f (g v) = g (f v)) :
    vertexMap K f (g x) = g (vertexMap K f x) := by
  rw [vertexMap_symm hg hx]
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  rw [vertexMap_eq_sum hs hxs, vertexMap_eq_sum hs hxs, map_sum]
  exact Finset.sum_congr rfl fun v hv ↦ by
    rw [comp_apply, map_smul,
      hf v (K.down_closed hs (Finset.singleton_subset_iff.2 hv) (by simp))]

/-- The flow across a level of invariant values commutes with the symmetry. -/
theorem levelFlow_symm {P : E → ℝ} (hP : ∀ v, {v} ∈ K.faces → P (g v) = P v) (hx : x ∈ K.space)
    (t : ℝ) : levelFlow K P (g x) t = g (levelFlow K P x t) := by
  have h1 : posWeight K P (g x) = posWeight K P x :=
    vertexMap_symm_eq hg hx fun v hv ↦ by rw [hP v hv]
  have h2 : posValue K P (g x) = posValue K P x :=
    vertexMap_symm_eq hg hx fun v hv ↦ by rw [hP v hv]
  have h3 : posSum K P (g x) = g (posSum K P x) :=
    vertexMap_symm_apply hg hx fun v hv ↦ by rw [hP v hv]; split_ifs <;> simp
  simp only [levelFlow, levelDirection, h1, h2, h3, vertexMap_symm_eq hg hx hP, map_add, map_smul,
    map_sub]

/-- The mean towards an invariant part commutes with the symmetry. -/
theorem towardPart_symm {B : Set E} (hB : ∀ v, {v} ∈ K.faces → (g v ∈ B ↔ v ∈ B))
    (hx : x ∈ K.space) : towardPart K B (g x) = g (towardPart K B x) := by
  simp only [towardPart]
  rw [vertexMap_symm_eq hg hx (f := fun v ↦ if v ∈ B then (1 : ℝ) else 0) fun v hv ↦ by
      simp [hB v hv],
    vertexMap_symm_apply hg hx (f := fun v ↦ if v ∈ B then v else 0) fun v hv ↦ by
      simp only [hB v hv]; split_ifs <;> simp,
    map_smul]

omit hg

namespace IsPeriodicPolyhedron

variable {p : ℕ}

/-- A point is fixed exactly when the vertices of its open face are. -/
theorem apply_eq_iff (h : IsPeriodicPolyhedron K g p) {s : Finset E} (hs : s ∈ K.faces)
    (hx : x ∈ openFace s) : g x = x ↔ ∀ v ∈ s, g v = v := by
  constructor
  · intro hgx v hv
    have hmem := apply_mem_openFace (g := g) hx
    rw [hgx] at hmem
    have he := face_eq_of_mem_openFace hs (h.image_mem s hs) hx hmem
    exact h.apply_eq_of_mem hs hv (he ▸ Finset.mem_image_of_mem g hv)
  · intro hv
    obtain ⟨w, -, -, rfl⟩ := hx
    rw [map_sum]
    exact Finset.sum_congr rfl fun v hv' ↦ by rw [map_smul, hv v hv']

/-- Points of one open face are fixed together. -/
theorem apply_eq_iff_apply_eq (h : IsPeriodicPolyhedron K g p) {s : Finset E} (hs : s ∈ K.faces)
    {y : E} (hx : x ∈ openFace s) (hy : y ∈ openFace s) : g x = x ↔ g y = y :=
  (h.apply_eq_iff hs hx).trans (h.apply_eq_iff hs hy).symm

/-- A point slid along a flow of a periodic polyhedron, or of a subcomplex of it, is fixed
exactly when the point is. -/
theorem apply_levelFlow_eq_iff (h : IsPeriodicPolyhedron K g p) {L : SimplicialComplex ℝ E}
    (hL : L.faces ⊆ K.faces) {Q : E → ℝ} {η t : ℝ} (hQ : ∀ s ∈ L.faces, ∀ v ∈ s, η ≤ |Q v|)
    (hx : x ∈ L.space) (hxη : |vertexMap L Q x| < η) (ht : |t| < η) :
    g (levelFlow L Q x t) = levelFlow L Q x t ↔ g x = x := by
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace L hx
  exact h.apply_eq_iff_apply_eq (hL hs) ((levelFlow_spec hQ hx hxη ht).1 s hs hxs) hxs

/-- A set kept by the symmetry is carried onto itself. -/
theorem image_eq_of_mapsTo (h : IsPeriodicPolyhedron K g p) {A : Set E} (hA : MapsTo g A A) :
    g '' A = A := by
  refine subset_antisymm hA.image_subset fun x hx ↦ ⟨g^[p - 1] x, hA.iterate _ hx, ?_⟩
  have := h.iterate_eq x
  rwa [← Nat.sub_add_cancel h.prime.one_lt.le, iterate_succ_apply'] at this

end IsPeriodicPolyhedron

end SmithConjecture
