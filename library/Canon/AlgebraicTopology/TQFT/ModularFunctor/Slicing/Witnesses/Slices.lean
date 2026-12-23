/-
The ball stored as a single tetrahedron as a 0-handle and as a cylinder.
-/
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Slicing.Witnesses.Cylinder
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Slicing.Witnesses.Ball
import Canon.Lemmas.ComplementaryLemmas.TetrahedronBall.Ends

/-!
# The ball as a 0-handle and as a cylinder

The closed unit ball, stored as a single tetrahedron, is a slice in two ways. From the empty
surface to its whole boundary it is a `0`-handle, with the function `radius`. From one disc of the
boundary to another it is a cylinder, with the function `cylinderHeight`, which has no critical
point between them. This file identifies the ends of the two slices with subcomplexes of
subdivisions of the boundary complex that are combinatorial surfaces with boundary.

## Main results

* `ComplementaryLemmas.TetrahedronBall.boundary_pl`: the boundary is the unit sphere.
* `ComplementaryLemmas.TetrahedronBall.preimage_radius_one`,
  `ComplementaryLemmas.TetrahedronBall.exists_complex_boundary`: the outgoing end of the `0`-handle.
* `ComplementaryLemmas.TetrahedronBall.preimage_cylinderHeight_zero`,
  `ComplementaryLemmas.TetrahedronBall.exists_complex_cylinderHeight_zero`: the incoming end of the
  cylinder.
* `ComplementaryLemmas.TetrahedronBall.preimage_cylinderHeight_one`,
  `ComplementaryLemmas.TetrahedronBall.exists_complex_cylinderHeight_one`: the outgoing end of the
  cylinder.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Manifold
open scoped Manifold ContDiff Topology

namespace ComplementaryLemmas.TetrahedronBall

/-- A point of the tetrahedron goes to the sphere when one of its coordinates vanishes. -/
theorem norm_toBall_eq_one_iff {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ complex.space) :
    ‖toBall p‖ = 1 ↔ ∃ i, p i = 0 := by
  have h := size_pos hp
  have h0 := ((mem_space p).1 hp).1
  have hl : ‖toBall p‖ = 1 ↔ least p = 0 := by
    rw [toBall, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      inv_mul_eq_one₀ (Real.sqrt_pos.2 h).ne', Real.sqrt_eq_iff_mul_self_eq h.le (norm_nonneg _),
      size, ← sq]
    constructor <;> intro h1 <;> linarith
  rw [hl]
  constructor
  · intro h1
    obtain ⟨i, hi⟩ := exists_eq_least p
    exact ⟨i, hi.trans h1⟩
  · rintro ⟨i, hi⟩
    exact le_antisymm (hi ▸ least_le p i) (le_least_iff.2 h0)

/-- The coordinates of the image of a point have the signs of those of its linear image. -/
theorem exists_pos_toBall_eq {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ complex.space) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, toBall p i = c * toSpace p i :=
  ⟨(√(size p))⁻¹, inv_pos.2 (Real.sqrt_pos.2 (size_pos hp)), fun _ => rfl⟩

/-! ### The boundary -/

/-- The boundary of the ball is the unit sphere. -/
theorem boundary_pl : pl.boundary = {x : ClosedBall 3 | ‖x.val‖ = 1} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (norm_toBall_eq_one_iff p.2).2 ((mem_space_boundary _).1 hp).2
  · intro hx
    obtain ⟨p, rfl⟩ := homeo.surjective x
    exact ⟨p, (mem_space_boundary _).2 ⟨p.2, (norm_toBall_eq_one_iff p.2).1 hx⟩, rfl⟩

/-- The squared distance from the centre, rescaled, is `1` exactly on the boundary. -/
theorem preimage_radius_one : radius ⁻¹' {1} = pl.boundary := by
  rw [boundary_pl]
  ext x
  have h := norm_nonneg x.val
  show (1 + ‖x.val‖ ^ 2) / 2 = 1 ↔ ‖x.val‖ = 1
  constructor
  · intro h1
    nlinarith
  · intro h1
    rw [h1]
    norm_num

/-- The squared distance from the centre, rescaled, is never `0`. -/
theorem preimage_radius_zero : radius ⁻¹' {0} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have h1 : (1 + ‖x.val‖ ^ 2) / 2 = 0 := hx
  nlinarith [sq_nonneg ‖x.val‖]

/-- The squared distance from the centre, rescaled, has values in `[0, 1]`. -/
theorem radius_mem_Icc (x : ClosedBall 3) : radius x ∈ Icc (0 : ℝ) 1 := by
  have h := norm_nonneg x.val
  have h1 := x.norm_val_le
  constructor
  · show 0 ≤ (1 + ‖x.val‖ ^ 2) / 2
    positivity
  · show (1 + ‖x.val‖ ^ 2) / 2 ≤ 1
    nlinarith

open scoped Classical in
/-- The boundary of the tetrahedron is a combinatorial surface. -/
theorem isCombinatorialManifold_boundary : (complex.boundary 3).IsCombinatorialManifold 2 := by
  rw [boundary_complex]
  exact (stdSimplexBoundary.isCombinatorialManifold 1).imageOfInjOn _ coords.injective

open scoped Classical in
/-- The whole boundary of the ball is an end: a combinatorial surface in a subdivision of the
boundary complex. -/
theorem exists_complex_boundary : ∃ T L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)),
    T.space = (complex.boundary 3).space ∧ (∀ t ∈ T.faces, ∃ s ∈ (complex.boundary 3).faces,
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 4))) ⊆
          convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 4)))) ∧ L ≤ T ∧
    L.IsCombinatorialManifoldWithBoundary 2 ∧
    pl.boundary = homeo '' {x | (x : EuclideanSpace ℝ (Fin 4)) ∈ L.space} :=
  ⟨complex.boundary 3, complex.boundary 3, rfl, fun t ht => ⟨t, ht, subset_rfl⟩, le_rfl,
    ⟨isCombinatorialManifold_boundary.1, fun v hv =>
      Or.inl (isCombinatorialManifold_boundary.2 v hv)⟩, rfl⟩

open scoped Classical in
/-- The empty set is an end. -/
theorem exists_complex_empty : ∃ T L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)),
    T.space = (complex.boundary 3).space ∧ (∀ t ∈ T.faces, ∃ s ∈ (complex.boundary 3).faces,
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 4))) ⊆
          convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 4)))) ∧ L ≤ T ∧
    L.IsCombinatorialManifoldWithBoundary 2 ∧
    (∅ : Set (ClosedBall 3)) = homeo '' {x | (x : EuclideanSpace ℝ (Fin 4)) ∈ L.space} := by
  refine ⟨complex.boundary 3, ⊥, rfl, fun t ht => ⟨t, ht, subset_rfl⟩, bot_le,
    ⟨Set.finite_empty, fun _ hv => (Set.notMem_empty _ hv).elim⟩, ?_⟩
  simp [SimplicialComplex.space_bot]

/-! ### The two discs -/

/-- The function of the cylinder is `0` exactly on the image of the face opposite to the first
vertex. -/
theorem preimage_cylinderHeight_zero :
    cylinderHeight ⁻¹' {0} = homeo '' {x | (x : EuclideanSpace ℝ (Fin 4)) ∈ face.space} := by
  have key : ∀ p : complex.space, cylinderHeight (homeo p) = 0 ↔
      (p : EuclideanSpace ℝ (Fin 4)) ∈ face.space := by
    rintro ⟨p, hp⟩
    rw [cylinderHeight_eq_zero_iff, val_homeo, norm_toBall_eq_one_iff hp, mem_space_face,
      and_iff_right hp]
    obtain ⟨c, hc, h⟩ := exists_pos_toBall_eq hp
    have h0 := ((mem_space p).1 hp).1
    have ht : ∀ i, toBall p 0 + toBall p 1 + toBall p 2 - toBall p i ≤ 0 ↔
        toSpace p 0 + toSpace p 1 + toSpace p 2 - toSpace p i ≤ 0 := by
      intro i
      rw [h, h, h, h, ← mul_add, ← mul_add, ← mul_sub]
      exact ⟨fun h1 => by nlinarith, fun h1 => by nlinarith⟩
    simp only [ht, Fin.forall_fin_succ, toSpace_apply]
    simp
    constructor
    · rintro ⟨⟨i, hi⟩, h1, h2, h3⟩
      have a0 := h0 0
      fin_cases i <;> simp at hi <;> linarith
    · intro h1
      have a1 := h0 1
      have a2 := h0 2
      have a3 := h0 3
      exact ⟨⟨0, h1⟩, by linarith, by linarith, by linarith⟩
  ext x
  constructor
  · intro hx
    obtain ⟨p, rfl⟩ := homeo.surjective x
    exact ⟨p, (key p).1 hx, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact (key p).2 hp

/-- The function of the cylinder is `1` exactly on the image of the corner at the first vertex. -/
theorem preimage_cylinderHeight_one :
    cylinderHeight ⁻¹' {1} = homeo '' {x | (x : EuclideanSpace ℝ (Fin 4)) ∈ corner.space} := by
  have key : ∀ p : complex.space, cylinderHeight (homeo p) = 1 ↔
      (p : EuclideanSpace ℝ (Fin 4)) ∈ corner.space := by
    rintro ⟨p, hp⟩
    rw [cylinderHeight_eq_one_iff, val_homeo, norm_toBall_eq_one_iff hp, mem_space_corner,
      and_iff_right hp]
    obtain ⟨c, hc, h⟩ := exists_pos_toBall_eq hp
    obtain ⟨h0, h1⟩ := (mem_space p).1 hp
    rw [Fin.sum_univ_four] at h1
    have a0 := h0 0
    have a1 := h0 1
    have a2 := h0 2
    have a3 := h0 3
    have ht : ∀ i, 0 ≤ toBall p i ↔ 0 ≤ toSpace p i := by
      intro i
      rw [h]
      exact mul_nonneg_iff_of_pos_left hc
    simp only [ht, Fin.forall_fin_succ, toSpace_apply]
    simp
    constructor
    · rintro ⟨⟨i, hi⟩, h2, h3, h4⟩
      fin_cases i <;> simp at hi
      · linarith
      · exact ⟨by linarith, 1, by decide, hi⟩
      · exact ⟨by linarith, 2, by decide, hi⟩
      · exact ⟨by linarith, 3, by decide, hi⟩
    · rintro ⟨h2, i, hi, hp0⟩
      exact ⟨⟨i, hp0⟩, by linarith, by linarith, by linarith⟩
  ext x
  constructor
  · intro hx
    obtain ⟨p, rfl⟩ := homeo.surjective x
    exact ⟨p, (key p).1 hx, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact (key p).2 hp

/-- The two ends of the cylinder lie in the boundary of the ball. -/
theorem preimage_cylinderHeight_union_subset :
    cylinderHeight ⁻¹' {0} ∪ cylinderHeight ⁻¹' {1} ⊆ pl.boundary := by
  rw [boundary_pl]
  rintro x (hx | hx)
  · exact ((cylinderHeight_eq_zero_iff x).1 hx).1
  · exact ((cylinderHeight_eq_one_iff x).1 hx).1

open scoped Classical in
/-- The incoming end of the cylinder is a combinatorial surface with boundary in a subdivision of
the boundary complex. -/
theorem exists_complex_cylinderHeight_zero : ∃ T L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)),
    T.space = (complex.boundary 3).space ∧ (∀ t ∈ T.faces, ∃ s ∈ (complex.boundary 3).faces,
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 4))) ⊆
          convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 4)))) ∧ L ≤ T ∧
    L.IsCombinatorialManifoldWithBoundary 2 ∧
    cylinderHeight ⁻¹' {0} = homeo '' {x | (x : EuclideanSpace ℝ (Fin 4)) ∈ L.space} :=
  ⟨complex.boundary 3, face, rfl, fun t ht => ⟨t, ht, subset_rfl⟩, face_le,
    isCombinatorialManifoldWithBoundary_face, preimage_cylinderHeight_zero⟩

open scoped Classical in
/-- The outgoing end of the cylinder is a combinatorial surface with boundary in a subdivision of
the boundary complex. -/
theorem exists_complex_cylinderHeight_one : ∃ T L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 4)),
    T.space = (complex.boundary 3).space ∧ (∀ t ∈ T.faces, ∃ s ∈ (complex.boundary 3).faces,
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 4))) ⊆
          convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 4)))) ∧ L ≤ T ∧
    L.IsCombinatorialManifoldWithBoundary 2 ∧
    cylinderHeight ⁻¹' {1} = homeo '' {x | (x : EuclideanSpace ℝ (Fin 4)) ∈ L.space} := by
  obtain ⟨T, h1, h2, h3⟩ := exists_corner_le
  exact ⟨T, corner, h1, h2, h3, isCombinatorialManifoldWithBoundary_corner,
    preimage_cylinderHeight_one⟩

end ComplementaryLemmas.TetrahedronBall
