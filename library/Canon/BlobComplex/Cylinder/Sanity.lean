import Canon.BlobComplex.Cylinder
import Canon.Lemmas.BlobComplex.CircleGluing

/-!
# Tests for cylinders

* A cylinder is a product with an interval; every level occurs, so it is not a shorter one.
* On a point it is an interval, on the interval a square, on the circle an annulus, with the
  boundaries of these; the centre of the square is no boundary point.
-/

noncomputable section

open Set Topology

namespace BlobComplex.CylinderSanity

open ManifoldSanity

variable {k : ℕ} {s t : ℝ}

/-- A cylinder is the product with the unit interval. -/
theorem nonempty_homeomorph_prod (Y : Manifold k) (h : s < t) :
    Nonempty (Y.cylinder h ≃ₜ Y × unitInterval) :=
  ⟨(Y.cylinderHomeo h).symm⟩

/-- Every level of `[s, t]` occurs over every point. -/
theorem exists_level (Y : Manifold k) (h : s < t) (y : Y) {x : ℝ} (hx : x ∈ Icc s t) :
    ∃ q : Y.cylinder h, q.1 = y ∧ (q.2 : ℝ) = x :=
  ⟨(y, ⟨x, hx⟩), rfl, rfl⟩

/-- The heights fill `[s, t]`: the cylinder on a point is no shorter interval. -/
theorem range_height : ∀ {s t : ℝ} (h : s < t), range (point.cylinderHeight h) = Icc s t := by
  intro s t h
  ext x
  exact ⟨fun ⟨q, hq⟩ => hq ▸ q.2.2, fun hx => ⟨(PUnit.unit, ⟨x, hx⟩), rfl⟩⟩

/-- On a point the boundary is the two ends. -/
theorem mem_boundary_point_cylinder (h : s < t) (q : point.cylinder h) :
    q ∈ (point.cylinder h).boundarySet ↔ (q.2 : ℝ) = s ∨ (q.2 : ℝ) = t := by
  refine (point.mem_boundarySet_cylinder h q).trans ⟨fun hq => hq.resolve_left ?_, Or.inr⟩
  rw [Manifold.rim_eq_empty_of_zero]
  exact notMem_empty _

/-- The ends of the interval are the boundary points. -/
theorem mem_rim_interval_iff (u : unitInterval) :
    (u : interval) ∈ interval.rim ↔ (u : ℝ) = 0 ∨ (u : ℝ) = 1 := by
  show u ∈ TopManifold.boundary 1 unitInterval ↔ _
  rw [TopManifold.boundary_unitInterval, mem_insert_iff, mem_singleton_iff, Subtype.ext_iff,
    Subtype.ext_iff]
  exact Iff.rfl

/-- The boundary of the square has four sides. -/
theorem mem_boundary_square (h : s < t) (v : unitInterval) (x : Icc s t) :
    ((v, x) : interval.cylinder h) ∈ (interval.cylinder h).boundarySet ↔
      ((v : ℝ) = 0 ∨ (v : ℝ) = 1) ∨ (x : ℝ) = s ∨ (x : ℝ) = t :=
  (interval.mem_boundarySet_cylinder h _).trans (or_congr (mem_rim_interval_iff v) Iff.rfl)

/-- The centre of the square is no boundary point. -/
theorem centre_notMem_boundary :
    (((⟨1 / 2, by norm_num⟩ : unitInterval), (⟨1 / 2, by norm_num⟩ : Icc (0 : ℝ) 1)) :
      interval.cylinder (zero_lt_one' ℝ)) ∉ (interval.cylinder (zero_lt_one' ℝ)).boundarySet := by
  rw [mem_boundary_square]
  norm_num

/-- A point on the side of the square is a boundary point. -/
theorem side_mem_boundary :
    (((0 : unitInterval), (⟨1 / 2, by norm_num⟩ : Icc (0 : ℝ) 1)) :
      interval.cylinder (zero_lt_one' ℝ)) ∈ (interval.cylinder (zero_lt_one' ℝ)).boundarySet :=
  (mem_boundary_square _ _ _).2 (Or.inl (Or.inl rfl))

/-- The cylinder on the circle is an annulus: only its ends are boundary. -/
theorem mem_boundary_annulus (h : s < t) (q : circle.cylinder h) :
    q ∈ (circle.cylinder h).boundarySet ↔ (q.2 : ℝ) = s ∨ (q.2 : ℝ) = t := by
  refine (circle.mem_boundarySet_cylinder h q).trans ⟨fun hq => hq.resolve_left ?_, Or.inr⟩
  exact fun hq => (TopManifold.boundary_unitAddCircle.subset hq : _)

end BlobComplex.CylinderSanity

end
