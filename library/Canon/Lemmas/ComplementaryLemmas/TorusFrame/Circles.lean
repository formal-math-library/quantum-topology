/-
The boundary circles of the torus without `n` open discs.
-/
import Canon.Lemmas.ComplementaryLemmas.TorusFrame.Carrier
import Mathlib.Topology.Connected.Clopen

/-!
# The boundary circles

The boundary of the torus without `n` open discs has `n` components, the circles of radius `1/4`
around the points `1, …, n` of the plane.

## Main definitions

* `ComplementaryLemmas.TorusFrame.marked k`: the leftmost point of the circle `k`.
* `ComplementaryLemmas.TorusFrame.circles n`: the circles are the components of the boundary.

## Main results

* `ComplementaryLemmas.TorusFrame.mk_eq_circles`: the circle through a boundary point.
-/

open Set Topology TorusWinding
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.TorusFrame

variable {n : ℕ}

attribute [local instance] charted

/-- The points of the circle `k` have distance `1/4` to the centre of the disc `k`. -/
theorem norm_rim (k : ℕ) (w : Circle) :
    ‖((k : ℂ) + 1 + 1 / 4 * w) - ((k : ℕ) + 1 : ℂ)‖ = 1 / 4 := by
  rw [add_sub_cancel_left, norm_mul, Circle.norm_coe]
  norm_num

/-- The point `w` of the circle of radius `1/4` around the centre of the disc `k`. -/
def rim (k : Fin n) (w : Circle) : (𝓡∂ 2).boundary (Holed n) :=
  ⟨⟨plane ((k : ℕ) + 1 + 1 / 4 * w), plane_mem_compl_of_norm (k := k) (norm_rim k w).ge
      (by rw [norm_rim]; norm_num)⟩,
    mem_boundary_iff.2 (plane_mem_closedHoles_iff.2 ⟨k, (norm_rim k w).le⟩)⟩

/-- The circle `k` is parametrised continuously. -/
theorem continuous_rim (k : Fin n) : Continuous (rim k) := by
  have := isOpenEmbedding_plane.continuous
  unfold rim
  fun_prop

/-- Every boundary point lies on one of the circles. -/
theorem exists_rim (p : (𝓡∂ 2).boundary (Holed n)) : ∃ k w, rim k w = p := by
  obtain ⟨z, ⟨k, hk⟩, hz⟩ := mem_boundary_iff.1 p.2
  have hk' : 1 / 4 ≤ ‖z - ((k : ℕ) + 1 : ℂ)‖ :=
    plane_mem_compl_iff.1 (by rw [hz]; exact p.1.2) k
  have h1 : ‖4 * (z - ((k : ℕ) + 1 : ℂ))‖ = 1 := by
    rw [norm_mul, le_antisymm hk hk']
    norm_num
  refine ⟨k, ⟨4 * (z - ((k : ℕ) + 1 : ℂ)), by simpa [Submonoid.unitSphere] using h1⟩, ?_⟩
  refine Subtype.ext (Subtype.ext ?_)
  rw [← hz]
  show plane ((k : ℕ) + 1 + 1 / 4 * (4 * (z - ((k : ℕ) + 1 : ℂ)))) = _
  congr 1
  ring

/-- The leftmost point of the circle `k`. -/
def marked (k : Fin n) : (𝓡∂ 2).boundary (Holed n) := rim k (-1)

/-- The leftmost point of the circle `k` in the plane. -/
theorem coe_marked (k : Fin n) : ((marked k : Holed n) : T2) = plane ((k : ℕ) + 1 - 1 / 4) := by
  show plane _ = _
  congr 1
  simp
  ring

/-- All points of a circle lie in the same component of the boundary. -/
theorem mk_rim (k : Fin n) (w : Circle) :
    ConnectedComponents.mk (rim k w) = ConnectedComponents.mk (marked k) := by
  rw [ConnectedComponents.coe_eq_coe']
  exact (isPreconnected_range (continuous_rim k)).subset_connectedComponent ⟨_, rfl⟩ ⟨_, rfl⟩

/-- The part of the boundary near the centre of the disc `k`. -/
def near (k : Fin n) : Set ((𝓡∂ 2).boundary (Holed n)) :=
  (fun p => ((p : Holed n) : T2)) ⁻¹' (plane '' Metric.ball ((k : ℕ) + 1 : ℂ) (1 / 2))

/-- The part of the boundary near the centre of the disc `k` is open. -/
theorem isOpen_near (k : Fin n) : IsOpen (near k) :=
  (isOpenEmbedding_plane.isOpenMap _ Metric.isOpen_ball).preimage (by fun_prop)

/-- The points near the centre of the disc `k` are those of the circle `k`. -/
theorem rim_mem_near {k l : Fin n} {w : Circle} : rim l w ∈ near k ↔ l = k := by
  show plane _ ∈ plane '' _ ↔ _
  rw [isOpenEmbedding_plane.injective.mem_set_image, mem_ball_iff_norm]
  constructor
  · intro h
    by_contra hlk
    have h1 := one_le_norm_sub (k := l) (l := k) fun e => hlk (Fin.ext e)
    have h2 := norm_rim l w
    have h3 : ((l : ℕ) + 1 : ℂ) - ((k : ℕ) + 1) = ((l : ℕ) + 1 + 1 / 4 * w - ((k : ℕ) + 1)) -
        ((l : ℕ) + 1 + 1 / 4 * w - ((l : ℕ) + 1)) := by ring
    rw [h3] at h1
    linarith [norm_sub_le ((l : ℕ) + 1 + 1 / 4 * w - ((k : ℕ) + 1) : ℂ)
      ((l : ℕ) + 1 + 1 / 4 * w - ((l : ℕ) + 1))]
  · rintro rfl
    rw [norm_rim]
    norm_num

/-- The part of the boundary near the centre of the disc `k` is open and closed. -/
theorem isClopen_near (k : Fin n) : IsClopen (near k) := by
  refine ⟨?_, isOpen_near k⟩
  have : (near k)ᶜ = ⋃ l ∈ {l : Fin n | l ≠ k}, near l := by
    ext p
    obtain ⟨l, w, rfl⟩ := exists_rim p
    simp [rim_mem_near]
  rw [← isOpen_compl_iff, this]
  exact isOpen_biUnion fun l _ => isOpen_near l

/-- The circles are the components of the boundary. -/
def circles (n : ℕ) : Fin n ≃ ConnectedComponents ((𝓡∂ 2).boundary (Holed n)) :=
  .ofBijective (fun k => ConnectedComponents.mk (marked k)) ⟨fun k l h => by
    rw [ConnectedComponents.coe_eq_coe'] at h
    exact rim_mem_near.1 ((isClopen_near l).connectedComponent_subset (rim_mem_near.2 rfl) h),
    fun i => by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe i
    obtain ⟨k, w, rfl⟩ := exists_rim p
    exact ⟨k, (mk_rim k w).symm⟩⟩

/-- The component of the boundary through a point of the circle `k`. -/
theorem mk_eq_circles (k : Fin n) (w : Circle) : ConnectedComponents.mk (rim k w) = circles n k :=
  mk_rim k w

end ComplementaryLemmas.TorusFrame
