/-
Tests for wirings of a ball into a ball.
-/
import Canon.Knot.BallTangle.Wiring
import Canon.Knot.BallTangle.Framed.Sanity
import Canon.Lemmas.Knot.ShellCurves
import Canon.Lemmas.Knot.SphereTangents
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tests for wirings of a ball into a ball

Round closed balls of positive radius and their images under diffeomorphisms of the space, such as
ellipsoids, are smooth balls; points, spheres, open balls and the whole space are not.  The inner
ball of a wiring lies in the interior of the outer ball and the arcs stay in the closed shell
between the two boundary spheres, which they meet exactly in the marked points.  Every marked
point is an end of exactly one arc; the arcs leave the inner ball at its outputs and enter it at
its inputs, they enter the outer ball at its inputs and leave it at its outputs.  The outer ball
has as many inputs as outputs, like the inner ball, and with `n` inputs on the inner sphere and
`n'` on the outer sphere there are `n + n'` arcs.  The examples are the wiring without arcs, the
radial wiring of round balls, which joins a diameter of the inner ball to the diameter of the
outer ball, a braid in the shell whose arcs make a quarter of a full turn on their way between the
spheres, and the images of wirings under diffeomorphisms of the space, among them a wiring of an
ellipsoid into an ellipsoid.
-/

namespace Knot.BallWiringSanity

open Set Metric Knot.BallCurve Knot.BallTangleSanity Knot.FramedBallTangleSanity
open scoped ContDiff Manifold

variable {B B' PI PO PI' PO' : Set (EuclideanSpace ℝ (Fin 3))}
  {c c' : EuclideanSpace ℝ (Fin 3)} {r r' : ℝ}

/-! ### Smooth balls -/

/-- A round closed ball of positive radius is a smooth ball. -/
theorem isSmoothBall_closedBall (hr : 0 < r) : IsSmoothBall (closedBall c r) :=
  ⟨homothety c hr.ne', image_homothety_closedBall c hr⟩

/-- The image of a smooth ball under a diffeomorphism of the space is a smooth ball. -/
theorem isSmoothBall_image (g : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3))
    (h : IsSmoothBall B) : IsSmoothBall (g '' B) := by
  obtain ⟨φ, rfl⟩ := h
  exact ⟨φ.trans g, by rw [Diffeomorph.coe_trans, image_comp]⟩

/-- A smooth ball is compact. -/
theorem isCompact_of_isSmoothBall (h : IsSmoothBall B) : IsCompact B := by
  obtain ⟨φ, rfl⟩ := h
  exact (isCompact_closedBall 0 1).image φ.continuous

/-- A smooth ball is connected. -/
theorem isConnected_of_isSmoothBall (h : IsSmoothBall B) : IsConnected B := by
  obtain ⟨φ, rfl⟩ := h
  exact ((convex_closedBall 0 1).isConnected ⟨0, mem_closedBall_self zero_le_one⟩).image φ
    φ.continuous.continuousOn

/-- The boundary sphere of a smooth ball is the image of the unit sphere under every
diffeomorphism of the space that carries the closed unit ball onto the ball. -/
theorem frontier_image_closedBall
    (φ : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    frontier (φ '' closedBall 0 1) = φ '' sphere 0 1 := by
  have h := φ.toHomeomorph.image_frontier (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
  rw [frontier_closedBall _ one_ne_zero] at h
  exact h.symm

/-- The interior of a smooth ball is the image of the open unit ball under every diffeomorphism
of the space that carries the closed unit ball onto the ball. -/
theorem interior_image_closedBall
    (φ : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    interior (φ '' closedBall 0 1) = φ '' ball 0 1 := by
  have h := φ.toHomeomorph.image_interior (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
  rw [interior_closedBall _ one_ne_zero] at h
  exact h.symm

/-- The interior of a smooth ball is not empty. -/
theorem nonempty_interior_of_isSmoothBall (h : IsSmoothBall B) : (interior B).Nonempty := by
  obtain ⟨φ, rfl⟩ := h
  rw [interior_image_closedBall]
  exact ⟨φ 0, mem_image_of_mem φ (mem_ball_self one_pos)⟩

/-- A smooth ball is the closure of its interior. -/
theorem closure_interior_of_isSmoothBall (h : IsSmoothBall B) : closure (interior B) = B := by
  obtain ⟨φ, rfl⟩ := h
  rw [interior_image_closedBall]
  have h := φ.toHomeomorph.image_closure (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
  rw [closure_ball _ one_ne_zero] at h
  exact h.symm

/-- The boundary sphere of a smooth ball lies in the ball. -/
theorem frontier_subset_of_isSmoothBall (h : IsSmoothBall B) : frontier B ⊆ B :=
  (isCompact_of_isSmoothBall h).isClosed.frontier_subset

/-- The boundary sphere of a smooth ball is not empty. -/
theorem nonempty_frontier_of_isSmoothBall (h : IsSmoothBall B) : (frontier B).Nonempty := by
  obtain ⟨φ, rfl⟩ := h
  rw [frontier_image_closedBall]
  exact ⟨φ (vec 1 0 0), mem_image_of_mem φ (by rw [vec_mem_sphere_iff]; norm_num)⟩

/-- The boundary sphere of a smooth ball is connected. -/
theorem isConnected_frontier_of_isSmoothBall (h : IsSmoothBall B) : IsConnected (frontier B) := by
  obtain ⟨φ, rfl⟩ := h
  rw [frontier_image_closedBall]
  exact (isConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
    zero_le_one).image φ φ.continuous.continuousOn

/-- The empty set is not a smooth ball. -/
theorem not_isSmoothBall_empty : ¬ IsSmoothBall (∅ : Set (EuclideanSpace ℝ (Fin 3))) := fun h =>
  (nonempty_interior_of_isSmoothBall h).ne_empty interior_empty

/-- A point is not a smooth ball. -/
theorem not_isSmoothBall_singleton (p : EuclideanSpace ℝ (Fin 3)) : ¬ IsSmoothBall {p} := fun h =>
  (nonempty_interior_of_isSmoothBall h).ne_empty (interior_singleton p)

/-- A round sphere is not a smooth ball. -/
theorem not_isSmoothBall_sphere : ¬ IsSmoothBall (sphere c r) := fun h => by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [sphere_zero] at h
    exact not_isSmoothBall_singleton c h
  · exact (nonempty_interior_of_isSmoothBall h).ne_empty (interior_sphere c hr)

/-- A round open ball is not a smooth ball. -/
theorem not_isSmoothBall_ball : ¬ IsSmoothBall (ball c r) := fun h => by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr] at h
    exact not_isSmoothBall_empty h
  · have h1 := (isCompact_of_isSmoothBall h).isClosed.closure_eq
    rw [closure_ball c hr.ne'] at h1
    have h2 : c + r • vec 1 0 0 ∈ closedBall c r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_vec_one_zero_zero,
        mul_one, Real.norm_of_nonneg hr.le]
    rw [h1, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_vec_one_zero_zero,
      mul_one, Real.norm_of_nonneg hr.le] at h2
    exact lt_irrefl r h2

/-- Two disjoint round balls do not form a smooth ball. -/
theorem not_isSmoothBall_union :
    ¬ IsSmoothBall (closedBall (vec (-2) 0 0) 1 ∪ closedBall (vec 2 0 0) 1) := fun h => by
  have hc := (isConnected_of_isSmoothBall h).isPreconnected
  have h0 : ∀ a : ℝ, vec a 0 0 ∈ closedBall (vec a 0 0) 1 := fun a =>
    mem_closedBall_self zero_le_one
  have hx : ∀ p : EuclideanSpace ℝ (Fin 3), ∀ a : ℝ, p ∈ closedBall (vec a 0 0) 1 →
      |p 0 - a| ≤ 1 := fun p a hp => by
    rw [mem_closedBall, dist_eq_norm] at hp
    have h2 : (p 0 - a) ^ 2 ≤ ‖p - vec a 0 0‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, vec_apply_zero, vec_apply_one, vec_apply_two, sub_zero]
      nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    have h3 : (p 0 - a) ^ 2 ≤ 1 := h2.trans (by nlinarith [norm_nonneg (p - vec a 0 0)])
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have himg := hc.image (fun p : EuclideanSpace ℝ (Fin 3) => p 0)
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousOn
  have hmem : (0 : ℝ) ∈ (fun p : EuclideanSpace ℝ (Fin 3) => p 0) ''
      (closedBall (vec (-2) 0 0) 1 ∪ closedBall (vec 2 0 0) 1) :=
    himg.Icc_subset ⟨vec (-2) 0 0, Or.inl (h0 (-2)), vec_apply_zero _ _ _⟩
      ⟨vec 2 0 0, Or.inr (h0 2), vec_apply_zero _ _ _⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨p, hp | hp, hp0⟩ := hmem
  · have := abs_le.1 (hx p (-2) hp)
    simp only at hp0
    linarith [this.2]
  · have := abs_le.1 (hx p 2 hp)
    simp only at hp0
    linarith [this.1]

/-- The whole space is not a smooth ball. -/
theorem not_isSmoothBall_univ : ¬ IsSmoothBall (univ : Set (EuclideanSpace ℝ (Fin 3))) := fun h =>
  noncompact_univ _ (isCompact_of_isSmoothBall h)

/-- A round closed ball is a smooth ball exactly when its radius is positive. -/
theorem isSmoothBall_closedBall_iff : IsSmoothBall (closedBall c r) ↔ 0 < r := by
  refine ⟨fun h => ?_, isSmoothBall_closedBall⟩
  by_contra hr
  rcases eq_or_lt_of_le (not_lt.1 hr) with rfl | hr
  · rw [closedBall_zero] at h
    exact not_isSmoothBall_singleton c h
  · rw [closedBall_eq_empty.2 hr] at h
    exact not_isSmoothBall_empty h

/-! ### The two balls -/

/-- The two boundary spheres of a wiring do not meet. -/
theorem disjoint_frontier (W : BallWiring B PI PO B' PI' PO') :
    Disjoint (frontier B) (frontier B') := by
  rw [Set.disjoint_left]
  intro p hp hp'
  exact hp'.2 (W.subset_interior (frontier_subset_of_isSmoothBall W.isSmoothBall hp))

/-- There is no wiring of a ball into a ball that does not contain it in its interior. -/
theorem isEmpty_of_not_subset_interior (h : ¬ B ⊆ interior B') :
    IsEmpty (BallWiring B PI PO B' PI' PO') :=
  ⟨fun W => h W.subset_interior⟩

/-- There is no wiring of a ball into itself. -/
theorem isEmpty_self : IsEmpty (BallWiring B PI PO B PI' PO') := by
  refine ⟨fun W => ?_⟩
  have hB := isCompact_of_isSmoothBall W.isSmoothBall
  have hopen : IsOpen B :=
    (subset_antisymm interior_subset W.subset_interior : interior B = B) ▸ isOpen_interior
  have hne : B.Nonempty := (nonempty_interior_of_isSmoothBall W.isSmoothBall).mono interior_subset
  have huniv : B = univ := IsClopen.eq_univ ⟨hB.isClosed, hopen⟩ hne
  exact not_isSmoothBall_univ (huniv ▸ W.isSmoothBall)

/-- There is no wiring of a set that is not a smooth ball, for instance of a point. -/
theorem isEmpty_of_not_isSmoothBall (h : ¬ IsSmoothBall B) :
    IsEmpty (BallWiring B PI PO B' PI' PO') :=
  ⟨fun W => h W.isSmoothBall⟩

/-- There is no wiring into a set that is not a smooth ball, for instance into the whole
space. -/
theorem isEmpty_of_not_isSmoothBall_outer (h : ¬ IsSmoothBall B') :
    IsEmpty (BallWiring B PI PO B' PI' PO') :=
  ⟨fun W => h W.isSmoothBall'⟩

/-- The inner ball of a wiring is the image of the closed unit ball under a diffeomorphism of the
space, which carries the unit sphere onto the boundary sphere of the ball and the open unit ball
onto its interior. -/
theorem exists_diffeomorph_inner (W : BallWiring B PI PO B' PI' PO') :
    ∃ φ : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3),
      φ '' closedBall 0 1 = B ∧ φ '' sphere 0 1 = frontier B ∧ φ '' ball 0 1 = interior B := by
  obtain ⟨φ, hφ⟩ := W.isSmoothBall
  subst hφ
  exact ⟨φ, rfl, (frontier_image_closedBall φ).symm, (interior_image_closedBall φ).symm⟩

/-- The outer ball of a wiring is the image of the closed unit ball under a diffeomorphism of the
space, which carries the unit sphere onto the boundary sphere of the ball and the open unit ball
onto its interior. -/
theorem exists_diffeomorph_outer (W : BallWiring B PI PO B' PI' PO') :
    ∃ φ : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3),
      φ '' closedBall 0 1 = B' ∧ φ '' sphere 0 1 = frontier B' ∧ φ '' ball 0 1 = interior B' := by
  obtain ⟨φ, hφ⟩ := W.isSmoothBall'
  subst hφ
  exact ⟨φ, rfl, (frontier_image_closedBall φ).symm, (interior_image_closedBall φ).symm⟩

/-- The two balls of a wiring are compact. -/
theorem isCompact_balls (W : BallWiring B PI PO B' PI' PO') : IsCompact B ∧ IsCompact B' :=
  ⟨isCompact_of_isSmoothBall W.isSmoothBall, isCompact_of_isSmoothBall W.isSmoothBall'⟩

/-- The two balls of a wiring are connected. -/
theorem isConnected_balls (W : BallWiring B PI PO B' PI' PO') : IsConnected B ∧ IsConnected B' :=
  ⟨isConnected_of_isSmoothBall W.isSmoothBall, isConnected_of_isSmoothBall W.isSmoothBall'⟩

/-- The boundary spheres of the two balls of a wiring are connected. -/
theorem isConnected_frontiers (W : BallWiring B PI PO B' PI' PO') :
    IsConnected (frontier B) ∧ IsConnected (frontier B') :=
  ⟨isConnected_frontier_of_isSmoothBall W.isSmoothBall,
    isConnected_frontier_of_isSmoothBall W.isSmoothBall'⟩

/-- Each of the two balls of a wiring is the closure of its interior. -/
theorem closure_interior_balls (W : BallWiring B PI PO B' PI' PO') :
    closure (interior B) = B ∧ closure (interior B') = B' :=
  ⟨closure_interior_of_isSmoothBall W.isSmoothBall,
    closure_interior_of_isSmoothBall W.isSmoothBall'⟩

/-- The inner ball of a wiring has interior points. -/
theorem nonempty_interior_inner (W : BallWiring B PI PO B' PI' PO') : (interior B).Nonempty :=
  nonempty_interior_of_isSmoothBall W.isSmoothBall

/-- There is no wiring of the empty set. -/
theorem isEmpty_empty : IsEmpty (BallWiring ∅ PI PO B' PI' PO') :=
  isEmpty_of_not_isSmoothBall not_isSmoothBall_empty

/-- There is no wiring of a point. -/
theorem isEmpty_singleton (p : EuclideanSpace ℝ (Fin 3)) :
    IsEmpty (BallWiring {p} PI PO B' PI' PO') :=
  isEmpty_of_not_isSmoothBall (not_isSmoothBall_singleton p)

/-- There is no wiring of a round sphere. -/
theorem isEmpty_sphere : IsEmpty (BallWiring (sphere c r) PI PO B' PI' PO') :=
  isEmpty_of_not_isSmoothBall not_isSmoothBall_sphere

/-- There is no wiring of an open round ball. -/
theorem isEmpty_ball : IsEmpty (BallWiring (ball c r) PI PO B' PI' PO') :=
  isEmpty_of_not_isSmoothBall not_isSmoothBall_ball

/-- There is no wiring of the union of two disjoint round balls. -/
theorem isEmpty_union :
    IsEmpty (BallWiring (closedBall (vec (-2) 0 0) 1 ∪ closedBall (vec 2 0 0) 1) PI PO B' PI'
      PO') :=
  isEmpty_of_not_isSmoothBall not_isSmoothBall_union

/-- There is no wiring into the whole space. -/
theorem isEmpty_outer_univ : IsEmpty (BallWiring B PI PO univ PI' PO') :=
  isEmpty_of_not_isSmoothBall_outer not_isSmoothBall_univ

/-- The inner ball of a wiring of round balls has positive radius. -/
theorem radius_pos (W : BallWiring (closedBall c r) PI PO (closedBall c' r') PI' PO') : 0 < r :=
  isSmoothBall_closedBall_iff.1 W.isSmoothBall

/-- The outer ball of a wiring of round balls has positive radius. -/
theorem outer_radius_pos (W : BallWiring (closedBall c r) PI PO (closedBall c' r') PI' PO') :
    0 < r' :=
  isSmoothBall_closedBall_iff.1 W.isSmoothBall'

/-- The inner ball of a wiring of round balls lies in the open outer ball. -/
theorem closedBall_subset_ball (W : BallWiring (closedBall c r) PI PO (closedBall c' r') PI' PO') :
    closedBall c r ⊆ ball c' r' := by
  have h := W.subset_interior
  rwa [interior_closedBall _ (outer_radius_pos W).ne'] at h

/-- The marked points of the inner ball of a wiring of round balls lie on its sphere. -/
theorem inner_subset_sphere (W : BallWiring (closedBall c r) PI PO (closedBall c' r') PI' PO') :
    PI ∪ PO ⊆ sphere c r := by
  have h := W.inner_subset_frontier
  rwa [frontier_closedBall _ (radius_pos W).ne'] at h

/-- The marked points of the outer ball of a wiring of round balls lie on its sphere. -/
theorem outer_subset_sphere (W : BallWiring (closedBall c r) PI PO (closedBall c' r') PI' PO') :
    PI' ∪ PO' ⊆ sphere c' r' := by
  have h := W.outer_subset_frontier
  rwa [frontier_closedBall _ (outer_radius_pos W).ne'] at h

/-- For round balls the inner ball lies in the interior of the outer ball exactly when the
distance of the centres and the inner radius add up to less than the outer radius. -/
theorem dist_add_lt (W : BallWiring (closedBall c r) PI PO (closedBall c' r') PI' PO') :
    dist c c' + r < r' := by
  have hr := radius_pos W
  rcases eq_or_ne c c' with rfl | hne
  · have h : c + r • vec 1 0 0 ∈ closedBall c r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_vec_one_zero_zero,
        mul_one, Real.norm_of_nonneg hr.le]
    have h2 := mem_ball.1 (closedBall_subset_ball W h)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_vec_one_zero_zero, mul_one,
      Real.norm_of_nonneg hr.le] at h2
    rw [dist_self, zero_add]
    exact h2
  · have hd : 0 < dist c c' := dist_pos.2 hne
    have h : c + (r / dist c c') • (c - c') ∈ closedBall c r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm,
        Real.norm_of_nonneg (div_nonneg hr.le hd.le), div_mul_cancel₀ _ hd.ne']
    have h2 := mem_ball.1 (closedBall_subset_ball W h)
    have h3 : c + (r / dist c c') • (c - c') - c' = (1 + r / dist c c') • (c - c') := by module
    rw [dist_eq_norm, h3, norm_smul, ← dist_eq_norm, Real.norm_of_nonneg (by positivity), add_mul,
      one_mul, div_mul_cancel₀ _ hd.ne'] at h2
    exact h2

/-- The inner radius of a wiring of round balls is smaller than the outer radius. -/
theorem radius_lt (W : BallWiring (closedBall c r) PI PO (closedBall c' r') PI' PO') : r < r' := by
  linarith [dist_add_lt W, dist_nonneg (x := c) (y := c')]

/-- There is no wiring of a round ball into a round ball that does not contain it in its
interior. -/
theorem isEmpty_of_le (h : r' ≤ dist c c' + r) :
    IsEmpty (BallWiring (closedBall c r) PI PO (closedBall c' r') PI' PO') :=
  ⟨fun W => absurd (dist_add_lt W) (not_lt.2 h)⟩

/-- There is no wiring of a round ball whose radius is not positive. -/
theorem isEmpty_of_radius_nonpos (h : r ≤ 0) :
    IsEmpty (BallWiring (closedBall c r) PI PO (closedBall c' r') PI' PO') :=
  ⟨fun W => absurd (radius_pos W) (not_lt.2 h)⟩

/-! ### The marked points -/

/-- Every arc starts at an output of the inner ball or at an input of the outer ball. -/
theorem arc_zero_mem (W : BallWiring B PI PO B' PI' PO') (i : Fin W.arcs) :
    W.arc i 0 ∈ PO ∪ PI' :=
  W.range_arc_zero.subset (mem_range_self i)

/-- Every arc ends at an input of the inner ball or at an output of the outer ball. -/
theorem arc_one_mem (W : BallWiring B PI PO B' PI' PO') (i : Fin W.arcs) :
    W.arc i 1 ∈ PI ∪ PO' :=
  W.range_arc_one.subset (mem_range_self i)

/-- An arc that starts on the inner sphere starts at an output of the inner ball. -/
theorem arc_zero_mem_frontier_iff (W : BallWiring B PI PO B' PI' PO') (i : Fin W.arcs) :
    W.arc i 0 ∈ frontier B ↔ W.arc i 0 ∈ PO := by
  refine ⟨fun h => ?_, fun h => W.inner_subset_frontier (Or.inr h)⟩
  rcases arc_zero_mem W i with h' | h'
  · exact h'
  · exact absurd (W.outer_subset_frontier (Or.inl h'))
      (Set.disjoint_left.1 (disjoint_frontier W) h)

/-- An arc that ends on the inner sphere ends at an input of the inner ball. -/
theorem arc_one_mem_frontier_iff (W : BallWiring B PI PO B' PI' PO') (i : Fin W.arcs) :
    W.arc i 1 ∈ frontier B ↔ W.arc i 1 ∈ PI := by
  refine ⟨fun h => ?_, fun h => W.inner_subset_frontier (Or.inl h)⟩
  rcases arc_one_mem W i with h' | h'
  · exact h'
  · exact absurd (W.outer_subset_frontier (Or.inr h'))
      (Set.disjoint_left.1 (disjoint_frontier W) h)

/-- An arc that starts on the outer sphere starts at an input of the outer ball. -/
theorem arc_zero_mem_outer_frontier_iff (W : BallWiring B PI PO B' PI' PO')
    (i : Fin W.arcs) : W.arc i 0 ∈ frontier B' ↔ W.arc i 0 ∈ PI' := by
  refine ⟨fun h => ?_, fun h => W.outer_subset_frontier (Or.inl h)⟩
  rcases arc_zero_mem W i with h' | h'
  · exact absurd h (Set.disjoint_left.1 (disjoint_frontier W) (W.inner_subset_frontier (Or.inr h')))
  · exact h'

/-- An arc that ends on the outer sphere ends at an output of the outer ball. -/
theorem arc_one_mem_outer_frontier_iff (W : BallWiring B PI PO B' PI' PO')
    (i : Fin W.arcs) : W.arc i 1 ∈ frontier B' ↔ W.arc i 1 ∈ PO' := by
  refine ⟨fun h => ?_, fun h => W.outer_subset_frontier (Or.inr h)⟩
  rcases arc_one_mem W i with h' | h'
  · exact absurd h (Set.disjoint_left.1 (disjoint_frontier W) (W.inner_subset_frontier (Or.inl h')))
  · exact h'

/-- Every output of the inner ball and every input of the outer ball is the starting point of
exactly one arc. -/
theorem existsUnique_arc_zero_eq (W : BallWiring B PI PO B' PI' PO')
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ PO ∪ PI') : ∃! i, W.arc i 0 = p := by
  rw [← W.range_arc_zero] at hp
  obtain ⟨i, rfl⟩ := hp
  exact ⟨i, rfl, fun i' h =>
    (W.arc_injective i' i 0 (left_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one) h).1⟩

/-- Every input of the inner ball and every output of the outer ball is the end point of exactly
one arc. -/
theorem existsUnique_arc_one_eq (W : BallWiring B PI PO B' PI' PO')
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ PI ∪ PO') : ∃! i, W.arc i 1 = p := by
  rw [← W.range_arc_one] at hp
  obtain ⟨i, rfl⟩ := hp
  exact ⟨i, rfl, fun i' h =>
    (W.arc_injective i' i 1 (right_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one) h).1⟩

/-- No marked point is both a starting point and an end point of arcs. -/
theorem disjoint_starts_ends (W : BallWiring B PI PO B' PI' PO') :
    Disjoint (PO ∪ PI') (PI ∪ PO') := by
  rw [Set.disjoint_left]
  intro p hp hp'
  obtain ⟨i, rfl⟩ := W.range_arc_zero.superset hp
  obtain ⟨i', h⟩ := W.range_arc_one.superset hp'
  exact one_ne_zero
    (W.arc_injective i' i 1 (right_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one) h).2

/-- Every marked point, of the inner or of the outer sphere, is an end of exactly one arc. -/
theorem existsUnique_arc_end (W : BallWiring B PI PO B' PI' PO')
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ (PI ∪ PO) ∪ (PI' ∪ PO')) :
    ∃! i, W.arc i 0 = p ∨ W.arc i 1 = p := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hp' : p ∈ (PO ∪ PI') ∪ (PI ∪ PO') := by
    rcases hp with (h | h) | (h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  rcases hp' with h | h
  · obtain ⟨i, rfl⟩ := W.range_arc_zero.superset h
    refine ⟨i, Or.inl rfl, ?_⟩
    rintro i' (e | e)
    · exact (W.arc_injective i' i 0 h0 0 h0 e).1
    · exact absurd (W.arc_injective i' i 1 h1 0 h0 e).2 one_ne_zero
  · obtain ⟨i, rfl⟩ := W.range_arc_one.superset h
    refine ⟨i, Or.inr rfl, ?_⟩
    rintro i' (e | e)
    · exact absurd (W.arc_injective i' i 0 h0 1 h1 e).2 zero_ne_one
    · exact (W.arc_injective i' i 1 h1 1 h1 e).1

/-- There are as many arcs as starting points: the outputs of the inner ball and the inputs of
the outer ball. -/
theorem ncard_starts (W : BallWiring B PI PO B' PI' PO') : (PO ∪ PI').ncard = W.arcs := by
  refine (congrArg Set.ncard W.range_arc_zero).symm.trans ?_
  rw [← image_univ, ncard_image_of_injective, ncard_univ, Nat.card_fin]
  intro i i' h
  exact (W.arc_injective i i' 0 (left_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one) h).1

/-- There are as many arcs as end points: the inputs of the inner ball and the outputs of the
outer ball. -/
theorem ncard_ends (W : BallWiring B PI PO B' PI' PO') : (PI ∪ PO').ncard = W.arcs := by
  refine (congrArg Set.ncard W.range_arc_one).symm.trans ?_
  rw [← image_univ, ncard_image_of_injective, ncard_univ, Nat.card_fin]
  intro i i' h
  exact (W.arc_injective i i' 1 (right_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one) h).1

/-- The marked points are finite in number. -/
theorem finite_marked (W : BallWiring B PI PO B' PI' PO') :
    ((PI ∪ PO) ∪ (PI' ∪ PO')).Finite := by
  have h0 : (PO ∪ PI').Finite := W.range_arc_zero ▸ finite_range _
  have h1 : (PI ∪ PO').Finite := W.range_arc_one ▸ finite_range _
  refine (h0.union h1).subset ?_
  rintro p ((h | h) | (h | h))
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inr h)

/-- The number of arcs is the number of outputs of the inner ball plus the number of inputs of
the outer ball. -/
theorem ncard_add_ncard_starts (W : BallWiring B PI PO B' PI' PO') :
    PO.ncard + PI'.ncard = W.arcs := by
  have hfin := finite_marked W
  have hd : Disjoint PO PI' :=
    (disjoint_frontier W).mono (fun p hp => W.inner_subset_frontier (Or.inr hp))
      (fun p hp => W.outer_subset_frontier (Or.inl hp))
  rw [← ncard_starts W, ncard_union_eq hd (hfin.subset fun p hp => Or.inl (Or.inr hp))
    (hfin.subset fun p hp => Or.inr (Or.inl hp))]

/-- The number of arcs is the number of inputs of the inner ball plus the number of outputs of
the outer ball. -/
theorem ncard_add_ncard_ends (W : BallWiring B PI PO B' PI' PO') :
    PI.ncard + PO'.ncard = W.arcs := by
  have hfin := finite_marked W
  have hd : Disjoint PI PO' :=
    (disjoint_frontier W).mono (fun p hp => W.inner_subset_frontier (Or.inl hp))
      (fun p hp => W.outer_subset_frontier (Or.inr hp))
  rw [← ncard_ends W, ncard_union_eq hd (hfin.subset fun p hp => Or.inl (Or.inl hp))
    (hfin.subset fun p hp => Or.inr (Or.inr hp))]

/-- The inputs and the outputs of the inner ball are different points. -/
theorem disjoint_inputs_outputs (W : BallWiring B PI PO B' PI' PO') : Disjoint PI PO :=
  (disjoint_starts_ends W).symm.mono subset_union_left subset_union_left

/-- The inputs and the outputs of the outer ball are different points. -/
theorem disjoint_outer_inputs_outputs (W : BallWiring B PI PO B' PI' PO') :
    Disjoint PI' PO' :=
  (disjoint_starts_ends W).mono subset_union_right subset_union_right

/-- The outer ball has as many inputs as outputs. -/
theorem ncard_outer_inputs_eq (W : BallWiring B PI PO B' PI' PO') :
    PI'.ncard = PO'.ncard := by
  have h1 := ncard_add_ncard_starts W
  have h2 := ncard_add_ncard_ends W
  have h3 := W.inner_ncard_eq
  omega

/-- With `n` inputs the inner ball has `2 n` marked points. -/
theorem ncard_marked (W : BallWiring B PI PO B' PI' PO') :
    (PI ∪ PO).ncard = 2 * PI.ncard := by
  have hfin := finite_marked W
  rw [ncard_union_eq (disjoint_inputs_outputs W) (hfin.subset fun p hp => Or.inl (Or.inl hp))
    (hfin.subset fun p hp => Or.inl (Or.inr hp)), ← W.inner_ncard_eq, two_mul]

/-- With `n'` inputs the outer ball has `2 n'` marked points. -/
theorem ncard_outer_marked (W : BallWiring B PI PO B' PI' PO') :
    (PI' ∪ PO').ncard = 2 * PI'.ncard := by
  have hfin := finite_marked W
  rw [ncard_union_eq (disjoint_outer_inputs_outputs W)
    (hfin.subset fun p hp => Or.inr (Or.inl hp)) (hfin.subset fun p hp => Or.inr (Or.inr hp)),
    ← ncard_outer_inputs_eq W, two_mul]

/-- A wiring of a ball with `n` inputs and `n` outputs into a ball with `n'` inputs and `n'`
outputs has `n + n'` arcs. -/
theorem arcs_eq_add (W : BallWiring B PI PO B' PI' PO') {n n' : ℕ} (hn : PI.ncard = n)
    (hn' : PI'.ncard = n') : W.arcs = n + n' := by
  rw [← ncard_add_ncard_starts W, ← W.inner_ncard_eq, hn, hn']

/-- There is no wiring into a ball whose inputs and outputs are not equal in number. -/
theorem isEmpty_of_outer_ncard_ne (h : PI'.ncard ≠ PO'.ncard) :
    IsEmpty (BallWiring B PI PO B' PI' PO') :=
  ⟨fun W => h (ncard_outer_inputs_eq W)⟩

/-- There is no wiring when a marked point of the inner ball is not on its sphere. -/
theorem isEmpty_of_not_subset_frontier (h : ¬ PI ∪ PO ⊆ frontier B) :
    IsEmpty (BallWiring B PI PO B' PI' PO') :=
  ⟨fun W => h W.inner_subset_frontier⟩

/-- There is no wiring when a marked point of the outer ball is not on its sphere. -/
theorem isEmpty_of_not_subset_outer_frontier (h : ¬ PI' ∪ PO' ⊆ frontier B') :
    IsEmpty (BallWiring B PI PO B' PI' PO') :=
  ⟨fun W => h W.outer_subset_frontier⟩

/-! ### The shell -/

/-- No point of an arc lies in the interior of the inner ball. -/
theorem arc_notMem_interior (W : BallWiring B PI PO B' PI' PO') (i : Fin W.arcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : W.arc i t ∉ interior B := by
  have key : ∀ p ∈ (PI ∪ PO) ∪ (PI' ∪ PO'), p ∉ interior B := by
    rintro p (h | h) hp
    · exact (W.inner_subset_frontier h).2 hp
    · exact (W.outer_subset_frontier h).2 (W.subset_interior (interior_subset hp))
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0]
    rcases arc_zero_mem W i with h | h
    · exact key _ (Or.inl (Or.inr h))
    · exact key _ (Or.inr (Or.inl h))
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · rw [h1]
    rcases arc_one_mem W i with h | h
    · exact key _ (Or.inl (Or.inl h))
    · exact key _ (Or.inr (Or.inr h))
  · exact fun h => (W.arc_mem_shell i t ⟨h0, h1⟩).2 (interior_subset h)

/-- Every point of an arc lies in the outer ball. -/
theorem arc_mem_outer (W : BallWiring B PI PO B' PI' PO') (i : Fin W.arcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : W.arc i t ∈ B' := by
  have key : ∀ p ∈ (PI ∪ PO) ∪ (PI' ∪ PO'), p ∈ B' := by
    rintro p (h | h)
    · exact interior_subset (W.subset_interior
        (frontier_subset_of_isSmoothBall W.isSmoothBall (W.inner_subset_frontier h)))
    · exact frontier_subset_of_isSmoothBall W.isSmoothBall' (W.outer_subset_frontier h)
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0]
    rcases arc_zero_mem W i with h | h
    · exact key _ (Or.inl (Or.inr h))
    · exact key _ (Or.inr (Or.inl h))
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · rw [h1]
    rcases arc_one_mem W i with h | h
    · exact key _ (Or.inl (Or.inl h))
    · exact key _ (Or.inr (Or.inr h))
  · exact interior_subset (W.arc_mem_shell i t ⟨h0, h1⟩).1

/-- An arc meets the two boundary spheres only at its ends. -/
theorem eq_zero_or_eq_one_of_mem_frontier (W : BallWiring B PI PO B' PI' PO')
    (i : Fin W.arcs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : W.arc i t ∈ frontier B ∪ frontier B') : t = 0 ∨ t = 1 := by
  by_contra hne
  push Not at hne
  have hs := W.arc_mem_shell i t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩
  rcases h with h | h
  · exact hs.2 (frontier_subset_of_isSmoothBall W.isSmoothBall h)
  · exact h.2 hs.1

/-- No point of an arc of a wiring of round balls lies in the open inner ball. -/
theorem arc_notMem_ball (W : BallWiring (closedBall c r) PI PO (closedBall c' r') PI' PO')
    (i : Fin W.arcs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : W.arc i t ∉ ball c r := by
  have h := arc_notMem_interior W i ht
  rwa [interior_closedBall _ (radius_pos W).ne'] at h

/-! ### The orientation at the marked points -/

/-- Where an arc of a wiring of round balls meets the inner sphere, its velocity is not
orthogonal to the radius. -/
theorem inner_ne_zero_of_arc_mem_sphere
    (W : BallWiring (closedBall c r) PI PO (closedBall c' r') PI' PO') (i : Fin W.arcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : W.arc i t ∈ sphere c r) :
    inner ℝ (deriv (W.arc i) t) (W.arc i t - c) ≠ 0 := fun h0 => by
  have h1 := W.arc_transverse_inner i t ht
  rw [frontier_closedBall _ (radius_pos W).ne'] at h1
  exact h1 (mem_tangentConeAt_sphere (radius_pos W) h h0)

/-- Where an arc of a wiring of round balls meets the outer sphere, its velocity is not
orthogonal to the radius. -/
theorem inner_ne_zero_of_arc_mem_outer_sphere
    (W : BallWiring (closedBall c r) PI PO (closedBall c' r') PI' PO') (i : Fin W.arcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : W.arc i t ∈ sphere c' r') :
    inner ℝ (deriv (W.arc i) t) (W.arc i t - c') ≠ 0 := fun h0 => by
  have h1 := W.arc_transverse_outer i t ht
  rw [frontier_closedBall _ (outer_radius_pos W).ne'] at h1
  exact h1 (mem_tangentConeAt_sphere (outer_radius_pos W) h h0)

/-- Where an arc meets an output of the inner ball, it leaves the inner ball. -/
theorem inner_pos_of_arc_mem_outputs
    (W : BallWiring (closedBall c r) PI PO (closedBall c' r') PI' PO') (i : Fin W.arcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : W.arc i t ∈ PO) :
    0 < inner ℝ (deriv (W.arc i) t) (W.arc i t - c) := by
  have hs : W.arc i t ∈ sphere c r := inner_subset_sphere W (Or.inr h)
  have hf : W.arc i t ∈ frontier (closedBall c r) := W.inner_subset_frontier (Or.inr h)
  have hne := inner_ne_zero_of_arc_mem_sphere W i ht hs
  rcases eq_zero_or_eq_one_of_mem_frontier W i ht (Or.inl hf) with rfl | rfl
  · have hd : HasDerivAt (W.arc i) (deriv (W.arc i) 0) 0 :=
      ((W.arc_contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
    exact lt_of_le_of_ne
      (inner_hasDerivAt_zero_nonneg_of_notMem_ball (fun t ht => arc_notMem_ball W i ht) hs hd)
      hne.symm
  · exact absurd (arc_one_mem W i) (Set.disjoint_left.1 (disjoint_starts_ends W) (Or.inl h))

/-- Where an arc meets an input of the inner ball, it enters the inner ball. -/
theorem inner_neg_of_arc_mem_inputs
    (W : BallWiring (closedBall c r) PI PO (closedBall c' r') PI' PO') (i : Fin W.arcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : W.arc i t ∈ PI) :
    inner ℝ (deriv (W.arc i) t) (W.arc i t - c) < 0 := by
  have hs : W.arc i t ∈ sphere c r := inner_subset_sphere W (Or.inl h)
  have hf : W.arc i t ∈ frontier (closedBall c r) := W.inner_subset_frontier (Or.inl h)
  have hne := inner_ne_zero_of_arc_mem_sphere W i ht hs
  rcases eq_zero_or_eq_one_of_mem_frontier W i ht (Or.inl hf) with rfl | rfl
  · exact absurd (Or.inl h) (Set.disjoint_left.1 (disjoint_starts_ends W) (arc_zero_mem W i))
  · have hd : HasDerivAt (W.arc i) (deriv (W.arc i) 1) 1 :=
      ((W.arc_contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
    exact lt_of_le_of_ne
      (inner_hasDerivAt_one_nonpos_of_notMem_ball (fun t ht => arc_notMem_ball W i ht) hs hd)
      hne

/-- Where an arc meets an input of the outer ball, it enters the outer ball. -/
theorem inner_neg_of_arc_mem_outer_inputs
    (W : BallWiring (closedBall c r) PI PO (closedBall c' r') PI' PO') (i : Fin W.arcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : W.arc i t ∈ PI') :
    inner ℝ (deriv (W.arc i) t) (W.arc i t - c') < 0 := by
  have hs : W.arc i t ∈ sphere c' r' := outer_subset_sphere W (Or.inl h)
  have hf : W.arc i t ∈ frontier (closedBall c' r') := W.outer_subset_frontier (Or.inl h)
  have hne := inner_ne_zero_of_arc_mem_outer_sphere W i ht hs
  rcases eq_zero_or_eq_one_of_mem_frontier W i ht (Or.inr hf) with rfl | rfl
  · have hd : HasDerivAt (W.arc i) (deriv (W.arc i) 0) 0 :=
      ((W.arc_contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
    exact lt_of_le_of_ne
      (inner_hasDerivAt_zero_nonpos (fun t ht => arc_mem_outer W i ht) hs hd) hne
  · exact absurd (arc_one_mem W i) (Set.disjoint_left.1 (disjoint_starts_ends W) (Or.inr h))

/-- Where an arc meets an output of the outer ball, it leaves the outer ball. -/
theorem inner_pos_of_arc_mem_outer_outputs
    (W : BallWiring (closedBall c r) PI PO (closedBall c' r') PI' PO') (i : Fin W.arcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : W.arc i t ∈ PO') :
    0 < inner ℝ (deriv (W.arc i) t) (W.arc i t - c') := by
  have hs : W.arc i t ∈ sphere c' r' := outer_subset_sphere W (Or.inr h)
  have hf : W.arc i t ∈ frontier (closedBall c' r') := W.outer_subset_frontier (Or.inr h)
  have hne := inner_ne_zero_of_arc_mem_outer_sphere W i ht hs
  rcases eq_zero_or_eq_one_of_mem_frontier W i ht (Or.inr hf) with rfl | rfl
  · exact absurd (Or.inr h) (Set.disjoint_left.1 (disjoint_starts_ends W) (arc_zero_mem W i))
  · have hd : HasDerivAt (W.arc i) (deriv (W.arc i) 1) 1 :=
      ((W.arc_contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
    exact lt_of_le_of_ne
      (inner_hasDerivAt_one_nonneg (fun t ht => arc_mem_outer W i ht) hs hd) hne.symm

/-- An arc of a wiring does not run along a boundary sphere: a curve in the boundary sphere of
the inner ball has nowhere the position and the velocity of an arc. -/
theorem deriv_ne_of_forall_mem_frontier (W : BallWiring B PI PO B' PI' PO') (i : Fin W.arcs)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {σ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hσ : ∀ u, σ u ∈ frontier B) (hd : DifferentiableAt ℝ σ s) (hs : σ s = W.arc i t) :
    deriv σ s ≠ deriv (W.arc i) t := fun h =>
  W.arc_transverse_inner i t ht (hs ▸ h ▸ hasDerivAt_mem_tangentConeAt hd.hasDerivAt hσ)

/-! ### The framing -/

/-- The framing of an arc vanishes nowhere. -/
theorem arcFrame_ne_zero (W : BallWiring B PI PO B' PI' PO') (i : Fin W.arcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : W.arcFrame i t ≠ 0 := fun h =>
  W.arcFrame_ne_smul i t ht 0 (by rw [h, zero_smul])

/-- The velocity of an arc is not a framing of it. -/
theorem arcFrame_ne_deriv (W : BallWiring B PI PO B' PI' PO') (i : Fin W.arcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : W.arcFrame i t ≠ deriv (W.arc i) t := fun h =>
  W.arcFrame_ne_smul i t ht 1 (by rw [h, one_smul])

/-! ### Examples -/

/-- The wiring without arcs of a smooth ball without marked points into a smooth ball without
marked points that contains it in its interior. -/
def emptyWiring (hB : IsSmoothBall B) (hB' : IsSmoothBall B') (h : B ⊆ interior B') :
    BallWiring B ∅ ∅ B' ∅ ∅ where
  isSmoothBall := hB
  isSmoothBall' := hB'
  subset_interior := h
  inner_subset_frontier := by simp
  outer_subset_frontier := by simp
  inner_ncard_eq := rfl
  arcs := 0
  arc := fun i => i.elim0
  arcFrame := fun i => i.elim0
  arc_contDiff := fun i => i.elim0
  arcFrame_contDiff := fun i => i.elim0
  arc_deriv_ne_zero := fun i => i.elim0
  arc_injective := fun i => i.elim0
  arc_mem_shell := fun i => i.elim0
  range_arc_zero := by simp
  range_arc_one := by simp
  arc_transverse_inner := fun i => i.elim0
  arc_transverse_outer := fun i => i.elim0
  arcFrame_ne_smul := fun i => i.elim0

/-- A set without marked points can be wired into a set without marked points exactly when both
are smooth balls and the first lies in the interior of the second. -/
theorem nonempty_empty_iff :
    Nonempty (BallWiring B ∅ ∅ B' ∅ ∅) ↔ IsSmoothBall B ∧ IsSmoothBall B' ∧ B ⊆ interior B' :=
  ⟨fun ⟨W⟩ => ⟨W.isSmoothBall, W.isSmoothBall', W.subset_interior⟩,
    fun h => ⟨emptyWiring h.1 h.2.1 h.2.2⟩⟩

/-- A wiring between balls without marked points has no arcs: there are no closed components and
no arcs that end elsewhere. -/
theorem arcs_eq_zero_of_empty (W : BallWiring B ∅ ∅ B' ∅ ∅) : W.arcs = 0 := by
  rw [← ncard_starts W, union_empty, ncard_empty]

/-- A wiring of round balls, from arcs in the open shell between the two spheres whose velocity
is not orthogonal to the radius where they meet a sphere. -/
def ofRound (hr : 0 < r) (hsub : closedBall c r ⊆ ball c' r') (hin : PI ∪ PO ⊆ sphere c r)
    (hout : PI' ∪ PO' ⊆ sphere c' r') (hcard : PI.ncard = PO.ncard) (arcs : ℕ)
    (arc arcFrame : Fin arcs → ℝ → EuclideanSpace ℝ (Fin 3))
    (harc : ∀ i, ContDiff ℝ ∞ (arc i)) (hframe : ∀ i, ContDiff ℝ ∞ (arcFrame i))
    (hderiv : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (arc i) t ≠ 0)
    (hinj : ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      arc i t = arc i' t' → i = i' ∧ t = t')
    (hshell : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, arc i t ∈ ball c' r' \ closedBall c r)
    (hzero : range (fun i => arc i 0) = PO ∪ PI') (hone : range (fun i => arc i 1) = PI ∪ PO')
    (htr : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, arc i t ∈ sphere c r →
      inner ℝ (deriv (arc i) t) (arc i t - c) ≠ 0)
    (htr' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, arc i t ∈ sphere c' r' →
      inner ℝ (deriv (arc i) t) (arc i t - c') ≠ 0)
    (hsmul : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : ℝ, arcFrame i t ≠ a • deriv (arc i) t) :
    BallWiring (closedBall c r) PI PO (closedBall c' r') PI' PO' :=
  have hr' : 0 < r' := pos_of_mem_ball (hsub (mem_closedBall_self hr.le))
  { isSmoothBall := isSmoothBall_closedBall hr
    isSmoothBall' := isSmoothBall_closedBall hr'
    subset_interior := by rwa [interior_closedBall _ hr'.ne']
    inner_subset_frontier := by rwa [frontier_closedBall _ hr.ne']
    outer_subset_frontier := by rwa [frontier_closedBall _ hr'.ne']
    inner_ncard_eq := hcard
    arcs := arcs
    arc := arc
    arcFrame := arcFrame
    arc_contDiff := harc
    arcFrame_contDiff := hframe
    arc_deriv_ne_zero := hderiv
    arc_injective := hinj
    arc_mem_shell := by rwa [interior_closedBall _ hr'.ne']
    range_arc_zero := hzero
    range_arc_one := hone
    arc_transverse_inner := fun i t ht => notMem_tangentConeAt_frontier_closedBall (htr i t ht)
    arc_transverse_outer := fun i t ht => notMem_tangentConeAt_frontier_closedBall (htr' i t ht)
    arcFrame_ne_smul := hsmul }

/-- A round ball without marked points can be wired into a round ball without marked points
exactly when it has positive radius and lies in the interior of the other ball. -/
theorem nonempty_empty_closedBall_iff :
    Nonempty (BallWiring (closedBall c r) ∅ ∅ (closedBall c' r') ∅ ∅) ↔
      0 < r ∧ dist c c' + r < r' := by
  refine ⟨fun ⟨W⟩ => ⟨radius_pos W, dist_add_lt W⟩, fun h => ?_⟩
  have hr' : 0 < r' := by linarith [h.1, h.2, dist_nonneg (x := c) (y := c')]
  refine ⟨emptyWiring (isSmoothBall_closedBall h.1) (isSmoothBall_closedBall hr') ?_⟩
  rw [interior_closedBall _ hr'.ne']
  exact fun p hp => mem_ball.2 (by linarith [dist_triangle p c c', mem_closedBall.1 hp, h.2])

/-- The radial wiring of a round ball into a larger round ball with the same centre, along the
line through the centre in the direction of the unit vector `v`: the two segments of this line
between the spheres, framed by a constant vector `w` that is not a multiple of `v`. The first runs
from the input of the outer ball to the input of the inner ball, the second from the output of the
inner ball to the output of the outer ball. -/
noncomputable def radial (c : EuclideanSpace ℝ (Fin 3)) {r r' : ℝ} (hr : 0 < r) (hrr' : r < r')
    {v w : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) (hw : ∀ a : ℝ, w ≠ a • v) :
    BallWiring (closedBall c r) {chord c r v 0} {chord c r v 1} (closedBall c r')
      {chord c r' v 0} {chord c r' v 1} :=
  ofRound (hr := hr) (hsub := Metric.closedBall_subset_ball hrr')
    (hin := by
      rintro p (rfl | rfl)
      · exact chord_zero_mem_sphere hr hv
      · exact chord_one_mem_sphere hr hv)
    (hout := by
      rintro p (rfl | rfl)
      · exact chord_zero_mem_sphere (hr.trans hrr') hv
      · exact chord_one_mem_sphere (hr.trans hrr') hv)
    (hcard := by rw [ncard_singleton, ncard_singleton])
    (arcs := 2) (arc := radialArc c v r r') (arcFrame := fun _ _ => w)
    (harc := contDiff_radialArc) (hframe := fun _ => contDiff_const)
    (hderiv := fun i t _ => deriv_radialArc_ne_zero hrr' hv i t)
    (hinj := fun i i' _ ht _ ht' h => radialArc_injective hr hrr' hv i i' ht ht' h)
    (hshell := fun i _ ht => radialArc_mem_shell hr hrr' hv i ht)
    (hzero := range_radialArc_zero) (hone := range_radialArc_one)
    (htr := fun i _ ht _ => inner_deriv_radialArc_ne_zero hr hrr' hv i ht)
    (htr' := fun i _ ht _ => inner_deriv_radialArc_ne_zero hr hrr' hv i ht)
    (hsmul := fun i t _ a => by
      rw [deriv_radialArc, smul_smul]
      exact hw _)

/-- A braid in the shell between the unit ball and the ball of radius `2` about the origin: two
arcs that make a quarter of a full turn about the third axis on their way from one sphere to the
other. The first runs from the input `(0, -2, 0)` of the outer ball to the input `(-1, 0, 0)` of
the inner ball, the second from the output `(1, 0, 0)` of the inner ball to the output
`(0, 2, 0)` of the outer ball; both are framed by the direction of the axis. -/
noncomputable def spiral :
    BallWiring (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) {vec (-1) 0 0} {vec 1 0 0}
      (closedBall 0 2) {vec 0 (-2) 0} {vec 0 2 0} :=
  ofRound (hr := one_pos) (hsub := Metric.closedBall_subset_ball one_lt_two)
    (hin := by
      rintro p (rfl | rfl) <;> rw [vec_mem_sphere_iff] <;> norm_num)
    (hout := by
      rintro p (rfl | rfl) <;>
      · rw [mem_sphere]
        exact (sq_eq_sq₀ dist_nonneg zero_le_two).1 (by rw [dist_vec_zero_sq]; norm_num))
    (hcard := by rw [ncard_singleton, ncard_singleton])
    (arcs := 2)
    (arc := fun i => polarArc (if i = 0 then -2 else 1) 1 (if i = 0 then Real.pi / 2 else 0)
      (if i = 0 then -(Real.pi / 2) else Real.pi / 2))
    (arcFrame := fun _ _ => vec 0 0 1)
    (harc := fun _ => contDiff_polarArc) (hframe := fun _ => contDiff_const)
    (hderiv := fun _ t _ => deriv_polarArc_ne_zero one_ne_zero t)
    (hinj := fun i i' t ht t' ht' h => by
      have hπ := Real.pi_pos
      have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
          polarArc (-2) 1 (Real.pi / 2) (-(Real.pi / 2)) s ≠ polarArc 1 1 0 (Real.pi / 2) s' := by
        intro s hs s' hs' e
        have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
        have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e
        simp only [polarArc_apply_zero, polarArc_apply_one] at e0 e1
        have hu := sin_add_cos_pos (u := Real.pi / 2 + -(Real.pi / 2) * s)
          (by nlinarith [hs.1, hs.2]) (by nlinarith [hs.1, hs.2])
        have hu' := sin_add_cos_pos (u := 0 + Real.pi / 2 * s')
          (by nlinarith [hs'.1, hs'.2]) (by nlinarith [hs'.1, hs'.2])
        nlinarith [mul_pos (by linarith [hs.2] : (0 : ℝ) < 2 - s) hu,
          mul_pos (by linarith [hs'.1] : (0 : ℝ) < 1 + s') hu']
      by_cases hi : i = 0 <;> by_cases hi' : i' = 0
      · simp only [if_pos hi, if_pos hi'] at h
        refine ⟨hi.trans hi'.symm, polarArc_injOn one_ne_zero (fun s hs s' hs' => ?_) ht ht' h⟩
        nlinarith [hs.2, hs'.2]
      · simp only [if_pos hi, if_neg hi'] at h
        exact absurd h (key t ht t' ht')
      · simp only [if_neg hi, if_pos hi'] at h
        exact absurd h.symm (key t' ht' t ht)
      · simp only [if_neg hi, if_neg hi'] at h
        refine ⟨(Fin.eq_one_of_ne_zero i hi).trans (Fin.eq_one_of_ne_zero i' hi').symm,
          polarArc_injOn one_ne_zero (fun s hs s' hs' => ?_) ht ht' h⟩
        nlinarith [hs.1, hs'.1])
    (hshell := fun i t ht => by
      have hd := dist_polarArc_zero_sq (ρ₀ := if i = 0 then -2 else 1) (ρ₁ := 1)
        (θ₀ := if i = 0 then Real.pi / 2 else 0)
        (θ₁ := if i = 0 then -(Real.pi / 2) else Real.pi / 2) t
      have hn := dist_nonneg (x := polarArc (if i = 0 then -2 else 1) 1
        (if i = 0 then Real.pi / 2 else 0) (if i = 0 then -(Real.pi / 2) else Real.pi / 2) t)
        (y := 0)
      rw [mem_sdiff, mem_ball, mem_closedBall, not_le]
      by_cases hi : i = 0
      · simp only [if_pos hi] at hd hn ⊢
        constructor <;> nlinarith [ht.1, ht.2]
      · simp only [if_neg hi] at hd hn ⊢
        constructor <;> nlinarith [ht.1, ht.2])
    (hzero := by
      ext p
      simp only [mem_range, polarArc_zero, Fin.exists_fin_two, mem_union, mem_singleton_iff,
        if_pos, Fin.isValue, one_ne_zero, if_false, polar_zero, polar_pi_div_two]
      exact ⟨fun h => h.symm.imp Eq.symm Eq.symm, fun h => h.symm.imp Eq.symm Eq.symm⟩)
    (hone := by
      ext p
      have h0 : polar (-2 + 1) (Real.pi / 2 + -(Real.pi / 2)) = vec (-1) 0 0 := by
        rw [add_neg_cancel, polar_zero]
        norm_num
      have h1 : polar (1 + 1) (0 + Real.pi / 2) = vec 0 2 0 := by
        rw [zero_add, polar_pi_div_two]
        norm_num
      simp only [mem_range, polarArc_one, Fin.exists_fin_two, mem_union, mem_singleton_iff,
        if_pos, Fin.isValue, one_ne_zero, if_false, h0, h1]
      exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩)
    (htr := fun i t ht _ => by
      rw [inner_deriv_polarArc, one_mul]
      by_cases hi : i = 0
      · rw [if_pos hi]
        exact ne_of_lt (by linarith [ht.2])
      · rw [if_neg hi]
        exact ne_of_gt (by linarith [ht.1]))
    (htr' := fun i t ht _ => by
      rw [inner_deriv_polarArc, one_mul]
      by_cases hi : i = 0
      · rw [if_pos hi]
        exact ne_of_lt (by linarith [ht.2])
      · rw [if_neg hi]
        exact ne_of_gt (by linarith [ht.1]))
    (hsmul := fun _ t _ a => vec_ne_smul_deriv_polarArc t a)

/-- The first arc of the radial wiring joins the inputs of the two balls and the second arc joins
their outputs. -/
theorem radial_arc_ends (hr : 0 < r) (hrr' : r < r') {v w : EuclideanSpace ℝ (Fin 3)}
    (hv : ‖v‖ = 1) (hw : ∀ a : ℝ, w ≠ a • v) :
    (radial c hr hrr' hv hw).arc ⟨0, two_pos⟩ 0 = chord c r' v 0 ∧
      (radial c hr hrr' hv hw).arc ⟨0, two_pos⟩ 1 = chord c r v 0 ∧
      (radial c hr hrr' hv hw).arc ⟨1, one_lt_two⟩ 0 = chord c r v 1 ∧
      (radial c hr hrr' hv hw).arc ⟨1, one_lt_two⟩ 1 = chord c r' v 1 :=
  ⟨radialArc_zero_zero, radialArc_zero_one, radialArc_one_zero, radialArc_one_one⟩

/-- The first arc of the braid runs from the input of the outer ball to the input of the inner
ball and the second arc from the output of the inner ball to the output of the outer ball. -/
theorem spiral_arc_ends :
    spiral.arc ⟨0, two_pos⟩ 0 = vec 0 (-2) 0 ∧ spiral.arc ⟨0, two_pos⟩ 1 = vec (-1) 0 0 ∧
      spiral.arc ⟨1, one_lt_two⟩ 0 = vec 1 0 0 ∧ spiral.arc ⟨1, one_lt_two⟩ 1 = vec 0 2 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show polarArc (if (0 : Fin 2) = 0 then -2 else 1) 1
      (if (0 : Fin 2) = 0 then Real.pi / 2 else 0)
      (if (0 : Fin 2) = 0 then -(Real.pi / 2) else Real.pi / 2) 0 = _
    simp only [if_pos, polarArc_zero, polar_pi_div_two]
  · show polarArc (if (0 : Fin 2) = 0 then -2 else 1) 1
      (if (0 : Fin 2) = 0 then Real.pi / 2 else 0)
      (if (0 : Fin 2) = 0 then -(Real.pi / 2) else Real.pi / 2) 1 = _
    simp only [if_pos, polarArc_one, add_neg_cancel, polar_zero]
    norm_num
  · show polarArc (if (1 : Fin 2) = 0 then -2 else 1) 1
      (if (1 : Fin 2) = 0 then Real.pi / 2 else 0)
      (if (1 : Fin 2) = 0 then -(Real.pi / 2) else Real.pi / 2) 0 = _
    simp only [Fin.isValue, one_ne_zero, if_false, polarArc_zero, polar_zero]
  · show polarArc (if (1 : Fin 2) = 0 then -2 else 1) 1
      (if (1 : Fin 2) = 0 then Real.pi / 2 else 0)
      (if (1 : Fin 2) = 0 then -(Real.pi / 2) else Real.pi / 2) 1 = _
    simp only [Fin.isValue, one_ne_zero, if_false, polarArc_one, zero_add, polar_pi_div_two]
    norm_num

/-- The arcs of the braid run from one sphere to the other without turning back: at the parameter
`t` the first arc is at the distance `2 - t` from the centre and the second at the distance
`1 + t`. -/
theorem dist_spiral_arc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (spiral.arc ⟨0, two_pos⟩ t) 0 = 2 - t ∧ dist (spiral.arc ⟨1, one_lt_two⟩ t) 0 = 1 + t := by
  constructor
  · show dist (polarArc (if (0 : Fin 2) = 0 then -2 else 1) 1 _ _ t) 0 = _
    rw [if_pos rfl]
    exact (sq_eq_sq₀ dist_nonneg (by linarith [ht.2])).1
      (by rw [dist_polarArc_zero_sq]; ring)
  · show dist (polarArc (if (1 : Fin 2) = 0 then -2 else 1) 1 _ _ t) 0 = _
    rw [if_neg one_ne_zero]
    exact (sq_eq_sq₀ dist_nonneg (by linarith [ht.1])).1
      (by rw [dist_polarArc_zero_sq]; ring)

/-- The arcs of the braid are not radial: half-way the arc that starts at `(1, 0, 0)` is on the
diagonal of the first two coordinates. -/
theorem spiral_arc_half :
    spiral.arc ⟨1, one_lt_two⟩ (1 / 2) = vec (3 / 2 * (√2 / 2)) (3 / 2 * (√2 / 2)) 0 := by
  show polarArc (if (1 : Fin 2) = 0 then -2 else 1) 1
    (if (1 : Fin 2) = 0 then Real.pi / 2 else 0)
    (if (1 : Fin 2) = 0 then -(Real.pi / 2) else Real.pi / 2) (1 / 2) = _
  have h : (0 : ℝ) + Real.pi / 2 * (1 / 2) = Real.pi / 4 := by ring
  simp only [Fin.isValue, one_ne_zero, if_false, polarArc, polar, h, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  norm_num

/-! ### Images under diffeomorphisms -/

/-- The image of a wiring under a diffeomorphism `g` of the space: a wiring of the image of the
inner ball into the image of the outer ball, whose arcs are the images of the arcs, framed by the
images of the framing vectors under the derivative of `g`. -/
noncomputable def map (g : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3))
    (W : BallWiring B PI PO B' PI' PO') :
    BallWiring (g '' B) (g '' PI) (g '' PO) (g '' B') (g '' PI') (g '' PO') where
  isSmoothBall := isSmoothBall_image g W.isSmoothBall
  isSmoothBall' := isSmoothBall_image g W.isSmoothBall'
  subset_interior := by
    rw [← image_interior_diffeomorph]
    exact image_mono W.subset_interior
  inner_subset_frontier := by
    rw [← image_union, ← image_frontier_diffeomorph]
    exact image_mono W.inner_subset_frontier
  outer_subset_frontier := by
    rw [← image_union, ← image_frontier_diffeomorph]
    exact image_mono W.outer_subset_frontier
  inner_ncard_eq := by
    have hg : Function.Injective (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
      g.injective
    rw [ncard_image_of_injective _ hg, ncard_image_of_injective _ hg, W.inner_ncard_eq]
  arcs := W.arcs
  arc := fun i => g ∘ W.arc i
  arcFrame := fun i t => fderiv ℝ g (W.arc i t) (W.arcFrame i t)
  arc_contDiff := fun i => g.contDiff.comp (W.arc_contDiff i)
  arcFrame_contDiff := fun i =>
    ((g.contDiff.fderiv_right (m := ∞) le_rfl).comp (W.arc_contDiff i)).clm_apply
      (W.arcFrame_contDiff i)
  arc_deriv_ne_zero := fun i t ht h => by
    rw [deriv_diffeomorph_comp g
      ((W.arc_contDiff i).differentiable (by simp)).differentiableAt] at h
    exact W.arc_deriv_ne_zero i t ht (fderiv_diffeomorph_injective g _ (by rw [h, map_zero]))
  arc_injective := fun i i' t ht t' ht' h => W.arc_injective i i' t ht t' ht' (g.injective h)
  arc_mem_shell := fun i t ht => by
    refine ⟨?_, ?_⟩
    · rw [← image_interior_diffeomorph]
      exact mem_image_of_mem g (W.arc_mem_shell i t ht).1
    · rintro ⟨q, hq, e⟩
      exact (W.arc_mem_shell i t ht).2 (g.injective e ▸ hq)
  range_arc_zero := by
    rw [← image_union, ← W.range_arc_zero, ← range_comp]
    rfl
  range_arc_one := by
    rw [← image_union, ← W.range_arc_one, ← range_comp]
    rfl
  arc_transverse_inner := fun i t ht h => by
    rw [deriv_diffeomorph_comp g ((W.arc_contDiff i).differentiable (by simp)).differentiableAt,
      ← image_frontier_diffeomorph] at h
    exact W.arc_transverse_inner i t ht ((fderiv_mem_tangentConeAt_image_iff g).1 h)
  arc_transverse_outer := fun i t ht h => by
    rw [deriv_diffeomorph_comp g ((W.arc_contDiff i).differentiable (by simp)).differentiableAt,
      ← image_frontier_diffeomorph] at h
    exact W.arc_transverse_outer i t ht ((fderiv_mem_tangentConeAt_image_iff g).1 h)
  arcFrame_ne_smul := fun i t ht a h => by
    rw [deriv_diffeomorph_comp g
      ((W.arc_contDiff i).differentiable (by simp)).differentiableAt, ← map_smul] at h
    exact W.arcFrame_ne_smul i t ht a (fderiv_diffeomorph_injective g _ h)

/-- The arcs of the image of a wiring under a diffeomorphism are the images of its arcs. -/
theorem map_arc (g : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3))
    (W : BallWiring B PI PO B' PI' PO') (i : Fin W.arcs) (t : ℝ) :
    (map g W).arc i t = g (W.arc i t) :=
  rfl

/-- The diffeomorphism of three-space that doubles the first coordinate. -/
noncomputable def stretch : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := vec (2 * x 0) (x 1) (x 2)
  invFun y := vec (y 0 / 2) (y 1) (y 2)
  left_inv x := by
    simp only [vec_apply_zero, vec_apply_one, vec_apply_two, mul_div_cancel_left₀ _
      (two_ne_zero' ℝ)]
    exact (eq_vec x).symm
  right_inv y := by
    simp only [vec_apply_zero, vec_apply_one, vec_apply_two, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    exact (eq_vec y).symm
  contMDiff_toFun := (contDiff_vec
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).contMDiff
  contMDiff_invFun := (contDiff_vec
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.div_const 2)
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).contMDiff

/-- The solid ellipsoid about the origin with the half-axes `2 ρ`, `ρ`, `ρ`. -/
def ellipsoid (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (x 0 / 2) ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ ρ ^ 2}

/-- Doubling the first coordinate carries the round ball of radius `ρ` about the origin onto the
solid ellipsoid with the half-axes `2 ρ`, `ρ`, `ρ`. -/
theorem image_stretch_closedBall {ρ : ℝ} (hρ : 0 ≤ ρ) :
    stretch '' closedBall 0 ρ = ellipsoid ρ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_zero_right] at hx
    have h1 : ‖x‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
    rw [eq_vec x, norm_sq_vec] at h1
    show (vec (2 * x 0) (x 1) (x 2) 0 / 2) ^ 2 + vec (2 * x 0) (x 1) (x 2) 1 ^ 2
      + vec (2 * x 0) (x 1) (x 2) 2 ^ 2 ≤ ρ ^ 2
    rw [vec_apply_zero, vec_apply_one, vec_apply_two, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    exact h1
  · intro hy
    refine ⟨vec (y 0 / 2) (y 1) (y 2), ?_, stretch.right_inv y⟩
    rw [mem_closedBall, dist_zero_right]
    exact (sq_le_sq₀ (norm_nonneg _) hρ).1 (by rw [norm_sq_vec]; exact hy)

/-- A solid ellipsoid is a smooth ball. -/
theorem isSmoothBall_ellipsoid {ρ : ℝ} (hρ : 0 < ρ) : IsSmoothBall (ellipsoid ρ) := by
  rw [← image_stretch_closedBall hρ.le]
  exact isSmoothBall_image stretch (isSmoothBall_closedBall hρ)

/-- The solid ellipsoid with the half-axes `2`, `1`, `1` is not a round ball. -/
theorem ellipsoid_ne_closedBall : ellipsoid 1 ≠ closedBall c r := fun h => by
  have hmem : ∀ a b d : ℝ, vec a b d ∈ ellipsoid 1 ↔ (a / 2) ^ 2 + b ^ 2 + d ^ 2 ≤ 1 ^ 2 :=
    fun a b d => by
      show (vec a b d 0 / 2) ^ 2 + vec a b d 1 ^ 2 + vec a b d 2 ^ 2 ≤ 1 ^ 2 ↔ _
      rw [vec_apply_zero, vec_apply_one, vec_apply_two]
  have h1 : vec 2 0 0 ∈ closedBall c r := h ▸ (hmem 2 0 0).2 (by norm_num)
  have h2 : vec (-2) 0 0 ∈ closedBall c r := h ▸ (hmem (-2) 0 0).2 (by norm_num)
  have h3 : dist (vec 2 0 0) (vec (-2) 0 0) = 4 := by
    have e : vec 2 0 0 - vec (-2) 0 0 = (4 : ℝ) • vec 1 0 0 := by
      simp only [vec]
      module
    rw [dist_eq_norm, e, norm_smul, norm_vec_one_zero_zero]
    norm_num
  have hr : 2 ≤ r := by
    have := dist_triangle_right (vec 2 0 0) (vec (-2) 0 0) c
    rw [mem_closedBall] at h1 h2
    linarith
  have hp : ∀ s : ℝ, |s| ≤ r → (c 1 + s) ^ 2 ≤ 1 := by
    intro s hs
    have h4 : c + s • vec 0 1 0 ∈ closedBall c r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_vec_zero_one_zero,
        mul_one]
      exact hs
    rw [← h, eq_vec (c + s • vec 0 1 0), hmem] at h4
    have h5 : (c + s • vec 0 1 0) 1 = c 1 + s := by
      simp
    rw [h5] at h4
    nlinarith [sq_nonneg ((c + s • vec 0 1 0) 0 / 2), sq_nonneg ((c + s • vec 0 1 0) 2)]
  have h6 := hp r (by rw [abs_of_nonneg (by linarith)])
  have h7 := hp (-r) (by rw [abs_neg, abs_of_nonneg (by linarith)])
  nlinarith [sq_nonneg (c 1), mul_self_le_mul_self (zero_le_two (α := ℝ)) hr]

/-- There is a wiring of the solid ellipsoid with the half-axes `2`, `1`, `1` into the solid
ellipsoid with the half-axes `4`, `2`, `2`, with one input and one output on each boundary: the
image of a radial wiring of round balls under the doubling of the first coordinate. -/
theorem nonempty_ellipsoid :
    Nonempty (BallWiring (ellipsoid 1) {vec (-2) 0 0} {vec 2 0 0} (ellipsoid 2) {vec (-4) 0 0}
      {vec 4 0 0}) := by
  have hw : ∀ a : ℝ, vec 0 0 1 ≠ a • vec 1 0 0 := fun a h => by
    rw [smul_vec, vec_eq_iff] at h
    norm_num at h
  have hs : ∀ a : ℝ, stretch (vec a 0 0) = vec (2 * a) 0 0 := fun a => by
    show vec (2 * vec a 0 0 0) (vec a 0 0 1) (vec a 0 0 2) = _
    rw [vec_apply_zero, vec_apply_one, vec_apply_two]
  have hc : ∀ ρ : ℝ, ∀ t : ℝ,
      chord 0 ρ (vec 1 0 0) t = vec (ρ * (2 * t - 1)) 0 0 := fun ρ t => by
    rw [chord, smul_vec, zero_add, mul_one, mul_zero]
  have W := map stretch (radial 0 one_pos one_lt_two norm_vec_one_zero_zero hw)
  rw [image_stretch_closedBall zero_le_one, image_stretch_closedBall zero_le_two, image_singleton,
    image_singleton, image_singleton, image_singleton, hc, hc, hc, hc, hs, hs, hs, hs] at W
  norm_num at W
  exact ⟨W⟩

/-! ### Joining a tangle to a wiring -/

/-- The set of points of a wiring: the union of its arcs. -/
def points (W : BallWiring B PI PO B' PI' PO') : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ i, W.arc i '' Icc (0 : ℝ) 1

/-- The vectors that point in the direction of the orientation of a wiring: the pairs `(p, w)` of
a point `p` of an arc and a positive multiple `w` of the velocity of the arc at `p`. -/
def tangents (W : BallWiring B PI PO B' PI' PO') :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧ q = (W.arc i t, a • deriv (W.arc i) t)}

/-- The vectors that point from a wiring to the side of its parallel: the pairs `(p, w)` of a
point `p` of an arc and the sum `w` of a positive multiple of the framing of the arc at `p` and a
multiple of its velocity. -/
def framings (W : BallWiring B PI PO B' PI' PO') :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, ∃ a b : ℝ, 0 < a ∧
    q = (W.arc i t, a • W.arcFrame i t + b • deriv (W.arc i) t)}

/-- The vectors that point from a framed tangle to the side of its parallel: the pairs `(p, w)`
of a point `p` of a component and the sum `w` of a positive multiple of the framing of the
component at `p` and a multiple of its velocity. -/
def tangleFramings (T : FramedBallTangle c r PI PO) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {q | (∃ i, ∃ t ∈ Icc (0 : ℝ) 1, ∃ a b : ℝ, 0 < a ∧
      q = (T.arc i t, a • T.arcFrame i t + b • deriv (T.arc i) t)) ∨
    ∃ j t, ∃ a b : ℝ, 0 < a ∧
      q = (T.circle j t, a • T.circleFrame j t + b • deriv (T.circle j) t)}

/-- The framed oriented tangle `T'` of the outer ball is the tangle `T` of the inner ball joined
to the arcs of the wiring `W`: the points of `T'` are those of `T` and of the arcs of `W`, and
the orientation and the side of the parallel of `T'` are at every point those of `T` or of `W`. -/
def IsJoin (W : BallWiring (closedBall c r) PI PO (closedBall c' r') PI' PO')
    (T : FramedBallTangle c r PI PO) (T' : FramedBallTangle c' r' PI' PO') : Prop :=
  T'.carrier = T.carrier ∪ points W ∧ T'.tangents = T.tangents ∪ tangents W ∧
    tangleFramings T' = tangleFramings T ∪ framings W

/-- The arcs of a wiring lie in the closed shell between the two boundary spheres. -/
theorem points_subset_shell (W : BallWiring B PI PO B' PI' PO') :
    points W ⊆ B' \ interior B := by
  intro p hp
  obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
  exact ⟨arc_mem_outer W i ht, arc_notMem_interior W i ht⟩

/-- The arcs of a wiring meet the boundary sphere of the inner ball exactly in the marked points
of the inner ball. -/
theorem points_inter_frontier (W : BallWiring B PI PO B' PI' PO') :
    points W ∩ frontier B = PI ∪ PO := by
  ext p
  constructor
  · rintro ⟨hp, hs⟩
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    rcases eq_zero_or_eq_one_of_mem_frontier W i ht (Or.inl hs) with rfl | rfl
    · exact Or.inr ((arc_zero_mem_frontier_iff W i).1 hs)
    · exact Or.inl ((arc_one_mem_frontier_iff W i).1 hs)
  · rintro (hp | hp)
    · obtain ⟨i, rfl⟩ := W.range_arc_one.superset (Or.inl hp)
      exact ⟨mem_iUnion.2 ⟨i, 1, right_mem_Icc.2 zero_le_one, rfl⟩,
        W.inner_subset_frontier (Or.inl hp)⟩
    · obtain ⟨i, rfl⟩ := W.range_arc_zero.superset (Or.inl hp)
      exact ⟨mem_iUnion.2 ⟨i, 0, left_mem_Icc.2 zero_le_one, rfl⟩,
        W.inner_subset_frontier (Or.inr hp)⟩

/-- The arcs of a wiring meet the boundary sphere of the outer ball exactly in the marked points
of the outer ball. -/
theorem points_inter_outer_frontier (W : BallWiring B PI PO B' PI' PO') :
    points W ∩ frontier B' = PI' ∪ PO' := by
  ext p
  constructor
  · rintro ⟨hp, hs⟩
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    rcases eq_zero_or_eq_one_of_mem_frontier W i ht (Or.inr hs) with rfl | rfl
    · exact Or.inl ((arc_zero_mem_outer_frontier_iff W i).1 hs)
    · exact Or.inr ((arc_one_mem_outer_frontier_iff W i).1 hs)
  · rintro (hp | hp)
    · obtain ⟨i, rfl⟩ := W.range_arc_zero.superset (Or.inr hp)
      exact ⟨mem_iUnion.2 ⟨i, 0, left_mem_Icc.2 zero_le_one, rfl⟩,
        W.outer_subset_frontier (Or.inl hp)⟩
    · obtain ⟨i, rfl⟩ := W.range_arc_one.superset (Or.inr hp)
      exact ⟨mem_iUnion.2 ⟨i, 1, right_mem_Icc.2 zero_le_one, rfl⟩,
        W.outer_subset_frontier (Or.inr hp)⟩

/-- The points of the image of a wiring under a diffeomorphism are the images of its points. -/
theorem points_map (g : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3))
    (W : BallWiring B PI PO B' PI' PO') : points (map g W) = g '' points W := by
  simp only [points, image_iUnion, ← image_comp]
  rfl

/-- The arcs of a wiring of round balls lie in the closed shell between the two spheres. -/
theorem points_subset_round_shell
    (W : BallWiring (closedBall c r) PI PO (closedBall c' r') PI' PO') :
    points W ⊆ closedBall c' r' \ ball c r := by
  have h := points_subset_shell W
  rwa [interior_closedBall _ (radius_pos W).ne'] at h

/-- The arcs of a wiring of round balls meet the inner sphere exactly in the marked points of the
inner ball. -/
theorem points_inter_sphere (W : BallWiring (closedBall c r) PI PO (closedBall c' r') PI' PO') :
    points W ∩ sphere c r = PI ∪ PO := by
  have h := points_inter_frontier W
  rwa [frontier_closedBall _ (radius_pos W).ne'] at h

/-- The arcs of a wiring of round balls meet the outer sphere exactly in the marked points of the
outer ball. -/
theorem points_inter_outer_sphere
    (W : BallWiring (closedBall c r) PI PO (closedBall c' r') PI' PO') :
    points W ∩ sphere c' r' = PI' ∪ PO' := by
  have h := points_inter_outer_frontier W
  rwa [frontier_closedBall _ (outer_radius_pos W).ne'] at h

/-- A tangle of the inner ball and the arcs of a wiring meet exactly in the marked points of the
inner ball. -/
theorem carrier_inter_points (W : BallWiring (closedBall c r) PI PO (closedBall c' r') PI' PO')
    (T : FramedBallTangle c r PI PO) : T.carrier ∩ points W = PI ∪ PO := by
  ext p
  constructor
  · rintro ⟨hT, hW⟩
    have hs : p ∈ sphere c r := mem_sphere.2 (le_antisymm
      (mem_closedBall.1 (carrier_subset_closedBall T.toBallTangle hT))
      (not_lt.1 fun h => (points_subset_round_shell W hW).2 (mem_ball.2 h)))
    exact (points_inter_sphere W).subset ⟨hW, hs⟩
  · intro hp
    exact ⟨((carrier_inter_sphere_eq T).superset hp).1, ((points_inter_sphere W).superset hp).1⟩

/-- The part in the inner ball of a tangle that is joined from a tangle and a wiring is the
tangle that was joined to the wiring. -/
theorem carrier_inter_closedBall_of_isJoin
    {W : BallWiring (closedBall c r) PI PO (closedBall c' r') PI' PO'}
    {T : FramedBallTangle c r PI PO} {T' : FramedBallTangle c' r' PI' PO'} (h : IsJoin W T T') :
    T'.carrier ∩ closedBall c r = T.carrier := by
  rw [h.1]
  ext p
  constructor
  · rintro ⟨hT | hW, hB⟩
    · exact hT
    · have hs : p ∈ sphere c r := mem_sphere.2 (le_antisymm (mem_closedBall.1 hB)
        (not_lt.1 fun h => (points_subset_round_shell W hW).2 (mem_ball.2 h)))
      exact ((carrier_inter_points W T).superset ((points_inter_sphere W).subset ⟨hW, hs⟩)).1
  · exact fun hT => ⟨Or.inl hT, carrier_subset_closedBall T.toBallTangle hT⟩

/-- The points of a framed diameter, by their signed distance from the centre. -/
theorem carrier_framedChord (hr : 0 < r) {v w : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1)
    (hw : ∀ a : ℝ, w ≠ a • v) :
    (framedChord c hr hv hw).carrier = (fun s : ℝ => c + s • v) '' Icc (-r) r := by
  have h := image_ray (c := c) (v := v) (α := -r) (β := 2 * r) (by linarith)
  rw [show -r + 2 * r = r by ring, ← chord_eq_ray] at h
  rw [← h]
  simp only [BallTangle.carrier, framedChord, chordTangle, iUnion_const, iUnion_of_empty,
    union_empty]

/-- The orientation of a framed diameter. -/
theorem tangents_framedChord (hr : 0 < r) {v w : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1)
    (hw : ∀ a : ℝ, w ≠ a • v) :
    (framedChord c hr hv hw).tangents = lineTangents c v (Icc (-r) r) := by
  have h := setOf_ray_tangent (c := c) (v := v) (α := -r) (β := 2 * r) (by linarith)
  rw [show -r + 2 * r = r by ring, ← chord_eq_ray] at h
  rw [← h]
  ext q
  simp only [BallTangle.tangents, framedChord, chordTangle, mem_ofPred_eq, exists_const,
    IsEmpty.exists_iff, or_false]

/-- The side of the parallel of a framed diameter. -/
theorem tangleFramings_framedChord (hr : 0 < r) {v w : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1)
    (hw : ∀ a : ℝ, w ≠ a • v) :
    tangleFramings (framedChord c hr hv hw) = lineFramings c v w (Icc (-r) r) := by
  have h := setOf_ray_framing (c := c) (v := v) (α := -r) (β := 2 * r) (by linarith) w
  rw [show -r + 2 * r = r by ring, ← chord_eq_ray] at h
  rw [← h]
  ext q
  simp only [tangleFramings, framedChord, chordTangle, mem_ofPred_eq, exists_const,
    IsEmpty.exists_iff, or_false]

/-- The points of the radial wiring, by their signed distance from the centre. -/
theorem points_radial (hr : 0 < r) (hrr' : r < r') {v w : EuclideanSpace ℝ (Fin 3)}
    (hv : ‖v‖ = 1) (hw : ∀ a : ℝ, w ≠ a • v) :
    points (radial c hr hrr' hv hw) = (fun s : ℝ => c + s • v) '' (Icc (-r') (-r) ∪ Icc r r') := by
  have h0 := image_ray (c := c) (v := v) (α := -r') (β := r' - r) (sub_pos.2 hrr')
  have h1 := image_ray (c := c) (v := v) (α := r) (β := r' - r) (sub_pos.2 hrr')
  rw [show -r' + (r' - r) = -r by ring] at h0
  rw [show r + (r' - r) = r' by ring] at h1
  rw [image_union, ← h0, ← h1]
  ext p
  simp only [points, radial, ofRound, radialArc, mem_iUnion, Fin.exists_fin_two, mem_union, if_pos,
    Fin.isValue, one_ne_zero, if_false]

/-- The orientation of the radial wiring: both arcs point in the direction `v`. -/
theorem tangents_radial (hr : 0 < r) (hrr' : r < r') {v w : EuclideanSpace ℝ (Fin 3)}
    (hv : ‖v‖ = 1) (hw : ∀ a : ℝ, w ≠ a • v) :
    tangents (radial c hr hrr' hv hw) = lineTangents c v (Icc (-r') (-r) ∪ Icc r r') := by
  have h0 := setOf_ray_tangent (c := c) (v := v) (α := -r') (β := r' - r) (sub_pos.2 hrr')
  have h1 := setOf_ray_tangent (c := c) (v := v) (α := r) (β := r' - r) (sub_pos.2 hrr')
  rw [show -r' + (r' - r) = -r by ring] at h0
  rw [show r + (r' - r) = r' by ring] at h1
  rw [lineTangents_union, ← h0, ← h1]
  ext q
  simp only [tangents, radial, ofRound, radialArc, mem_ofPred_eq, Fin.exists_fin_two, mem_union,
    if_pos, Fin.isValue, one_ne_zero, if_false]

/-- The side of the parallel of the radial wiring. -/
theorem framings_radial (hr : 0 < r) (hrr' : r < r') {v w : EuclideanSpace ℝ (Fin 3)}
    (hv : ‖v‖ = 1) (hw : ∀ a : ℝ, w ≠ a • v) :
    framings (radial c hr hrr' hv hw) = lineFramings c v w (Icc (-r') (-r) ∪ Icc r r') := by
  have h0 := setOf_ray_framing (c := c) (v := v) (α := -r') (β := r' - r) (sub_pos.2 hrr') w
  have h1 := setOf_ray_framing (c := c) (v := v) (α := r) (β := r' - r) (sub_pos.2 hrr') w
  rw [show -r' + (r' - r) = -r by ring] at h0
  rw [show r + (r' - r) = r' by ring] at h1
  rw [lineFramings_union, ← h0, ← h1]
  ext q
  simp only [framings, radial, ofRound, radialArc, mem_ofPred_eq, Fin.exists_fin_two, mem_union,
    if_pos, Fin.isValue, one_ne_zero, if_false]

/-- Joining the diameter of the inner ball to the radial wiring yields the diameter of the outer
ball, with its orientation and its framing. -/
theorem isJoin_radial (hr : 0 < r) (hrr' : r < r') {v w : EuclideanSpace ℝ (Fin 3)}
    (hv : ‖v‖ = 1) (hw : ∀ a : ℝ, w ≠ a • v) :
    IsJoin (radial c hr hrr' hv hw) (framedChord c hr hv hw)
      (framedChord c (hr.trans hrr') hv hw) := by
  have hI : Icc (-r') r' = Icc (-r) r ∪ (Icc (-r') (-r) ∪ Icc r r') := by
    rw [union_left_comm, Icc_union_Icc_eq_Icc (by linarith) hrr'.le,
      Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
  refine ⟨?_, ?_, ?_⟩
  · rw [carrier_framedChord, carrier_framedChord, points_radial, ← image_union, hI]
  · rw [tangents_framedChord, tangents_framedChord, tangents_radial, ← lineTangents_union, hI]
  · rw [tangleFramings_framedChord, tangleFramings_framedChord, framings_radial,
      ← lineFramings_union, hI]

end Knot.BallWiringSanity
