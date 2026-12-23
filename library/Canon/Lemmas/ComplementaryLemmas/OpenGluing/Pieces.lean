/-
Pieces of a Riemann surface with holes.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Components
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Pieces of a surface with holes

A Riemann surface from which coordinate discs are removed falls into pieces, one for each component.
A piece with one hole in a component of genus zero is a disc, one with two holes an annulus.

## Main definitions

* `piece`: what is left of the component of a hole.
* `BoundsDisc`: the piece is a disc.
* `IsIncreasing`: homeomorphisms of the circle that keep its orientation.

## Main results

* `boundaryParam_mem_surface`, `exists_boundaryParam_eq`: the boundary circles.
* `isPreconnected_inter_surface`: the pieces are connected.
-/

open Function Set Topology

noncomputable section

namespace ComplementaryLemmas.GluingStage

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ}

/-- What is left of the component of hole `i` without the holes. -/
def piece (c : BoundaryCoordinates X n) (i : Fin n) : Set X :=
  connectedComponent (c.point i) ∩ c.surface

/-- Hole `i` bounds a disc: its component has genus zero and no other hole. -/
def BoundsDisc (c : BoundaryCoordinates X n) (i : Fin n) : Prop :=
  Surface.HasGenus (connectedComponent (c.point i)) 0 ∧
    ∀ j, c.point j ∈ connectedComponent (c.point i) → j = i

/-- A homeomorphism of the circle that keeps the orientation lifts to an increasing map of the
angles. -/
def IsIncreasing (ψ : Circle ≃ₜ Circle) : Prop :=
  ∃ f : ℝ → ℝ, StrictMono f ∧ Continuous f ∧ ∀ t, ψ (Circle.exp t) = Circle.exp (f t)

/-- The closed disc of hole `i`. -/
def disc (c : BoundaryCoordinates X n) (i : Fin n) : Set X :=
  (c.coord i).symm '' Metric.closedBall 0 1

variable (c : BoundaryCoordinates X n) (i j : Fin n)

theorem isPreconnected_disc : IsPreconnected (disc c i) :=
  (convex_closedBall _ _).isPreconnected.image _
    ((c.coord i).continuousOn_symm.mono (c.closedBall_subset i))

theorem isCompact_disc : IsCompact (disc c i) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    ((c.coord i).continuousOn_symm.mono (c.closedBall_subset i))

theorem point_mem_disc : c.point i ∈ disc c i :=
  ⟨0, Metric.mem_closedBall_self zero_le_one, by
    rw [← c.coord_point i, (c.coord i).left_inv (c.point_mem i)]⟩

theorem disc_subset_connectedComponent : disc c i ⊆ connectedComponent (c.point i) :=
  (isPreconnected_disc c i).subset_connectedComponent (point_mem_disc c i)

theorem inv_mem_closedBall (ζ : Circle) : (ζ : ℂ)⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_inv, Circle.norm_coe, inv_one]

theorem boundaryParam_mem_disc (ζ : Circle) : c.boundaryParam i ζ ∈ disc c i :=
  ⟨(ζ : ℂ)⁻¹, inv_mem_closedBall ζ, rfl⟩

/-- The boundary circles belong to the surface. -/
theorem boundaryParam_mem_surface (ζ : Circle) : c.boundaryParam i ζ ∈ c.surface := by
  rintro j ⟨w, hw, h⟩
  by_cases hij : j = i
  · subst hij
    have h1 := (c.coord j).symm.injOn (c.closedBall_subset j (Metric.ball_subset_closedBall hw))
      (c.closedBall_subset j (inv_mem_closedBall ζ)) h
    rw [h1, mem_ball_zero_iff, norm_inv, Circle.norm_coe, inv_one] at hw
    exact lt_irrefl _ hw
  · exact disjoint_left.1 (c.pairwise_disjoint hij) ⟨w, Metric.ball_subset_closedBall hw, h⟩
      (boundaryParam_mem_disc c i ζ)

/-- The points of the surface on the closed disc of a hole are on its boundary circle. -/
theorem exists_boundaryParam_eq {x : X} (hx : x ∈ disc c i) (hs : x ∈ c.surface) :
    ∃ ζ, c.boundaryParam i ζ = x := by
  obtain ⟨w, hw, rfl⟩ := hx
  have h1 : ‖w‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hw)
    (not_lt.1 fun h => hs i ⟨w, mem_ball_zero_iff.2 h, rfl⟩)
  obtain ⟨ζ, rfl⟩ : ∃ ζ : Circle, (ζ : ℂ) = w := ⟨⟨w, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩
  refine ⟨ζ⁻¹, ?_⟩
  change (c.coord i).symm ((ζ⁻¹ : Circle) : ℂ)⁻¹ = _
  rw [Circle.coe_inv, inv_inv]

theorem continuous_boundaryParam : Continuous (c.boundaryParam i) := by
  exact (c.coord i).continuousOn_symm.comp_continuous
    (continuous_subtype_val.inv₀ Circle.coe_ne_zero) fun ζ =>
      c.closedBall_subset i (inv_mem_closedBall ζ)

theorem isClosed_surface : IsClosed c.surface := by
  have h : c.surfaceᶜ = ⋃ i, (c.coord i).symm '' Metric.ball 0 1 := by
    ext x
    simp only [BoundaryCoordinates.surface, mem_compl_iff, mem_ofPred_eq, not_forall, not_not,
      mem_iUnion]
  rw [← isOpen_compl_iff, h]
  exact isOpen_iUnion fun i => (c.coord i).symm.isOpen_image_of_subset_source Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans (c.closedBall_subset i))

/-- **The pieces are connected**: the holes do not separate the components. -/
theorem isPreconnected_inter_surface [T2Space X] (x : X) :
    IsPreconnected (connectedComponent x ∩ c.surface) := by
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hcov ⟨y, hy, hyt⟩ ⟨y', hy', hyt'⟩
  by_contra hemp
  have hdisj : ∀ z ∈ connectedComponent x ∩ c.surface, z ∈ t → z ∉ t' := fun z hz h h' =>
    hemp ⟨z, hz, h, h'⟩
  -- every boundary circle lies on one side
  have hside : ∀ i, disc c i ⊆ connectedComponent x →
      (∀ ζ, c.boundaryParam i ζ ∈ t) ∨ ∀ ζ, c.boundaryParam i ζ ∈ t' := by
    intro i hi
    have hmem : ∀ ζ, c.boundaryParam i ζ ∈ connectedComponent x ∩ c.surface := fun ζ =>
      ⟨hi (boundaryParam_mem_disc c i ζ), boundaryParam_mem_surface c i ζ⟩
    have hconn : IsPreconnected (range fun t : ℝ => c.boundaryParam i (Circle.exp t)) :=
      isPreconnected_range ((continuous_boundaryParam c i).comp Circle.exp.continuous)
    by_contra! h
    obtain ⟨⟨ζ, hζ⟩, ζ', hζ'⟩ := h
    have hr : ∀ ζ, c.boundaryParam i ζ ∈ range fun t : ℝ => c.boundaryParam i (Circle.exp t) :=
      fun ζ => ⟨Complex.arg ζ, by beta_reduce; rw [Circle.exp_arg]⟩
    obtain ⟨-, ⟨u, rfl⟩, h1, h2⟩ := isPreconnected_closed_iff.1 hconn t t' ht ht'
      (range_subset_iff.2 fun u => hcov (hmem _)) ⟨_, hr ζ', (hcov (hmem ζ')).resolve_right hζ'⟩
      ⟨_, hr ζ, (hcov (hmem ζ)).resolve_left hζ⟩
    exact hdisj _ (hmem _) h1 h2
  -- the holes go to the side of their circles
  let J (t : Set X) : Set (Fin n) :=
    {i | disc c i ⊆ connectedComponent x ∧ ∀ ζ, c.boundaryParam i ζ ∈ t}
  let A (t : Set X) : Set X := (connectedComponent x ∩ c.surface ∩ t) ∪ ⋃ i ∈ J t, disc c i
  have hA : ∀ t, IsClosed t → IsClosed (A t) := fun t ht =>
    ((isClosed_connectedComponent.inter (isClosed_surface c)).inter ht).union
      ((toFinite (J t)).isClosed_biUnion fun i _ => (isCompact_disc c i).isClosed)
  have hcov' : connectedComponent x ⊆ A t ∪ A t' := by
    intro z hz
    by_cases hs : z ∈ c.surface
    · exact (hcov ⟨hz, hs⟩).imp (fun h => .inl ⟨⟨hz, hs⟩, h⟩) fun h => .inl ⟨⟨hz, hs⟩, h⟩
    · obtain ⟨i, hi⟩ := not_forall_not.1 hs
      have hzi : z ∈ disc c i := image_mono Metric.ball_subset_closedBall hi
      have hi' : disc c i ⊆ connectedComponent x := connectedComponent_eq hz ▸
        (isPreconnected_disc c i).subset_connectedComponent hzi
      exact (hside i hi').imp (fun h => .inr (mem_biUnion (x := i) ⟨hi', h⟩ hzi))
        fun h => .inr (mem_biUnion (x := i) ⟨hi', h⟩ hzi)
  obtain ⟨z, hz, h1, h2⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponent
    (A t) (A t') (hA t ht) (hA t' ht') hcov' ⟨y, hy.1, .inl ⟨hy, hyt⟩⟩ ⟨y', hy'.1, .inl ⟨hy', hyt'⟩⟩
  have hmem : ∀ {t i}, i ∈ J t → ∀ ζ, c.boundaryParam i ζ ∈ connectedComponent x ∩ c.surface :=
    fun hi ζ => ⟨hi.1 (boundaryParam_mem_disc c _ ζ), boundaryParam_mem_surface c _ ζ⟩
  rcases h1 with ⟨h1, h1'⟩ | h1 <;> rcases h2 with ⟨h2, h2'⟩ | h2
  · exact hdisj z h1 h1' h2'
  · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 h2
    obtain ⟨ζ, rfl⟩ := exists_boundaryParam_eq c i hzi h1.2
    exact hdisj _ h1 h1' (hi.2 ζ)
  · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 h1
    obtain ⟨ζ, rfl⟩ := exists_boundaryParam_eq c i hzi h2.2
    exact hdisj _ h2 (hi.2 ζ) h2'
  · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 h1
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 h2
    by_cases hij : i = j
    · subst hij
      exact hdisj _ (hmem hi 1) (hi.2 1) (hj.2 1)
    · exact disjoint_left.1 (c.pairwise_disjoint hij) hzi hzj

end ComplementaryLemmas.GluingStage
