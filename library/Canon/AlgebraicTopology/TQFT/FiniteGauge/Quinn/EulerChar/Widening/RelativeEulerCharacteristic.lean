import Canon.AlgebraicTopology.TQFT.FiniteGauge.Quinn.EulerChar
import Canon.Lemmas.AlgebraicTopology.RationalEulerFinite
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The relative Euler characteristic outside surfaces

The relative Euler characteristic is defined for every space and every subset of it, not only
for a surface with boundary and its source: the space of two points is not a surface with
boundary, and relative to one of its points its relative Euler characteristic is `1`.
-/

namespace AlgebraicTopology.EulerCharWidening

/-- The space of two points has no atlas modelled on the closed half-plane: a chart at a point
would send this point, which is open, to an open point of the half-plane, and the half-plane,
being connected with more than one point, has no open point. -/
theorem isEmpty_chartedSpace_halfPlane_bool :
    IsEmpty (ChartedSpace (EuclideanHalfSpace 2) Bool) := by
  refine ⟨fun c => ?_⟩
  let e := c.chartAt true
  have hopen : IsOpen (e '' {true}) :=
    e.isOpen_image_of_subset_source (isOpen_discrete _)
      (Set.singleton_subset_iff.2 (c.mem_chart_source true))
  rw [Set.image_singleton] at hopen
  have : T1Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T1Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have hclosed : IsClosed ({e true} : Set (EuclideanHalfSpace 2)) := isClosed_singleton
  have huniv : ({e true} : Set (EuclideanHalfSpace 2)) = Set.univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ (Set.singleton_nonempty _)
  have h0 : (⟨0, le_refl _⟩ : EuclideanHalfSpace 2) ∈ ({e true} : Set (EuclideanHalfSpace 2)) :=
    huniv ▸ Set.mem_univ _
  have h1 : (⟨EuclideanSpace.single 0 1, by simp⟩ : EuclideanHalfSpace 2) ∈
      ({e true} : Set (EuclideanHalfSpace 2)) := huniv ▸ Set.mem_univ _
  have h01 := (Set.mem_singleton_iff.1 h0).trans (Set.mem_singleton_iff.1 h1).symm
  have h := congrArg (fun x : EuclideanHalfSpace 2 => x.1 0) h01
  simp at h

/-- The relative Euler characteristic of the space of two points relative to one of them is
`1`, and this space is not a surface with boundary. -/
theorem relativeEulerChar_bool_singleton_and_not_surface :
    relativeEulerChar ({true} : Set Bool) = 1 ∧
      IsEmpty (ChartedSpace (EuclideanHalfSpace 2) Bool) := by
  refine ⟨?_, isEmpty_chartedSpace_halfPlane_bool⟩
  have h2 : eulerChar Bool = 2 := (eulerChar_singularHomology_eq_card Bool).trans (by simp)
  have h1 : eulerChar ↥({true} : Set Bool) = 1 :=
    (eulerChar_singularHomology_eq_card ↥({true} : Set Bool)).trans (by simp)
  rw [relativeEulerChar, h2, h1]
  norm_num

end AlgebraicTopology.EulerCharWidening
