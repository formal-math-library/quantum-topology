/-
Closed oriented manifolds as bordisms between empty manifolds.
-/
import Canon.Bordism.Empty
import Canon.Bordism.Reverse
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Closed manifolds as bordisms between empty manifolds

A compact oriented manifold without boundary of dimension `m + 1` is a bordism between any two
empty manifolds of dimension `m`: there are no collars to give.  These bordisms are the
endomorphisms of the unit object of the bordism category.

## Main definitions

* `BordismB.ofClosed X o`: the closed manifold `X`, charted over the half-space of dimension
  `m + 1`, with the orientation `o`, as a bordism between two empty manifolds.
* `BordismB.emptyBordism M N`: the bordism with no points between two empty manifolds.
* `BordismB.sphere m`: the unit sphere of `ℝ^(m + 2)` with its standard orientation, as a bordism
  from the empty manifold to itself.  For `m = 0` it is the circle.

## Main results

* `BordismB.not_equiv_of_isEmpty_of_nonempty`: a bordism with no points is not equivalent to one
  with a point; so `BordismB.emptyBordism` and `BordismB.sphere m` are different morphisms.
* `BordismB.not_preservesAt_id_reverse`: the identity map from a bordism to the same bordism with
  the opposite orientation preserves orientation at no point.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- A compact Hausdorff oriented manifold `X` without boundary, charted over the half-space of
dimension `m + 1`, as a bordism between two empty manifolds `M` and `N`.  Both collars are the
empty map. -/
def ofClosed [IsEmpty M.carrier] [IsEmpty N.carrier] (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
    [IsManifold (𝓡∂ (m + 1)) ∞ X] [BoundarylessManifold (𝓡∂ (m + 1)) X]
    (o : Manifold.Orientation (𝓡∂ (m + 1)) X) : BordismB M N where
  carrier := X
  orientation := o
  inCollar p := isEmptyElim p.2
  outCollar p := isEmptyElim p.2
  isLocalDiffeomorph_inCollar p := isEmptyElim p.2
  injective_inCollar p := isEmptyElim p.2
  preserves_inCollar p := isEmptyElim p.2
  isLocalDiffeomorph_outCollar p := isEmptyElim p.2
  injective_outCollar p := isEmptyElim p.2
  reverses_outCollar p := isEmptyElim p.2
  disjoint_range := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, -⟩
    exact isEmptyElim p.2
  boundary_eq := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    refine (Set.eq_empty_of_forall_notMem ?_).symm
    rintro _ (⟨p, -⟩ | ⟨p, -⟩) <;> exact isEmptyElim p.2

/-- The bordism with no points between two empty manifolds `M` and `N`. -/
def emptyBordism (M N : ClosedOrientedManifold m) [IsEmpty M.carrier] [IsEmpty N.carrier] :
    BordismB M N :=
  letI : ChartedSpace (EuclideanHalfSpace (m + 1)) Empty := ChartedSpace.empty _ _
  ofClosed Empty Manifold.Orientation.ofIsEmpty

/-- The empty bordism has no points. -/
instance isEmpty_emptyBordism_carrier [IsEmpty M.carrier] [IsEmpty N.carrier] :
    IsEmpty (emptyBordism M N).carrier :=
  inferInstanceAs (IsEmpty Empty)

/-- The unit sphere of `ℝ^(m + 2)` with its standard orientation, a closed manifold of dimension
`m + 1`, as a bordism from the empty manifold to itself.  For `m = 0` this is the circle.  The
sphere is charted over the half-space through `Manifold.OverHalfSpace`. -/
def sphere (m : ℕ) : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m) :=
  ofClosed
    (Manifold.OverHalfSpace (m + 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1))
    (Manifold.OverHalfSpace.orientation (m + 1) (Manifold.sphereOrientation (m + 1)))

/-- The sphere has a point. -/
instance nonempty_sphere_carrier (m : ℕ) : Nonempty (sphere m).carrier :=
  ⟨(⟨EuclideanSpace.single 0 1, by simp⟩ :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1)⟩

/-- A bordism with no points is not equivalent to a bordism with a point. -/
theorem not_equiv_of_isEmpty_of_nonempty (W W' : BordismB M N) [IsEmpty W.carrier]
    [Nonempty W'.carrier] : ¬ W.Equiv W' := by
  rintro ⟨ψ, -⟩
  obtain ⟨x⟩ := ‹Nonempty W'.carrier›
  exact isEmptyElim (ψ.symm x)

/-- The empty bordism and the sphere are not equivalent: they are different endomorphisms of the
empty manifold. -/
theorem not_emptyBordism_equiv_sphere (m : ℕ) :
    ¬ (emptyBordism (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m)).Equiv
      (sphere m) :=
  not_equiv_of_isEmpty_of_nonempty _ _

/-- The identity map from a bordism to the same bordism with the opposite orientation preserves
orientation at no point. -/
theorem not_preservesAt_id_reverse (W : BordismB M N) (x : W.carrier) :
    ¬ W.orientation.PreservesAt W.reverse.orientation id x :=
  (W.orientation.preservesAt_id x).not_neg

end BordismB
