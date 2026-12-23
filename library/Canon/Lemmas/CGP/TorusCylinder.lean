/-
Cylinders over the torus between Lagrangian lines, as decorated cobordisms.
-/
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.CGP.VoidGluing

/-!
# Cylinders over the torus between Lagrangian lines

Every line of the first real cohomology of the torus `ℝ² / ℤ²` is a Lagrangian subspace, so the
torus carries many decorated surfaces without marked points and with the zero class, one for
each line.  The cylinder over the torus, without graph and with the zero class, is a decorated
cobordism between any two of them, with any weight.  When two of these cylinders are glued, the
three lines need not be equal and the weights are corrected by a Maslov index which is not
zero.

## Main definitions

* `CGP.lineTorus r u hu`: the decorated torus with the Lagrangian line of the class `u`.
* `CGP.lineCylinder r hu hv n`: the cylinder over the torus from the line of `u` to the line of
  `v`, with the weight `n`.
* `CGP.lineCylinderSum r hu hv hu' hv' n`: the disjoint union of two cylinders over the torus,
  with the weight `n`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Manifold Set

noncomputable section

namespace CGP

variable (r : ℕ)

/-- The **decorated torus with the Lagrangian line of `u`**: the torus `ℝ² / ℤ²` with the line
spanned by the non-zero class `u` of its first real cohomology, the neutral element as its base
point, no marked point and the zero class. -/
def lineTorus (u : singularCohomologyB ℝ (FlatTorus 2) ℝ 1) (hu : u ≠ 0) : DecoratedSurface r where
  toExtendedSurface := ⟨flatTorus, Submodule.span ℝ {u},
    ⟨_, isIntersectionForm_flatTorus_periodForm ℝ,
      FlatTorus.isLagrangian_periodForm_span_singleton hu⟩⟩
  numComponentsB := 1
  base := fun _ => (0 : FlatTorus 2)
  existsUnique_base x := by
    have : ConnectedSpace flatTorus.carrier :=
      (inferInstance : ConnectedSpace (UnitAddTorus (Fin 2)))
    exact ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,
      fun j _ => Subsingleton.elim j 0⟩
  marks := ∅
  finite_marks := Set.finite_empty
  injOn_pt := Set.injOn_empty _
  base_notMem i := by
    rintro ⟨p, hp, -⟩
    exact hp
  cohomologyClass := 0
  exists_loop p hp := (Set.notMem_empty p hp).elim

/-- Every connected component of the cylinder over the torus meets the incoming end. -/
theorem not_disjoint_connectedComponent_cylinder_flatTorus
    (x : (BordismB.cylinder flatTorus).carrier) :
    ¬ Disjoint (connectedComponent x) (range (BordismB.cylinder flatTorus).inEnd) := by
  have : ConnectedSpace flatTorus.carrier :=
    (inferInstance : ConnectedSpace (UnitAddTorus (Fin 2)))
  have : ConnectedSpace (BordismB.cylinder flatTorus).carrier :=
    (BordismB.cylinderDiffeomorph flatTorus).symm.surjective.connectedSpace
      (BordismB.cylinderDiffeomorph flatTorus).symm.continuous
  rw [PreconnectedSpace.connectedComponent_eq_univ x, Set.univ_disjoint]
  exact (Set.range_nonempty (ι := flatTorus.carrier) _).ne_empty

variable [NeZero r] {u v u' v' : singularCohomologyB ℝ (FlatTorus 2) ℝ 1}

/-- The **cylinder over the torus between two Lagrangian lines**: the cylinder over the torus,
with the graph without ribbons, the zero class and the weight `n`, as a decorated cobordism from
the torus with the line of `u` to the torus with the line of `v`. -/
def lineCylinder (hu : u ≠ 0) (hv : v ≠ 0) (n : ℤ) :
    DecoratedCobordism (lineTorus r u hu) (lineTorus r v hv) :=
  DecoratedCobordism.ofVoid rfl rfl rfl rfl (BordismB.cylinder flatTorus)
    not_disjoint_connectedComponent_cylinder_flatTorus n

/-- The **disjoint union of two cylinders over the torus**: the disjoint union of two copies of
the cylinder over the torus, with the graph without ribbons, the zero class and the weight `n`,
as a decorated cobordism from the disjoint union of the tori with the lines of `u` and `u'` to
the disjoint union of the tori with the lines of `v` and `v'`. -/
def lineCylinderSum (hu : u ≠ 0) (hv : v ≠ 0) (hu' : u' ≠ 0) (hv' : v' ≠ 0) (n : ℤ) :
    DecoratedCobordism ((lineTorus r u hu).sum (lineTorus r u' hu'))
      ((lineTorus r v hv).sum (lineTorus r v' hv')) :=
  DecoratedCobordism.ofVoid (DecoratedSurface.sum_marks_eq_empty rfl rfl)
    (DecoratedSurface.sum_marks_eq_empty rfl rfl)
    (DecoratedSurface.sum_cohomologyClass_eq_zero rfl rfl)
    (DecoratedSurface.sum_cohomologyClass_eq_zero rfl rfl)
    ((BordismB.cylinder flatTorus).sum (BordismB.cylinder flatTorus))
    (BordismB.not_disjoint_connectedComponent_sum
      not_disjoint_connectedComponent_cylinder_flatTorus
      not_disjoint_connectedComponent_cylinder_flatTorus) n

/-- The sum of the two winding classes of the torus is not zero. -/
theorem windingClassSum_ne_zero :
    FlatTorus.windingClassOne ℝ + FlatTorus.windingClassTwo ℝ ≠ 0 := fun h => by
  have h1 := congrArg (FlatTorus.periodOne ℝ) h
  rw [map_add, FlatTorus.periodOne_windingClassOne, FlatTorus.periodOne_windingClassTwo,
    map_zero, add_zero] at h1
  exact one_ne_zero h1

end CGP
