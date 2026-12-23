import Canon.Lemmas.DefectTQFT.Orbifold.LowerSphereModels
import Canon.Lemmas.DefectTQFT.TrivialRT.DA.LowerSphere

/-!
# The spheres transverse to the strata of three-dimensional duals

In the dual of a three-dimensional complex the sphere transverse to an edge is a pair of points,
that transverse to a triangle is a circle with one positive and two negative sheets, and that
transverse to a tetrahedron is the dual of its boundary. Data that put these spheres around the
labels of a tuple put the transverse spheres of duals around them.

## Main results

* `DefectTQFT.OrbifoldLabels.hasLowerSpheres_of_spheres`: the data put the transverse spheres.
-/

noncomputable section

open Finset Pachner

namespace DefectTQFT

universe u

open StratifiedComplex

local instance decEqBulkLabelsDual (i : Fin 4) : DecidableEq (bulkLabels.{u + 1} 3 i) :=
  fun _ _ => isTrue (Subtype.ext (Subsingleton.elim _ _))

namespace TetrahedronModel

/-- The two points on the vertices of the sphere transverse to an edge. -/
def sideShift (v : ℕ) : ℕ :=
  v - 1

/-- The sphere transverse to an edge is two points. -/
theorem equivalent_lowerModel_sides :
    Equivalent (lowerModel.{u} 2) sides.{u} := by
  refine (isTabulated_lowerModel.{u} (i := 2)).equivalent isTabulated_sides.{u} sideShift
    ?_ ?_ ?_ ?_
  all_goals decide +kernel

/-- The edges of the hexagon to star. -/
def hexagonStars : List (ℕ × ℕ × ℕ) :=
  [(5, 4, 16), (6, 2, 17), (3, 1, 18)]

/-- The vertices of the circle, on those of the starred hexagon. -/
def hexagonRenaming (v : ℕ) : ℕ :=
  [5, 16, 4, 6, 17, 2, 3, 18, 1].getD v 0

/-- The sphere transverse to a triangle is the circle of the sheets. -/
theorem equivalent_lowerModel_circle :
    Equivalent (lowerModel.{u} 1) circle.{u} := by
  have hT := isTabulated_lowerModel.{u} (i := 1)
  obtain ⟨Q, hQ, hlabQ, htabQ⟩ := exists_equivalent_starList hT hexagonStars (by decide +kernel)
  refine equivalence_equivalent.trans hQ (equivalence_equivalent.symm
    (isTabulated_circle.{u}.equivalent htabQ hexagonRenaming ?_ ?_ ?_ ?_))
  all_goals rw [hlabQ] at *
  all_goals decide +kernel

end TetrahedronModel

namespace OrbifoldLabels

open TetrahedronModel

variable {D : DefectData.{u + 1} 3} (A : OrbifoldLabels D)

/-- Data that put two points around the surface label, the circle of the sheets around the line
label and the sphere of the tetrahedron around the point labels put the spheres transverse to the
strata of duals around them. -/
theorem hasLowerSpheres_of_spheres
    (hσ : D.adjacency 2 (A.label 1) 1 = .mk (twoPointSphere (A.label 2) (A.label 2)))
    (hl : D.adjacency 1 (A.label 0) 1 = .mk (circleSphere (L := D.Label)
      (fun i : Fin 3 => (A.label 1, if i = 0 then 1 else -1)) fun _ => A.label 2))
    (hpos : D.adjacency 0 A.pos 1 =
      .mk (tetrahedronSphere (L := D.Label) (A.label 2) (A.label 1) (A.label 0)))
    (hneg : D.adjacency 0 A.neg (-1) =
      .mk (tetrahedronSphere (L := D.Label) (A.label 2) (A.label 1) (A.label 0)).reverse) :
    A.HasLowerSpheres := by
  set g := realise (A.label 2) (A.label 1) (A.label 0)
  have e0 : tetrahedronSphere (L := D.Label) (A.label 2) (A.label 1) (A.label 0) =
      A.lowerSphere 4 0 := by
    rw [← mapLabel_sphere, ← lowerModel_zero]
    exact mapLabel_lowerModel A (i := 0) (Nat.zero_le _)
  refine ⟨fun j h => ?_, fun _ => hpos.trans (by rw [e0]), fun _ => hneg.trans (by rw [e0])⟩
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · refine hl.trans (class_mk_eq_mk_iff.2 ?_)
    have e := equivalent_lowerModel_circle.{u}.mapLabel g
    rw [mapLabel_lowerModel A (by omega), mapLabel_circle] at e
    exact equivalence_equivalent.symm e
  · refine hσ.trans (class_mk_eq_mk_iff.2 ?_)
    have e := equivalent_lowerModel_sides.{u}.mapLabel g
    rw [mapLabel_lowerModel A (by omega), mapLabel_sides] at e
    exact equivalence_equivalent.symm e

end OrbifoldLabels

end DefectTQFT

end
