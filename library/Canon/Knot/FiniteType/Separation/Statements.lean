/-
Vassiliev's conjectures on the separation of knots by finite type invariants: statements.
-/
import Canon.Knot.FiniteType
import Canon.Knot.Sphere
import Canon.Knot.Standard

/-!
# Do Vassiliev invariants distinguish knots?

Two open conjectures on knots in the 3-sphere, the unit sphere of `ℝ⁴`: a knot on which every
Vassiliev invariant takes the same value as on the unknot is trivial, and two knots on which every
Vassiliev invariant takes the same value are isotopic.  The invariants take values in arbitrary
abelian groups and have arbitrary finite order.
-/

open scoped Manifold
open Metric

namespace Knot

/-- **Vassiliev's conjecture for the unknot** (open).  Let `K` be a knot in the 3-sphere.  If every
Vassiliev invariant `v`, of any order and with values in any abelian group, takes the same value
on `K` as on the unknot, then `K` is isotopic to the unknot.

Catalogue: qt-thm-vassiliev-invariants-detect-the-unknot-conjecture
First proved or stated (we believe): Vassiliev (1990), Cohomology of knot spaces. -/
theorem isotopic_unknot_of_forall_isVassilievOfOrderLE
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : ∀ (A : Type) [AddCommGroup A] (d : ℕ)
      (v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → A),
      Link.IsVassilievOfOrderLE d v → v K = v unknot.toSphere) :
    K.IsotopicB unknot.toSphere := sorry

/-- **Vassiliev invariants distinguish oriented knots** (open conjecture).  Let `K₁` and `K₂` be
oriented knots in the 3-sphere.  If every Vassiliev invariant `v` of oriented knots, of any order
and with values in any abelian group, takes the same value on `K₁` and on `K₂`, then `K₁` and `K₂`
are isotopic as oriented knots.  In other words, all Vassiliev invariants taken together are
injective on the set of isotopy classes of oriented knots.

Catalogue: qt-thm-vassiliev-invariants-distinguish-knots
Convention: knots lie in the 3-sphere, the unit sphere of `ℝ⁴`: the source's singular knots are immersions of the circle into `S³`. An oriented knot is a parametrised knot, and isotopy of oriented knots is smooth isotopy of parametrised knots.
First proved or stated (we believe): Vassiliev (1990), Cohomology of knot spaces. -/
theorem isotopic_of_forall_isVassilievOfOrderLE
    (K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : ∀ (A : Type) [AddCommGroup A] (d : ℕ)
      (v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → A),
      Link.IsVassilievOfOrderLE d v → v K₁ = v K₂) :
    K₁.IsotopicB K₂ := sorry

end Knot
