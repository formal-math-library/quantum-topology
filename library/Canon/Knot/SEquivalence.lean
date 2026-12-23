/-
S-equivalence of knots of the 3-sphere, after Chmutov, Duzhin and Mostovoy, Introduction to
Vassiliev knot invariants, §14.2.
-/
import Canon.Knot.SphereSeifertMatrix

/-!
# S-equivalence of knots

A Seifert surface of a knot and a basis of its first homology give a Seifert matrix of the knot,
and a knot has many Seifert matrices.  Two knots are S-equivalent when they have a Seifert matrix
in common.

## Main definition

* `Knot.IsSEquivalent K₁ K₂`: the knots `K₁` and `K₂` of the 3-sphere are S-equivalent.
-/

open scoped Manifold

open Metric

namespace Knot

/-- The oriented knots `K₁` and `K₂` of the 3-sphere are S-equivalent: they share a Seifert
matrix, that is, some square matrix `S` with integer entries, of some size `r`, is a Seifert
matrix of `K₁` and is also a Seifert matrix of `K₂`.  A Seifert matrix of a knot is the matrix of
the Seifert form of one of its Seifert surfaces in a basis of the first homology of the surface
(`Knot.IsSphereSeifertMatrix`).

See more: cdm-vassiliev-book p.423
See more: ohtsuki-problems-invariants p.44
See more: cdm-vassiliev-book p.423
Convention: a knot is a parametrized knot of the unit sphere of `ℝ⁴`, oriented by its parametrization; the two knots must have one and the same matrix among their Seifert matrices, of any size, the empty matrix included. -/
def IsSEquivalent (K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ (r : ℕ) (S : Matrix (Fin r) (Fin r) ℤ),
    IsSphereSeifertMatrix K₁ S ∧ IsSphereSeifertMatrix K₂ S

end Knot
