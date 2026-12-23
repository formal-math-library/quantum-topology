/-
The category of pre-metric groups.
-/
import Canon.Algebra.QuadraticForm.MetricGroup
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Isometry

/-!
# The category of pre-metric groups

A pre-metric group is a finite abelian group with a quadratic form (`PreMetricGroup`).  An
orthogonal homomorphism of pre-metric groups is a homomorphism of groups that carries one form
to the other; pre-metric groups and orthogonal homomorphisms form a category.

* `FurtherTheorems.PointedBraided.preMetricGroupCategory`: this category.
-/

universe v u

namespace FurtherTheorems.PointedBraided

open CategoryTheory

/-- The **category of pre-metric groups** with values in a commutative group `M`.  A morphism from
`(A, q)` to `(B, r)` is an orthogonal homomorphism: a homomorphism `f : A → B` of groups with
`r (f a) = q a` for every `a`.

See more: egno-tensor-categories p.220 -/
instance preMetricGroupCategory {M : Type v} [CommGroup M] : Category (PreMetricGroup.{u} M) where
  Hom P Q := P.form.Isometry Q.form
  id P := .id P.form
  comp f g := g.comp f

end FurtherTheorems.PointedBraided
