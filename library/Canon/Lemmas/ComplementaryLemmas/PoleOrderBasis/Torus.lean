/-
The orders of the poles of functions with one pole on the square torus.
-/
import Canon.Lemmas.ComplementaryLemmas.PoleOrderBasis.Gaps
import Canon.Lemmas.StatementNotions.EynardOrantin.Torus
import Canon.Lemmas.Surface.TorusType

/-!
# Functions with one pole on the square torus

On `ℂ / (ℤ + iℤ)` there are functions with a single pole of every order but `1`.

## Main results

* `ComplementaryLemmas.PoleOrderBasis.poleOrders_squareTorus`: the orders.
-/

open Manifold RiemannSurface StableMappingClass.Moduli

noncomputable section

namespace ComplementaryLemmas.PoleOrderBasis

attribute [local instance] EynardOrantin.Torus.riemannSurface

/-- The square torus has genus one. -/
theorem genus_squareTorus : Surface.genus SquareTorus = 1 := by
  have e : SquareTorus ≃ₜ Circle × Circle :=
    (AddCircle.homeomorphCircle one_ne_zero).prodCongr (AddCircle.homeomorphCircle one_ne_zero)
  exact PolygonModel.genus_eq_of_isOfType (Surface.isOfType_torus.of_homeomorph e.symm)

/-- **The orders on the square torus** are all numbers but `1`. -/
theorem poleOrders_squareTorus (c : BoundaryCoordinates SquareTorus 1) :
    poleOrders (laurentSubspace c) = {1}ᶜ :=
  poleOrders_eq_of_genus_eq_one genus_squareTorus

end ComplementaryLemmas.PoleOrderBasis
