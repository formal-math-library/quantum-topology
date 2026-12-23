/-
Unitary field theories with values in Hilbert spaces and linear maps.
-/
import Canon.Bordism.Dual
import Canon.Bordism.TQFT
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Analysis.Complex.Basic

/-!
# Unitary theories with positive definite forms

A unitary field theory, in the sense of Reutter, is a symmetric monoidal functor from bordisms to
Hilbert spaces and linear maps which sends the bordism with the opposite orientation to the adjoint
map.

## Main definition

* `BordismB.TQFT.IsPositiveUnitary Z h`: the inner products `h` make the theory `Z` unitary.
-/

open CategoryTheory

noncomputable section

namespace BordismB

namespace TQFT

/-- A **unitary field theory**: the theory `Z` has values in Hilbert spaces, `h S` being the inner
product of `Z(S)`, and the bordism with the opposite orientation goes to the adjoint map.  These are
exactly the symmetric monoidal functors to the category of Hilbert spaces and linear maps that send
the bordism with the opposite orientation to the adjoint map
(`BordismB.TQFT.isPositiveUnitary_iff_exists_hilb`).

The comparison maps `Z(S) ⊗ Z(T) → Z(S ⊔ T)` are linear isomorphisms, as in the category of Hilbert
spaces and linear maps.  In `BordismB.TQFT.IsHilbertUnitary` they are isometries, and in
`BordismB.TQFT.IsUnitary` the forms may be indefinite.

See more: reutter-semisimple-4-dimensional p.10
Convention: the functor to Hilbert spaces is given as a theory with values in complex vector spaces, which are then finite-dimensional, together with its inner products, conjugate-linear in the first argument. -/
structure IsPositiveUnitary {m : ℕ} (Z : TQFT m (ModuleCat.{0} ℂ))
    (h : ∀ S : ClosedOrientedManifold m, Z.obj S →ₗ⋆[ℂ] Z.obj S →ₗ[ℂ] ℂ) : Prop where
  /-- The forms are hermitian. -/
  symm : ∀ (S : ClosedOrientedManifold m) (x y : Z.obj S), h S y x = star (h S x y)
  /-- The forms are positive definite. -/
  re_pos : ∀ (S : ClosedOrientedManifold m) (x : Z.obj S), x ≠ 0 → 0 < (h S x x).re
  /-- The map of a bordism with the opposite orientation is the adjoint. -/
  map_reverse : ∀ {S T : ClosedOrientedManifold m} (W : S ⟶ T) (x : Z.obj S) (y : Z.obj T),
    h T ((Z.map W).hom x) y = h S x ((Z.map (Hom.reverse W : T ⟶ S)).hom y)

end TQFT

end BordismB
