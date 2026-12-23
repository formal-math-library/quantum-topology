/-
Unitary field theories with values in Hilbert spaces.
-/
import Canon.Bordism.UnitaryTQFT
import Mathlib.Analysis.Complex.Basic

/-!
# Unitary theories with values in Hilbert spaces

A theory over the complex numbers has values in Hilbert spaces when its modules carry inner
products for which the comparison maps of the monoidal structure are isometries.  It is then
unitary when the opposite orientation of a bordism gives the adjoint map.  The forms of a merely
unitary theory (`BordismB.TQFT.IsUnitary`) may be indefinite and need not be multiplicative.

## Main definition

* `BordismB.TQFT.IsHilbertUnitary Z h`: the inner products `h` make `Z` a unitary theory with
  values in Hilbert spaces.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct

noncomputable section

namespace BordismB

namespace TQFT

/-- A **unitary field theory with values in Hilbert spaces**: the theory `Z` over the complex
numbers with forms `h` on its spaces which make it unitary (`BordismB.TQFT.IsUnitary`: hermitian,
non-degenerate, with the bordism of opposite orientation going to the adjoint), are positive
definite, and are those of a monoidal functor to Hilbert spaces: the comparison map
`Z(S) ⊗ Z(T) → Z(S ⊔ T)` and the unit `ℂ → Z(∅)` are isometries.

See more: reutter-semisimple-4-dimensional p.10
Convention: the functor to Hilbert spaces is given as a theory with values in complex vector spaces, which are then finite-dimensional, together with its inner products, conjugate-linear in the first argument. -/
structure IsHilbertUnitary {m : ℕ} (Z : TQFT m (ModuleCat.{0} ℂ))
    (h : ∀ S : ClosedOrientedManifold m, Z.obj S →ₗ⋆[ℂ] Z.obj S →ₗ[ℂ] ℂ) : Prop
    extends Z.IsUnitary h where
  /-- The forms are positive definite. -/
  re_pos : ∀ (S : ClosedOrientedManifold m) (x : Z.obj S), x ≠ 0 → 0 < (h S x x).re
  /-- The comparison map of a disjoint union is an isometry. -/
  map_μ : ∀ (S T : ClosedOrientedManifold m) (x x' : Z.obj S) (y y' : Z.obj T),
    h (S ⊗ T) ((μ Z.toFunctor S T).hom (x ⊗ₜ[ℂ] y)) ((μ Z.toFunctor S T).hom (x' ⊗ₜ[ℂ] y')) =
      h S x x' * h T y y'
  /-- The unit is an isometry. -/
  map_ε : h (𝟙_ (ClosedOrientedManifold m)) ((ε Z.toFunctor).hom (1 : ℂ))
    ((ε Z.toFunctor).hom (1 : ℂ)) = 1

end TQFT

end BordismB
