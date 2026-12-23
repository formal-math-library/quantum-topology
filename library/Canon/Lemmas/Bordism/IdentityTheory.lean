/-
The identity theory of the bordism category.
-/
import Canon.Bordism.TQFT

/-!
# The identity theory of the bordism category

The identity functor of the category of closed oriented `m`-manifolds and classes of oriented
bordisms is a topological quantum field theory with values in that category.  Its values on
the morphisms of the bordism category are these morphisms, so it reads a construction on
theories back in the bordism category.
-/

open CategoryTheory

noncomputable section

namespace BordismB.TQFT

/-- The identity theory of the bordism category of closed oriented `m`-manifolds, with values in
the bordism category itself: the identity functor, with identities as its tensor and unit
comparisons. -/
def identity (m : ℕ) : TQFT m (ClosedOrientedManifold m) :=
  .ofBraided (𝟭 (ClosedOrientedManifold m)) inferInstance

end BordismB.TQFT
