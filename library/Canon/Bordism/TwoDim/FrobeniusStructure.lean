import Canon.Bordism.TQFT
import Canon.Bordism.TwoDim
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The multiplication, unit and trace of a two-dimensional topological field theory

A two-dimensional oriented topological field theory `Z` with values in `k`-modules has a state
space `V = Z(S¹)` of the circle, and three elementary surfaces equip `V` with three linear maps:
the pair of pants gives a multiplication `m : V ⊗ V → V`, the disc whose boundary circle is
outgoing gives a unit `1 : k → V`, and the disc whose boundary circle is incoming gives a trace
`τ : V → k`. This file records the triple `(m, 1, τ)`.
-/

universe u

open scoped TensorProduct

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace BordismB

namespace TQFT

/-- The triple `(m, 1, τ)` of linear maps that a two-dimensional oriented topological field
theory `Z` with values in `k`-modules induces on the state space `V = Z(S¹)` of the circle:

* the multiplication `m : V ⊗ V → V` is the value of `Z` on the pair of pants, read as a
  bordism from two circles to one, preceded by the identification `μ` of `V ⊗ V` with
  `Z(S¹ ⊔ S¹)`;
* the unit `1 : k → V` is the value of `Z` on the disc, read as a bordism from the empty
  manifold to the circle, preceded by the identification `ε` of `k` with `Z(∅)`;
* the trace `τ : V → k` is the value of `Z` on the disc, read as a bordism from the circle to
  the empty manifold, followed by the identification `η` of `Z(∅)` with `k`.

The three identifications are those of the monoidal structure of `Z`.

See more: freed-cobordism-hypothesis p.15
See more: juhasz-tqft-via-surgery p.31
See more: freed-cobordism-hypothesis p.15
Convention: the ground ring `k` is any commutative ring, the source's case being a field; the state space is not required to be finite-dimensional. -/
def frobeniusStructure {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k)) :
    (Z.obj circle ⊗[k] Z.obj circle →ₗ[k] Z.obj circle) × (k →ₗ[k] Z.obj circle) ×
      (Z.obj circle →ₗ[k] k) :=
  ((μ Z.toFunctor circle circle ≫ Z.map (Hom.mk pants)).hom,
    (ε Z.toFunctor ≫ Z.map (Hom.mk disc)).hom,
    (Z.map (Hom.mk cap) ≫ η Z.toFunctor).hom)

end TQFT

end BordismB
