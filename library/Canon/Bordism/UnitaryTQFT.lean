/-
Unitary (hermitian) topological quantum field theories.
-/
import Canon.Bordism.Dual
import Canon.Bordism.OfDiffeo
import Canon.Bordism.TQFT
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Star.Basic

/-!
# Unitary topological quantum field theories

Let `A` be a commutative ring with a conjugation `a ↦ ā`, and let `Z` be a topological quantum
field theory with values in the modules over `A`.  A hermitian structure on `Z` gives every closed
oriented manifold `S` a non-degenerate hermitian form `h_S` on the module `Z(S)`, preserved by
the isomorphisms of `Z` which come from orientation-preserving diffeomorphisms.  The theory with
its hermitian structure is *unitary* when the opposite orientation of a compact manifold gives the
conjugate vector, and orientation reversal of bordisms is adjunction for these forms: the opposite
orientation turns a bordism `W` from `S` to `T` into a bordism `W*` from `T` to `S`, and `Z(W*)` is
the adjoint of `Z(W)`.

## Main definition

* `BordismB.TQFT.IsUnitary Z h`: the forms `h` make the theory `Z` unitary.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Manifold ContDiff

universe u

noncomputable section

namespace BordismB

namespace TQFT

variable {A : Type u} [CommRing A] [StarRing A] {m : ℕ}

/-- A **unitary**, or hermitian, topological quantum field theory: a theory `Z` with values in
the modules over a commutative ring `A` with a conjugation, and for every closed oriented manifold
`S` a form `h S` on `Z(S)` with values in `A`, conjugate-linear in its first argument and linear in
its second, with the properties below. Hermitian non-degenerate forms have the others as soon as
they have (5') and the unit vector of the empty manifold has norm one
(`BordismB.TQFT.IsUnitary.of_map_reverse`).

Convention: the conjugation of the ground ring is its star, the forms are conjugate-linear in the first argument, and the unitarity axiom is taken in its adjoint form (5'), for classes of bordisms between closed manifolds, and in its first form (5) as well; the form of a disjoint union is not asked to be the product of the forms of its parts.

The properties are:

* every `h S` is hermitian: `h S y x` is the conjugate of `h S x y`;
* every `h S` is non-degenerate: `x ↦ h S x ·` is a bijection from `Z(S)` to its dual module;
* the forms are natural: the isomorphism `Z(f)` of an orientation-preserving diffeomorphism
  `f` from `S` to `T` carries `h S` to `h T`;
* (5) for every compact manifold `W` with boundary `S`, a bordism from the empty manifold to `S`
  with vector `v = Z(W) 1`, the manifold `W*` with the opposite orientation has the conjugate
  vector, the functional `h S v ·` on `Z(S)`; so the form of `Z(∅) = A` is the standard one;
* (5') for every bordism `W` from `S` to `T`, the map of the bordism `W*` from `T` to `S` with the
  opposite orientation is the adjoint of `Z(W)`: `h T (Z(W) x) y = h S x (Z(W*) y)`.

See more: standard textbooks
See more: atiyah-tqft-1988 p.8 -/
structure IsUnitary (Z : TQFT m (ModuleCat.{u} A))
    (h : ∀ S : ClosedOrientedManifold m, Z.obj S →ₗ⋆[A] Z.obj S →ₗ[A] A) : Prop where
  /-- The forms are hermitian. -/
  symm : ∀ (S : ClosedOrientedManifold m) (x y : Z.obj S), h S y x = star (h S x y)
  /-- The forms are non-degenerate. -/
  bijective : ∀ S : ClosedOrientedManifold m, Function.Bijective (h S)
  /-- The forms are preserved by orientation-preserving diffeomorphisms. -/
  map_ofDiffeo : ∀ {S T : ClosedOrientedManifold m} (f : S.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ T.carrier)
    (hf : S.orientation.Preserves T.orientation f) (x y : Z.obj S),
    h T ((Z.map (Hom.ofDiffeo f hf : S ⟶ T)).hom x) ((Z.map (Hom.ofDiffeo f hf : S ⟶ T)).hom y) =
      h S x y
  /-- The vector of a compact manifold with the opposite orientation is the conjugate one. -/
  map_reverse_vector : ∀ {S : ClosedOrientedManifold m} (W : 𝟙_ (ClosedOrientedManifold m) ⟶ S)
    (y : Z.obj S), (Z.map (Hom.reverse W : S ⟶ 𝟙_ (ClosedOrientedManifold m))).hom y =
      (ε Z.toFunctor).hom (h S ((Z.map W).hom ((ε Z.toFunctor).hom (1 : A))) y)
  /-- The map of a bordism with the opposite orientation is the adjoint. -/
  map_reverse : ∀ {S T : ClosedOrientedManifold m} (W : S ⟶ T) (x : Z.obj S) (y : Z.obj T),
    h T ((Z.map W).hom x) y = h S x ((Z.map (Hom.reverse W : T ⟶ S)).hom y)

end TQFT

end BordismB
