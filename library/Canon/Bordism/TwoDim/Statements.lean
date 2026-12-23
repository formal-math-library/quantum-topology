/-
The classification of two-dimensional topological quantum field theories by commutative
Frobenius algebras, and the correspondence between their morphisms.
-/
import Canon.Bordism.TwoDim.CircleAlgebra
import Canon.Frobenius.Category
import Canon.Frobenius.Hom
import Canon.TensorCat.Coordinate
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Groupoid

/-!
# Two-dimensional theories and commutative Frobenius algebras

A two-dimensional topological quantum field theory over a field `k` is a symmetric monoidal
functor `Z` from the category of closed oriented one-manifolds and classes of oriented surfaces
between them to the category of vector spaces over `k`.  Its value `Z(S¹)` on the circle carries
four linear maps, the images of the pair of pants, the disc and their reverses.

* `BordismB.TQFT.exists_equivalence_commFrobAlgCat`: the theories and the commutative Frobenius
  algebras over `k` both form groupoids, and there is an equivalence between them that sends a
  theory `Z` to `Z(S¹)` with the four maps induced by `Z`.
* `BordismB.TQFT.isHom_app_circle_and_exists_hom_of_isHom`: the component at the circle of a
  morphism of theories is a homomorphism of Frobenius algebras, and every homomorphism of
  Frobenius algebras `h : F(S¹) → G(S¹)` is the component at the circle of a morphism of
  theories, given at a one-manifold with `n` labelled components by `h^{⊗n}` in coordinates.
-/

open CategoryTheory MonoidalCategory

universe u

namespace BordismB

namespace TQFT

/-- The classification of two-dimensional topological quantum field theories.  Let `k` be a
field.  The category of two-dimensional theories with values in the vector spaces over `k`, with
the monoidal natural transformations as morphisms, is a groupoid, and so is the category of
commutative Frobenius algebras over `k`.  There is an equivalence `e` between the two which on
objects is `Z ↦ Z(S¹)`: for every theory `Z` there is a linear isomorphism from `Z(S¹)` onto the
Frobenius algebra `e(Z)` which carries the product, unit, coproduct and counit that `Z` induces
on `Z(S¹)` to the product, unit, coproduct and counit of `e(Z)`.

Catalogue: qt-thm-classification-of-2-dimensional-tqfts-by-commutative-frobeni
First proved or stated (we believe): Dijkgraaf (1989), A geometrical approach to two-dimensional conformal field theory [original statement]; Sawin (1995), Direct sum decompositions and indecomposable TQFT's [TQFTs determined by Frobenius algebras]; Abrams (1996), Two-dimensional topological quantum field theories and Frobenius algebras [detailed proof]. -/
theorem exists_equivalence_commFrobAlgCat (k : Type u) [Field k] :
    IsGroupoid (TQFT 1 (ModuleCat.{u} k)) ∧ IsGroupoid (CommFrobAlgCat.{u, u} k) ∧
      ∃ e : TQFT 1 (ModuleCat.{u} k) ≌ CommFrobAlgCat.{u, u} k,
        ∀ Z : TQFT 1 (ModuleCat.{u} k), ∃ φ : Z.obj circle ≃ₗ[k] e.functor.obj Z,
          FrobeniusAlgebra.IsHom Z.circleMul Z.circleUnit Z.circleComul Z.circleCounit
            (LinearMap.mul' k (e.functor.obj Z)) (Algebra.linearMap k (e.functor.obj Z))
            Coalgebra.comul Coalgebra.counit φ.toLinearMap :=
  sorry

/-- Morphisms of two-dimensional theories and homomorphisms of Frobenius algebras.  Let `F` and
`G` be two-dimensional topological quantum field theories over a field `𝔽`, and give `F(S¹)` and
`G(S¹)` the products, units, coproducts and counits that `F` and `G` induce.

1. For every morphism `η : F ⟶ G`, a monoidal natural transformation, the component of `η` at
   the circle is a homomorphism of Frobenius algebras `F(S¹) → G(S¹)`.
2. For every homomorphism of Frobenius algebras `h : F(S¹) → G(S¹)` there is a morphism
   `η : F ⟶ G` whose component at the circle is `h`, and whose component at any closed oriented
   one-manifold `M` is given in coordinates by the tensor power of `h`: for every `n`, every
   labeling `φ` of `M` by `n` circles and every `a` in `F(M)`, the coordinate of `η_M(a)` at
   `φ` is `h^{⊗n}` applied to the coordinate of `a` at `φ`.

Convention: in part 2 `F` and `G` are any two theories and `h` is any homomorphism between their values on the circle; a labeling of `M` by `n` circles is any isomorphism of the bordism category from the disjoint union of `n` circles onto `M`, such as the class of a diffeomorphism.

Catalogue: qt-lem-tqft-morphisms-correspond-to-frobenius-algebra-homomorphisms
First proved or stated (we believe): Abrams (1996), Two-dimensional topological quantum field theories and Frobenius algebras. -/
theorem isHom_app_circle_and_exists_hom_of_isHom (𝔽 : Type u) [Field 𝔽]
    (F G : TQFT 1 (ModuleCat.{u} 𝔽)) :
    (∀ η : F ⟶ G,
      FrobeniusAlgebra.IsHom F.circleMul F.circleUnit F.circleComul F.circleCounit
        G.circleMul G.circleUnit G.circleComul G.circleCounit (η.hom.hom.app circle).hom) ∧
      ∀ h : F.obj circle →ₗ[𝔽] G.obj circle,
        FrobeniusAlgebra.IsHom F.circleMul F.circleUnit F.circleComul F.circleCounit
          G.circleMul G.circleUnit G.circleComul G.circleCounit h →
        ∃ η : F ⟶ G, (η.hom.hom.app circle).hom = h ∧
          ∀ (n : ℕ) (M : ClosedOrientedManifold 1) (φ : BraidRep.tensorPow circle n ≅ M)
            (a : F.obj M),
            TensorCat.coordinate G.toFunctor φ ((η.hom.hom.app M).hom a) =
              PiTensorProduct.map (fun _ => h) (TensorCat.coordinate F.toFunctor φ a) :=
  sorry

end TQFT

end BordismB
