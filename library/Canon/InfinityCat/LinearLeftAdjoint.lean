import Canon.InfinityCat.AdjointableSquare
import Canon.InfinityCat.LeftProjectionMap

/-!
# Left adjoints that are linear and commute with base change

Pullback along a map `f` of spaces is a symmetric monoidal functor `f^*`.  A push-forward `f_!`
left adjoint to it is linear over the target if the projection formula holds, and it commutes with
base change along a commutative square if the mate of the square of pullbacks is invertible.
These are the two properties asked of the push-forwards in a pull-push formula.

## Main definitions

* `InfinityCat.HasLinearLeftAdjoint p q f`: the left adjoint of a symmetric monoidal functor
  exists and satisfies the projection formula.
* `InfinityCat.LeftAdjointRestricts G A B`: the left adjoint exists and carries `A` into `B`.
* `InfinityCat.LeftAdjointsCommute G G' a b`: the left adjoints on two sides of a commutative
  square exist and commute with the functors on the other two.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

open SymmetricMonoidalInfinityCategory

/-- The map `f` is a symmetric monoidal functor between the symmetric monoidal
infinity-categories `p` and `q` whose functor of underlying infinity-categories has a left
adjoint, and every such left adjoint satisfies the projection formula.

See more: standard notion (projection formula; Gaitsgory, Contractibility, 1.5)
Convention: the left adjoint is not part of the data; left adjoints are unique up to equivalence. -/
def HasLinearLeftAdjoint {E E' : SSet.{u}} (p : E ⟶ NFin.{u}) (q : E' ⟶ NFin.{u}) (f : E ⟶ E') :
    Prop :=
  ∃ (hp : IsSymmetricMonoidal p) (hq : IsSymmetricMonoidal q)
    (hf : IsSymmetricMonoidalFunctor ⟨E, p, hp⟩ ⟨E', q, hq⟩ f),
    (∃ l, Nonempty (Adjunction l (underlyingFunctor hf))) ∧
      ∀ l (adj : Adjunction l (underlyingFunctor hf)), SatisfiesLeftProjectionFormula hf adj

/-- The functor `G` of infinity-categories has a left adjoint and every left adjoint of it carries
the subcomplex `A` into `B`.

See more: standard notion (restriction of an adjunction to subcategories)
Convention: the subcomplexes are meant to be full and closed under equivalence, so the choice of left adjoint does not matter; if `G` carries `B` into `A` the adjunction then restricts to them. -/
def LeftAdjointRestricts {C D : SSet.{u}} (G : D ⟶ C) (A : C.Subcomplex) (B : D.Subcomplex) :
    Prop :=
  ∃ (hC : Quasicategory C) (hD : Quasicategory D),
    let g : (⟨D, hD⟩ : SSet.QCat.{u}) ⟶ ⟨C, hC⟩ := ObjectProperty.homMk G
    (∃ l, Nonempty (Adjunction l g)) ∧
      ∀ l (_ : Adjunction l g), Subcomplex.range (A.ι ≫ l.hom) ≤ B

attribute [local instance] CategoryTheory.Bicategory.homCategory

/-- The square `G ≫ a = b ≫ G'` of functors between infinity-categories commutes, `G` and `G'` have
left adjoints `F` and `F'`, and these commute with `a` and `b`: filled by the identity the square is
left adjointable, that is, its mate from `a ≫ F'` to `F ≫ b` is invertible.  For the pullbacks of a
cartesian square of spaces this is base change for the push-forwards.

See more: standard notion (Lurie, Higher Algebra, 4.7.4.13, with left adjoints)
Convention: the square commutes on the nose, as squares of pullback functors do; its filling is the constant transformation. -/
def LeftAdjointsCommute {C D C' D' : SSet.{u}} (G : D ⟶ C) (G' : D' ⟶ C') (a : C ⟶ C')
    (b : D ⟶ D') : Prop :=
  ∃ (hC : Quasicategory C) (hD : Quasicategory D) (hC' : Quasicategory C')
    (hD' : Quasicategory D') (h : G ≫ a = b ≫ G'),
    let g : (⟨D, hD⟩ : SSet.QCat.{u}) ⟶ ⟨C, hC⟩ := ObjectProperty.homMk G
    let g' : (⟨D', hD'⟩ : SSet.QCat.{u}) ⟶ ⟨C', hC'⟩ := ObjectProperty.homMk G'
    let filling : g ≫ ObjectProperty.homMk a ≅ ObjectProperty.homMk b ≫ g' :=
      eqToIso (ObjectProperty.hom_ext _ h)
    IsLeftAdjointable filling

end InfinityCat
