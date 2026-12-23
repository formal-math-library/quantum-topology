import Canon.AlgebraicGeometry.Group.Kernel
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Isogenies and central isogenies of group schemes over a field

A group scheme over a field `K` is a group object of the category of schemes over `Spec K`, and a
homomorphism of group schemes is a morphism of group objects.  A homomorphism `f : G ⟶ H` is an
isogeny when it is surjective and its kernel is a finite group scheme over `K`.  Surjectivity is
that of homomorphisms of group schemes: every point of `H` comes from a point of `G` after a
flat, surjective base change that is locally of finite presentation.  An isogeny is central when
its kernel lies in the centre of `G`, a condition on the points of `G` with values in all schemes
over `K`; then `G` is a central cover of `H`.  A central cover is trivial when it is an
isomorphism.

## Main definitions

* `AlgebraicGeometry.GroupScheme.IsIsogeny f`: `f` is an isogeny.
* `AlgebraicGeometry.GroupScheme.IsCentralIsogeny f`: `f` is a central isogeny.
* `AlgebraicGeometry.GroupScheme.IsTrivialCentralCover f`: the central cover `f` is trivial.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace AlgebraicGeometry.GroupScheme

variable {K : Type u} [Field K] {G H : Grp (Over (Spec (CommRingCat.of K)))}

/-- A homomorphism `f : G ⟶ H` of group schemes over a field `K` is an isogeny: `f` is
surjective and its kernel `ker f = G ×_H Spec K` is a finite group scheme over `K`, one whose
structure morphism to `Spec K` is finite.  Surjective is meant as for homomorphisms of group
schemes, on points after an fppf base change: for every scheme `T` over `K` and every `T`-point
`c` of `H` there are a morphism `g : T' ⟶ T` that is flat, surjective and locally of finite
presentation, and a `T'`-point `b` of `G` that `f` sends to the restriction of `c` along `g`.

Original citation: Poonen (2017), Rational points on varieties, p.148.
See more: Genestier–Ngô, Lectures on Shimura varieties
Convention: surjective has the usual sense for homomorphisms of group schemes (a surjection of fppf sheaves, stronger than surjectivity on the underlying spaces when `H` is not reduced), and the notion is defined for all group schemes over `K`, where a standard treatment takes connected algebraic groups, that is, connected group schemes of finite type over `K`. -/
def IsIsogeny (f : G ⟶ H) : Prop :=
  (∀ (T : Over (Spec (CommRingCat.of K))) (c : T ⟶ H.X),
    ∃ (T' : Over (Spec (CommRingCat.of K))) (g : T' ⟶ T) (b : T' ⟶ G.X),
      Flat g.left ∧ Surjective g.left ∧ LocallyOfFinitePresentation g.left ∧
        g ≫ c = b ≫ f.hom.hom) ∧
    IsFinite (Grp.kernel f).X.hom

/-- An isogeny `f : G ⟶ H` of group schemes over a field `K` is central, and `G` is then a
central cover of `H`: the kernel of `f`, as a group scheme, lies in the centre of `G`.  Points
express this containment: for every scheme `T` over `K`, every `T`-point `x` of `G` that `f`
sends to the unit of the group `H(T)`, that is, every `T`-point of the kernel, commutes with
every `T`-point `g` of `G`.

Original citation: Poonen (2017), Rational points on varieties, p.148.
See more: Genestier–Ngô, Lectures on Shimura varieties
Convention: the kernel lies in the centre as a group functor, on points with values in every scheme over `K` and not only on points with values in `K`; connectedness and finite type, which a standard treatment assumes of `G` and `H`, are not required. -/
def IsCentralIsogeny (f : G ⟶ H) : Prop :=
  IsIsogeny f ∧ ∀ (T : Over (Spec (CommRingCat.of K))) (x g : T ⟶ G.X),
    x ≫ f.hom.hom = 1 → x * g = g * x

/-- A central cover `f : G' ⟶ G` of group schemes over a field `K`, that is, a central isogeny
from `G'` to `G`, is trivial: `f` is an isomorphism of group schemes.

Original citation: Poonen (2017), Rational points on varieties, p.148.
See more: Genestier–Ngô, Lectures on Shimura varieties -/
def IsTrivialCentralCover {G' : Grp (Over (Spec (CommRingCat.of K)))} (f : G' ⟶ G) : Prop :=
  IsCentralIsogeny f ∧ IsIso f

end AlgebraicGeometry.GroupScheme
