import Canon.AlgebraicGeometry.Adic.AdicSpace.Affinoid
import Canon.AlgebraicGeometry.Adic.ValuedSpace.TopRinged
import Canon.Lemmas.Padic.SquareTopology
import Canon.RingTheory.Valuation.AffinoidAlgebra

/-!
# Affinoid adic spaces over a nonarchimedean field

For an affinoid algebra `(R, R⁺)` over a complete nonarchimedean field `k` whose structure
presheaf is a sheaf, the adic spectrum `Spa(R, R⁺)` with its structure sheaf and the valuations
of its points is an object of the category `(V)` of valued locally ringed spaces over `k`. An
object of `(V)` is an affinoid adic space when it is isomorphic in `(V)` to such a triple.

## Main definitions

* `AlgebraicGeometry.ValuedSpaceOver.IsAffinoid`: the object `X` of `(V)` over `k` is an affinoid
  adic space.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u v

namespace AlgebraicGeometry.ValuedSpaceOver

variable {k : Type u} [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k]

/-- The conditions on an isomorphism `e` between the spaces with sheaves of topological rings
underlying an object `X` of `(V)` over `k` and the affinoid adic space `Spa(R, R⁺)` of a sheafy
Huber pair on a `k`-algebra `R` to be an isomorphism in `(V)`: the maps of sections of `e`
(continuous in both directions) are homomorphisms of `k`-algebras, and at every point `x` of `X`
the valuation of the stalk of `X` at `x` pulls back to the valuation of the stalk of
`Spa(R, R⁺)` at the image of `x`: `|e^♯ a(x)| ≤ |e^♯ b(x)|` exactly when
`|a(e(x))| ≤ |b(e(x))|`. -/
def IsSpaIso (X : ValuedSpaceOver.{u, v} k) {R : Type u} [CommRing R] [TopologicalSpace R]
    [Algebra k R] (P : HuberPair R) (hP : P.IsSheafy)
    (e : X.toTopPresheafedSpace ≅ (Spa.valuedSpace P hP).toPresheafedSpace) : Prop :=
  (∀ (U : Opens (Spa.valuedSpace P hP).carrier) (c : k),
    e.hom.c.app (op U) (Spa.toStructureSections P U.1 (algebraMap k R c)) =
      algebraMap k (X.presheaf.obj (op ((Opens.map e.hom.base).obj U))) c) ∧
  ∀ (x : X.carrier) (U : Opens (Spa.valuedSpace P hP).carrier) (hx : e.hom.base x ∈ U)
    (a b : (Spa.valuedSpace P hP).presheaf.obj (op U)),
    X.valuation x (X.presheaf.germ ((Opens.map e.hom.base).obj U) x hx (e.hom.c.app (op U) a)) ≤
        X.valuation x
          (X.presheaf.germ ((Opens.map e.hom.base).obj U) x hx (e.hom.c.app (op U) b)) ↔
      ((Spa.valuedSpace P hP).valuation (e.hom.base x)).vle
        (TopCat.Presheaf.germ ((Spa.valuedSpace P hP).presheaf ⋙ forget₂ TopCommRingCat CommRingCat)
          U (e.hom.base x) hx a)
        (TopCat.Presheaf.germ ((Spa.valuedSpace P hP).presheaf ⋙ forget₂ TopCommRingCat CommRingCat)
          U (e.hom.base x) hx b)

/-- An object `X` of the category `(V)` of valued locally ringed spaces over a complete
nonarchimedean field `k` is an *affinoid adic space* when it is isomorphic in `(V)` to the
affinoid adic space `Spa(R, R⁺)` of an affinoid `k`-algebra `(R, R⁺)` whose structure presheaf
on the adic spectrum is a sheaf: the adic spectrum with its structure sheaf and, on the stalk at
each point `x`, the valuation `f ↦ |f(x)|` (`Spa.valuedSpace`).

See more: scholze-perfectoid-spaces p.10
See more: scholze-perfectoid-spaces p.11
See more: scholze-perfectoid-spaces p.10
Convention: the isomorphism in `(V)` is spelled out (`ValuedSpaceOver.IsSpaIso`) as an isomorphism of the spaces with their sheaves of topological rings that is `k`-linear on sections and matches the valuations of the stalks; `R` lives in the universe of `k`. -/
def IsAffinoid (X : ValuedSpaceOver.{u, v} k) : Prop :=
  haveI := IsNonarchimedeanField.of_normed k
  ∃ (R : Type u) (_ : CommRing R) (_ : TopologicalSpace R) (_ : Algebra k R)
    (P : AffinoidAlgebra k R) (hP : P.toHuberPair.IsSheafy)
    (e : X.toTopPresheafedSpace ≅ (Spa.valuedSpace P.toHuberPair hP).toPresheafedSpace),
    X.IsSpaIso P.toHuberPair hP e

end AlgebraicGeometry.ValuedSpaceOver
