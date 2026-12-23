import Canon.AlgebraicGeometry.Adic.AdicSpace.Affinoid
import Canon.AlgebraicGeometry.Adic.ValuedSpace.TopRinged
import Canon.Lemmas.Padic.SquareTopology
import Canon.RingTheory.Valuation.AffinoidAlgebra

/-!
# Adic spaces over a nonarchimedean field

An adic space over a complete nonarchimedean field `k` is an object of the category `(V)` of
valued locally ringed spaces over `k` that is locally an affinoid adic space: every point has an
open neighbourhood `U` such that the restricted triple `(U, 𝒪_X|_U, (|·(x)|)_{x ∈ U})` is
isomorphic in `(V)` to the triple of the adic spectrum `Spa(R, R⁺)` of an affinoid `k`-algebra
whose structure presheaf is a sheaf.

## Main definitions

* `AlgebraicGeometry.ValuedSpaceOver.IsAdicSpace`: the object `X` of `(V)` over `k` is an adic
  space over `k`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u v

namespace AlgebraicGeometry.ValuedSpaceOver

variable {k : Type u} [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k]

/-- The conditions on an isomorphism `e` between the restriction to an open set `U` of the space
with its sheaf of topological rings underlying an object `X` of `(V)` over `k` and the affinoid
adic space `Spa(R, R⁺)` of a sheafy Huber pair on a `k`-algebra `R` to be an isomorphism in `(V)`
of the restricted triple `(U, 𝒪_X|_U, (|·(x)|)_{x ∈ U})` with `Spa(R, R⁺)`: the maps of sections
of `e` (continuous in both directions) are homomorphisms of `k`-algebras, and at every point `x`
of `U` the valuation of the stalk of `X` at `x` pulls back to the valuation of the stalk of
`Spa(R, R⁺)` at the image of `x`: `|e^♯ a(x)| ≤ |e^♯ b(x)|` exactly when
`|a(e(x))| ≤ |b(e(x))|`. -/
def IsSpaChart (X : ValuedSpaceOver.{u, v} k) (U : Opens X.carrier) {R : Type u} [CommRing R]
    [TopologicalSpace R] [Algebra k R] (P : HuberPair R) (hP : P.IsSheafy)
    (e : X.toTopPresheafedSpace.restrict U.isOpenEmbedding ≅
      (Spa.valuedSpace P hP).toPresheafedSpace) : Prop :=
  (∀ (V : Opens (Spa.valuedSpace P hP).carrier) (c : k),
    e.hom.c.app (op V) (Spa.toStructureSections P V.1 (algebraMap k R c)) =
      algebraMap k (X.presheaf.obj
        (op (U.isOpenEmbedding.isOpenMap.functor.obj ((Opens.map e.hom.base).obj V)))) c) ∧
  ∀ (x : U) (V : Opens (Spa.valuedSpace P hP).carrier) (hx : e.hom.base x ∈ V)
    (a b : (Spa.valuedSpace P hP).presheaf.obj (op V)),
    X.valuation x.1 (X.presheaf.germ
          (U.isOpenEmbedding.isOpenMap.functor.obj ((Opens.map e.hom.base).obj V)) x.1
          ⟨x, hx, rfl⟩ (e.hom.c.app (op V) a)) ≤
        X.valuation x.1 (X.presheaf.germ
          (U.isOpenEmbedding.isOpenMap.functor.obj ((Opens.map e.hom.base).obj V)) x.1
          ⟨x, hx, rfl⟩ (e.hom.c.app (op V) b)) ↔
      ((Spa.valuedSpace P hP).valuation (e.hom.base x)).vle
        (TopCat.Presheaf.germ ((Spa.valuedSpace P hP).presheaf ⋙ forget₂ TopCommRingCat CommRingCat)
          V (e.hom.base x) hx a)
        (TopCat.Presheaf.germ ((Spa.valuedSpace P hP).presheaf ⋙ forget₂ TopCommRingCat CommRingCat)
          V (e.hom.base x) hx b)

/-- An object `X` of the category `(V)` of valued locally ringed spaces over a complete
nonarchimedean field `k` is an *adic space over `k`* when it is locally an affinoid adic space:
every point of `X` has an open neighbourhood `U` such that the restricted triple
`(U, 𝒪_X|_U, (|·(x)|)_{x ∈ U})` is isomorphic in `(V)` to the affinoid adic space `Spa(R, R⁺)`
of an affinoid `k`-algebra `(R, R⁺)` whose structure presheaf on the adic spectrum is a sheaf:
the adic spectrum with its structure sheaf and the valuations of its points (`Spa.valuedSpace`).

See more: scholze-perfectoid-spaces p.11
See more: scholze-perfectoid-spaces p.10
See more: scholze-perfectoid-spaces p.11
Convention: the isomorphism in `(V)` of the restricted triple is spelled out (`ValuedSpaceOver.IsSpaChart`) as an isomorphism of the restricted space with its sheaf of topological rings that is `k`-linear on sections and matches the valuations of the stalks; each `R` lives in the universe of `k`. -/
def IsAdicSpace (X : ValuedSpaceOver.{u, v} k) : Prop :=
  haveI := IsNonarchimedeanField.of_normed k
  ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧
    ∃ (R : Type u) (_ : CommRing R) (_ : TopologicalSpace R) (_ : Algebra k R)
      (P : AffinoidAlgebra k R) (hP : P.toHuberPair.IsSheafy)
      (e : X.toTopPresheafedSpace.restrict U.isOpenEmbedding ≅
        (Spa.valuedSpace P.toHuberPair hP).toPresheafedSpace),
      X.IsSpaChart U P.toHuberPair hP e

end AlgebraicGeometry.ValuedSpaceOver
