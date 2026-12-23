import Canon.InfinityCat.EquivalentFunctors
import Canon.InfinityFoundations.CoCartesianFibrationCategory

/-!
# Straightening of coCartesian fibrations

Functors from a small simplicial set `S` to the ∞-category of ∞-categories are the same as
coCartesian fibrations over `S`.  Small means belonging to `SSet.{u}`; a small simplicial set
maps to `CatInfty.{u}` through its lift to `SSet.{u + 1}`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet

namespace InfinityFoundations

/-- **Straightening of coCartesian fibrations.**  There are equivalences of ∞-categories `e S`
from `Fun(S, Cat_∞)` to `coCart(S)`, one for each small simplicial set `S`, such that for every
map `f : T ⟶ S` restriction along `f` followed by `e T` is naturally equivalent to `e S` followed
by pullback along `f`, and such that over a point `e` is naturally equivalent to the
identification of both sides with `Cat_∞`.  If an object `X` of `coCart(S)` is equivalent to the
image of a functor `F`, the values of `F` at the vertices are equivalent to the fibres of `X`,
and under these equivalences the value of `F` at an edge `a : s ⟶ t` is naturally equivalent to
every coCartesian transport `X_s ⟶ X_t` along `a`, of which there is one.

Catalogue: qt-thm-w-gl-straightening-for-cocartesian-fibrations
First proved or stated (we believe): Lurie (2009), Higher Topos Theory.
See more: lurie-htt p.187 -/
theorem exists_coCartesianStraightening :
    ∃ e : ∀ S : SSet.{u},
        (ihom (SSet.uliftFunctor.{u + 1, u}.obj S)).obj InfinityCat.CatInfty.{u} ⟶
          coCartesianFibrationCategory S,
      (∀ S : SSet.{u}, InfinityCat.IsEquivalence (e S)) ∧
      (∀ (S T : SSet.{u}) (f : T ⟶ S),
        InfinityCat.AreEquivalentFunctors
          ((MonoidalClosed.pre (SSet.uliftFunctor.{u + 1, u}.map f)).app
              InfinityCat.CatInfty.{u} ≫ e T)
          (e S ≫ coCartesianFibrationPullback f)) ∧
      InfinityCat.AreEquivalentFunctors
        (MonoidalClosed.curry (snd (SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u}))
            InfinityCat.CatInfty.{u}) ≫
          e (Δ[0] : SSet.{u}) ≫ pointCoCartesianFibrationsToCatInfty)
        (𝟙 InfinityCat.CatInfty.{u}) ∧
      ∀ (S : SSet.{u}) (F : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ InfinityCat.CatInfty.{u})
        (X : (coCartesianFibrationCategory S) _⦋0⦌)
        (i : Edge ((e S).app _ (SSet.unitHomEquiv _ (MonoidalClosed.curry' F))) X),
        (coCartesianFibrationCategory S).IsInvertibleEdge i.edge →
        ∃ α : ∀ s : S _⦋0⦌, (InfinityCat.CatInfty.obj (F.app _ (ULift.up s))).obj ⟶
            coCartesianFibrationCategory.fibreAt X s,
          (∀ s, InfinityCat.IsEquivalence (α s)) ∧
          ∀ (s t : S _⦋0⦌) (a : Edge s t),
            (∃ P : coCartesianFibrationCategory.fibreAt X s ⟶
                coCartesianFibrationCategory.fibreAt X t,
              InfinityCat.IsAssociatedFunctor (coCartesianFibrationCategory.toOver X).hom a P) ∧
            ∀ P : coCartesianFibrationCategory.fibreAt X s ⟶
                coCartesianFibrationCategory.fibreAt X t,
              InfinityCat.IsAssociatedFunctor (coCartesianFibrationCategory.toOver X).hom a P →
              InfinityCat.AreEquivalentFunctors (α s ≫ P)
                ((InfinityCat.CatInfty.functor
                    ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj S) (ULift.up a.edge)
                      (congrArg ULift.up a.src_eq) (congrArg ULift.up a.tgt_eq)).map F)).hom ≫
                  α t) :=
  sorry

end InfinityFoundations
