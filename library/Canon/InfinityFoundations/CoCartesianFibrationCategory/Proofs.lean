import Canon.InfinityFoundations.CoCartesianFibrationCategory.Statements
import Canon.Lemmas.InfinityCat.Straightening.Assembly
import Canon.Lemmas.InfinityCat.Straightening.Point
import Canon.Lemmas.InfinityCat.Straightening.StepA
import Canon.Lemmas.InfinityCat.Straightening.StepB
import Canon.Lemmas.InfinityCat.Straightening.TransportData

/-!
# Straightening of coCartesian fibrations, proved

The coCartesian systems form a span of trivial fibrations between the functors into the universe
of coCartesian families and the coCartesian fibrations, natural in the base, and their transports
out of a vertex give the data along the edges.

## Main results

* `InfinityFoundations.exists_coCartesianStraightening_proved`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet

namespace InfinityFoundations

open InfinityCat.Straightening in
/-- **Straightening of coCartesian fibrations, proved.**

Route: the published proof deduces the equivalence from the straightening Quillen equivalence of
marked simplicial sets (Higher topos theory, Theorem 3.2.0.1) and the presentation of functor
∞-categories by projective model structures (Proposition 4.2.4.4); neither is used.  The
departure is a span of simplicial sets of systems of transports
`InfinityCat.Straightening.coCartesianSystems`, natural in the base, whose legs are trivial
fibrations by `InfinityCat.Straightening.trivialFibrations_coCartesianSystemsToFunctors` and
`InfinityCat.Straightening.trivialFibrations_coCartesianSystemsToNerve`; the clause on transports
is `InfinityCat.Straightening.exists_transport_data`, and the assembly is
`InfinityFoundations.exists_coCartesianStraightening_of_spans`. -/
theorem exists_coCartesianStraightening_proved :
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
                  α t)  :=
  have := InfinityCat.Straightening.isIso_pointCoCartesianFibrationsToCatInfty.{u}
  exists_coCartesianStraightening_of_spans.{u} coCartesianSystemsToFunctors
    coCartesianSystemsToNerve trivialFibrations_coCartesianSystemsToFunctors
    trivialFibrations_coCartesianSystemsToNerve coCartesianSystemsBaseChange
    coCartesianSystemsBaseChange_toFunctors
    coCartesianSystemsBaseChange_toNerve
    fun _ g r h => exists_transport_data g r h

end InfinityFoundations
