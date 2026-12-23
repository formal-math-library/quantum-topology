import Canon.InfinityFoundations.LeftFibrationCategory.Statements
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Assembly
import Canon.Lemmas.InfinityCat.LeftStraighten.StepA
import Canon.Lemmas.InfinityCat.LeftStraighten.SystemsToNerve

/-!
# Straightening of left fibrations, proved

Left families over products with simplices, with left fibrations over the base and transports
between them, form for each small `S` a simplicial set with two trivial fibrations: to functors
from `S` into the universe of left families and to the ∞-category of left fibrations over `S`.
They are natural in `S`, and over a point they identify the universe with spaces, so they give
the straightening.

## Main results

* `InfinityFoundations.exists_straightening_leftFibrations_proved`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat.LeftStraighten

namespace InfinityFoundations

/-- **Straightening of left fibrations.**  Functors from a small simplicial set `S` to spaces are
left fibrations over `S`, naturally in `S`, by evaluation at a point when `S` is one, and with
the values as fibres.

Route: the result cited is Higher topos theory, Theorem 2.2.1.2, with the nerve of the
simplicial category of fibrant objects of the model category over `S`.  Departures: the proof
uses neither the straightening functor nor a model structure, so none of the results cited
there.  It compares both sides with `InfinityCat.LeftStraighten.leftSystems`: forgetting
transports is `InfinityCat.LeftStraighten.trivialFibrations_leftSystemsToFunctors`, reading them
as a simplex of the coherent nerve is
`InfinityCat.LeftStraighten.trivialFibrations_leftSystemsToNerve`, both commute strictly with
change of base, and `InfinityFoundations.exists_straightening_of_spans` turns such spans into
equivalences that are natural, are evaluation at a point and compute the fibres. -/
theorem exists_straightening_leftFibrations_proved :
    ∃ Φ : ∀ S : SSet.{u},
        (ihom (SSet.uliftFunctor.{u + 1, u}.obj S)).obj SSet.infinityCategoryOfSpaces.{u} ⟶
          leftFibrationCategory S,
      (∀ S : SSet.{u}, InfinityCat.IsEquivalence (Φ S)) ∧
      (∀ (S T : SSet.{u}) (f : T ⟶ S),
        InfinityCat.AreEquivalentFunctors
          ((MonoidalClosed.pre (SSet.uliftFunctor.{u + 1, u}.map f)).app
              SSet.infinityCategoryOfSpaces.{u} ≫ Φ T)
          (Φ S ≫ leftFibrationPullback f)) ∧
      InfinityCat.AreEquivalentFunctors (Φ (Δ[0] : SSet.{u}) ≫ pointLeftFibrationsToSpaces)
        (lift (SSet.const (ULift.up (SSet.stdSimplex.obj₀Equiv.symm 0))) (𝟙 _) ≫
          (ihom.ev (SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u}))).app
            SSet.infinityCategoryOfSpaces.{u}) ∧
      ∀ (S : SSet.{u}) (s : S _⦋0⦌),
        InfinityCat.AreEquivalentFunctors (Φ S ≫ leftFibrationFibre s)
          (lift (SSet.const (ULift.up s)) (𝟙 _) ≫
            (ihom.ev (SSet.uliftFunctor.{u + 1, u}.obj S)).app
              SSet.infinityCategoryOfSpaces.{u}) :=
  exists_straightening_of_spans leftSystemsToFunctors leftSystemsToNerve
    trivialFibrations_leftSystemsToFunctors trivialFibrations_leftSystemsToNerve
    (fun f => leftSystemsBaseChange f) (fun f => leftSystemsBaseChange_toFunctors f)
    (fun f => leftSystemsBaseChange_toNerve f)

end InfinityFoundations
