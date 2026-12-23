import Canon.InfinityCat.EquivalentFunctors
import Canon.InfinityCat.Equivalence
import Canon.InfinityFoundations.LeftFibrationCategory

/-!
# Straightening of left fibrations
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace InfinityFoundations

/-- **Straightening of left fibrations.**  There is a family of equivalences
`Φ S : Fun(S, Spaces) ⟶ LFib(S)`, one for each small simplicial set `S`, such that for every
`f : T ⟶ S` restriction along `f` corresponds to pullback along `f` up to natural equivalence;
for `S = Δ[0]`, with left fibrations over the point read as spaces, it is evaluation at the
point; and the fibre of `Φ S F` at a vertex `s` is equivalent to the value `F s`, naturally in
`F`.  A small simplicial set is regarded in the next universe by the lift of universes.

Catalogue: qt-thm-w-gl-straightening-for-left-fibrations
First proved or stated (we believe): Lurie (2009), Higher Topos Theory.
See more: lurie-htt p.92 -/
theorem exists_straightening_leftFibrations :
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
  sorry

end InfinityFoundations
