import Canon.Lemmas.ConformalNet.Decomposition
import Canon.Lemmas.ConformalNet.Duality.Centre

/-!
# The irreducible summands of a fully dualizable net

A conformal net whose evaluation defect has an adjoint with dualizable unit is the sum of
finitely many irreducible conformal summands, and none of them is killed on the counit sector.

## Main results

* `ConformalNet.Net.IsEvaluation.exists_centralFamily`: the decomposition.
* `ConformalNet.BicolouredNet.Adjunction.counit_left_preimage_ne_zero`: the summands live on the
counit.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

/-- A conformal net with an evaluation defect adjoint with dualizable unit is the sum of finitely
many nonzero irreducible summands. -/
theorem Net.IsEvaluation.exists_centralFamily {A T : Net} {τ : TensorProduct A A.reverse T}
    {r : BicolouredNet T Net.trivial} (hA : A.IsConformal) (he : A.IsEvaluation τ r)
        (hr : r.IsDefect)
    {r' : BicolouredNet Net.trivial T} (a : BicolouredNet.Adjunction r r')
        (ha : a.unit.IsDualizable) :
    ∃ (n : ℕ) (P : Fin n → Net.CentralFamily A), (∀ i, (P i).summand.IsIrreducible) ∧
      (∀ i I, (P i).proj I ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ I, (P i).proj I * (P j).proj I = 0) ∧ ∀ I, ∑ i, (P i).proj I = 1 := by
  have := ha.finiteDimensional_rightCommutant
  have := he.finiteDimensional_centreAlgebra hr a
  exact hA.exists_centralFamily BiInterval.standard.rightPart.mirrorWhite.oriented

/-- A nonzero central element of an algebra identified with that of a defect on the white half
continued is central there and is not killed by the counit sector. -/
theorem BicolouredNet.Adjunction.counit_left_preimage_ne_zero {T : Net}
    {F : BicolouredNet T Net.trivial}
    {G : BicolouredNet Net.trivial T} (a : BicolouredNet.Adjunction F G) (hF : F.IsDefect)
    {N : VonNeumannAlgCat.{0}}
    (f : NormalStarAlgHom (F.alg BiInterval.standard.leftPart).alg N.alg)
    (hf : Function.Bijective f.toStarAlgHom) {p : N.Elements} (hp : ∀ y, Commute p y)
    (hp0 : p ≠ 0) {x : (F.alg BiInterval.standard.leftPart).Elements} (hx : f x = p) :
    (∀ y, Commute x y) ∧
      a.counit.toBimodule.left (a.fusionFG.left BiInterval.standard x) ≠ 0 := by
  have hc : ∀ y, Commute x y := fun y => hf.1 <| by
    rw [map_mul, map_mul, hx]
    exact (hp _).eq
  refine ⟨hc, fun h => hp0 ?_⟩
  rw [← hx, a.counit_left_ne_zero hF hc h]
  exact map_zero f.toStarAlgHom

end ConformalNet
