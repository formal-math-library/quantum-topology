/-
The evaluation and coevaluation defects on elements.
-/
import Canon.ConformalNet.Duality
import Canon.Lemmas.ConformalNet.ElementMap
import Canon.Lemmas.ConformalNet.OrientedTensor

/-!
# The evaluation and coevaluation defects on elements

The identifications that make a defect an evaluation or a coevaluation, as maps of elements.

## Main results

* `ConformalNet.Net.IsEvaluation.exists_elementMap`
* `ConformalNet.Net.IsCoevaluation.exists_elementMap`
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet.Net

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A T : Net}

/-- The identifications of an evaluation defect as maps of elements. -/
theorem IsEvaluation.exists_elementMap {τ : TensorProduct A A.reverse T}
    {r : BicolouredNet T trivial} (h : IsEvaluation τ r) :
    ∃ e : ∀ I : BiInterval,
        NormalStarAlgHom (r.alg I).alg ((BicolouredNet.identity A).alg I.mirrorWhite).alg,
      (∀ I, Function.Bijective (elementMap (e I))) ∧
      (∀ {I J : BiInterval} (f : BiInterval.Emb I J)
        (G : BiInterval.Emb I.mirrorWhite J.mirrorWhite), BiInterval.IsWhiteDouble f G →
          ∀ x, elementMap (e J) (r.map f x) =
            (BicolouredNet.identity A).map G (elementMap (e I) x)) ∧
      (∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I)
        (g' : BiInterval.WhiteEmb K I.mirrorWhite), (∀ u, (g'.toFun u : ℝ) = g.toFun u) →
          ∀ z x, elementMap (N := tensorAlg _ _) (τ.iso K) z = leftFactor _ x →
            elementMap (e I) (r.white g z) = (BicolouredNet.identity A).white g' x) ∧
      ∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I)
        (g' : BiInterval.BlackEmb K.reverse I.mirrorWhite),
        (∀ u : K.reverse.carrier,
          (g'.toFun u : ℝ) = -g.toFun ⟨-u, Interval.neg_mem_of_reverse u.2⟩) →
          ∀ z y, elementMap (N := tensorAlg _ _) (τ.iso K) z = rightFactor _ y →
            elementMap (e I) (r.white g z) = (BicolouredNet.identity A).black g' y :=
  h

/-- The identifications of a coevaluation defect as maps of elements. -/
theorem IsCoevaluation.exists_elementMap {τ : TensorProduct A.reverse A T}
    {s : BicolouredNet trivial T} (h : IsCoevaluation τ s) :
    ∃ e : ∀ I : BiInterval,
        NormalStarAlgHom (s.alg I).alg ((BicolouredNet.identity A).alg I.mirrorBlack).alg,
      (∀ I, Function.Bijective (elementMap (e I))) ∧
      (∀ {I J : BiInterval} (f : BiInterval.Emb I J)
        (G : BiInterval.Emb I.mirrorBlack J.mirrorBlack), BiInterval.IsBlackDouble f G →
          ∀ x, elementMap (e J) (s.map f x) =
            (BicolouredNet.identity A).map G (elementMap (e I) x)) ∧
      (∀ {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I)
        (g' : BiInterval.WhiteEmb K.reverse I.mirrorBlack),
        (∀ u : K.reverse.carrier,
          (g'.toFun u : ℝ) = -g.toFun ⟨-u, Interval.neg_mem_of_reverse u.2⟩) →
          ∀ z x, elementMap (N := tensorAlg _ _) (τ.iso K) z = leftFactor _ x →
            elementMap (e I) (s.black g z) = (BicolouredNet.identity A).white g' x) ∧
      ∀ {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I)
        (g' : BiInterval.BlackEmb K I.mirrorBlack), (∀ u, (g'.toFun u : ℝ) = g.toFun u) →
          ∀ z y, elementMap (N := tensorAlg _ _) (τ.iso K) z = rightFactor _ y →
            elementMap (e I) (s.black g z) = (BicolouredNet.identity A).black g' y :=
  h

end ConformalNet.Net
