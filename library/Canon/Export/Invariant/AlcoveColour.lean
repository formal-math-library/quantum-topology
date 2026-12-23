/-
The colour of a level and colours that allow handle slides over their components.
-/
import Canon.QuantumInvariant.WRT
import Canon.RootSystem.LevelWeights
import Canon.RootSystem.QuantumDimension

/-!
# The colour of the alcove of a level and invariance under slides

## Main definitions

* `Export.alcoveColour C k`: the colour `∑ dim_q V_λ • V_λ` over the dominant weights of level at
  most `k`, with coefficients rational functions of `v ^ (1 / D)`.
* `Export.IsSlideColour C ζ Ω`: evaluated at `ζ`, the coloured invariant of a framed link does not
  change when a component is slid over a component coloured by `Ω`, the other components carrying
  any modules `V_λ`.
-/

open scoped Manifold ContDiff
open QuantumGroup QuantumInvariant WRT.Lie

noncomputable section

namespace Export

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

open Classical in
/-- The colour `Ω = ∑ dim_q V_λ • V_λ` of the simple Lie algebra with Cartan datum `C` at the level
`k`: a dominant weight `λ` of level at most `k` has as coefficient its quantum dimension, a
rational function of `v`, written in the variable `X = v ^ (1 / D)` by `v ↦ X ^ D`, with `D` the
determinant of the Cartan matrix; the other weights have the coefficient `0`.

See more: standard textbooks
Convention: a colour is the function of its coefficients, as in `WRT.Lie.IsStrongKirbyColor`; the coefficients are rational functions, to be evaluated at the root of the level; the weights of level at most `k` are those of the fundamental alcove at the shifted level `k + h∨`. -/
def alcoveColour (k : ℕ) (μ : I → ℤ) : RatFunc ℂ :=
  if μ ∈ C.levelWeights k then
    RatFunc.eval (algebraMap ℚ (RatFunc ℂ)) ((ratParam ^ C.index : (RatFunc ℂ)ˣ) : RatFunc ℂ)
      (C.quantumDimension μ)
  else 0

/-- The colour `Ω` allows handle slides at `v ^ (1 / D) = ζ`: whenever a framed link `L'` arises
from `L` by sliding the component `i` over a component `j` coloured by `Ω`, the new component
being oriented as the component `i` and keeping its colour, and every component other than `j`
carries some module `V_λ` of dominant highest weight, the coloured invariants of `L` and `L'`,
evaluated at `ζ`, are equal.  They are computed in any sum of highest weight modules that contains
the modules concerned.  As the invariant is linear in each colour, the other components may then
carry any colours.

See more: standard textbooks
Convention: links are closures of braid words with the blackboard framing, and the invariant is `WRT.Lie.colouredValue`, computed over rational functions and then evaluated at `ζ`. -/
def IsSlideColour (ζ : ℂ) (Ω : (I → ℤ) → RatFunc ℂ) : Prop :=
  ∀ (N : ℕ)
    (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ))
    (col : Fin N → I → ℤ) (w₀ : List I),
    IsLinkValue.IsHighestWeightSum C ratParam ρ col → C.IsLongestWord w₀ →
    Function.support Ω ⊆ Set.range col →
      ∀ (n n' m m' : ℕ) (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
        (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m')
        (e : Fin m → ReshetikhinTuraev.Component w)
        (e' : Fin m' → ReshetikhinTuraev.Component w'),
        Braid.IsFramedClosure w L e → Braid.IsFramedClosure w' L' e' →
          ∀ (f : Fin m ≃ Fin m') (i j : Fin m) (κ : Fin m → I → ℤ),
            Kirby.IsHandleSlideAt f i j L L' →
            Kirby.Codirected (L'.toLink.component (f i)) (L.toLink.component i) →
            (∀ a, a ≠ j → κ a ∈ Set.range col) →
              colouredValue C ζ ρ col w₀ w e
                  (fun a => if a = j then Ω else Pi.single (κ a) 1) =
                colouredValue C ζ ρ col w₀ w' e'
                  (fun b => if f.symm b = j then Ω else Pi.single (κ (f.symm b)) 1)

end Export

end
