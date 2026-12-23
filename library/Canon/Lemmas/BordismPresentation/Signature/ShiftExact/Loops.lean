/-
Shifts at the ends of the surfaces of sentences.
-/
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.Vertical

/-!
# Shifts at the ends of surfaces

A loop at an end of a 1-cell shifts its identity at the circles of that end.  The loops realise
the shifts when every integer function of the circles of a word is taken at the two ends of the
sentences by one loop of the word.

## Main definitions

* `BordismPresentation.Signature.inPoint`, `BordismPresentation.Signature.outPoint`: the points
  of a surface over its two ends.
* `BordismPresentation.Signature.RealisesLoops π L`.
-/

open scoped CategoryTheory.Prod
open CategoryTheory Bicategory Set

noncomputable section

universe w v u₁ u

namespace BordismPresentation.Signature

open BordismB BordismB.CSig Planar

variable {A A' : Obj}

/-- The point of the surface over the point `q` of its incoming end. -/
def inPoint (f : Hom A A') (q : A.manifold.carrier) : f.bordism.carrier :=
  f.bordism.inCollar (Manifold.halfLineMk 0, q)

/-- The point of the surface over the point `q` of its outgoing end. -/
def outPoint (f : Hom A A') (q : A'.manifold.carrier) : f.bordism.carrier :=
  f.bordism.outCollar (Manifold.halfLineMk 0, q)

theorem continuous_inPoint (f : Hom A A') : Continuous (inPoint f) :=
  f.bordism.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp (Continuous.prodMk_right _)

theorem continuous_outPoint (f : Hom A A') : Continuous (outPoint f) :=
  f.bordism.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp (Continuous.prodMk_right _)

variable {P : SymmetricMonoidalPresentation.{u}}
  {B : Bordism.ComponentwiseSignatureBordismBicategory} {ψ : P.Model B.toSymMonBicat}
  {N : SymMonBicat.{w, v, u₁}} {φ : P.Model N}

/-- Every function of the circles of a word is the shift of one loop of the word, at the incoming
end of every sentence from the word and at the outgoing end of every sentence to it. -/
def RealisesLoops (π : ModelComparison φ ψ)
    (L : ∀ x : P.gen₀, Set (𝟙 (φ.obj x) ⟶ 𝟙 (φ.obj x))) : Prop :=
  ∀ ⦃b : FreeMonoidalCategory P.gen₀⦄
    (u : ConnectedComponents (B.obj (ψ.word b)).manifold.carrier →₀ ℤ),
    ∃ z ∈ wordShifts φ L b,
      (∀ ⦃a : FreeMonoidalCategory P.gen₀⦄ (g : BinarySentence P.gen₁ a b),
        IsSeamShift (B.hom₂ (π.map (outLoop (φ.sentence g) z)))
          (pushComponents (continuous_outPoint (B.hom (ψ.sentence g))) u)) ∧
      ∀ ⦃c : FreeMonoidalCategory P.gen₀⦄ (f : BinarySentence P.gen₁ b c),
        IsSeamShift (B.hom₂ (π.map (inLoop z (φ.sentence f))))
          (pushComponents (continuous_inPoint (B.hom (ψ.sentence f))) u)

end BordismPresentation.Signature
