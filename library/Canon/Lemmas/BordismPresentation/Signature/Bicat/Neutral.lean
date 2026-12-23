/-
Gluing a good piece of weight zero transports the weights.
-/
import Canon.Lemmas.BordismPresentation.Signature.Bicat.LawsUnit
import Canon.Lemmas.BordismPresentation.Signature.Model.GoodWeights
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.CompanionNeutral

/-!
# Neutral pieces of stacked and horizontal gluings

Along an end at which a representative is good, and beside an identity of a product 1-morphism,
weights add; so the inclusion of the other piece transports them when that representative has
weight zero.

## Main results

* `BordismPresentation.Signature.IsStackedGluing.transports_left`,
  `BordismPresentation.Signature.IsStackedGluing.transports_right`.
* `BordismPresentation.Signature.isNeutral`.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace BordismB BordismB.CSig

noncomputable section

namespace BordismPresentation.Signature

variable {A B : Obj} {f g h : CSig.Hom A B} {x : TwoHom f g} {y : TwoHom g h} {z : TwoHom f h}
  {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
  {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}

/-- Stacking a piece of weight zero which is good at its source transports the weights of the
first piece. -/
theorem IsStackedGluing.transports_left (hz : IsStackedGluing x y z j₁ j₂ i₁ i₂)
    (hy : IsSourceGood y) (hy₀ : y.bounding.HasZeroSignature) : Transports x z j₁ i₁ := by
  obtain ⟨-, -, hP, -, -, he, -⟩ := hz
  refine transports_of_add hP.1.1 hP.1.2 he hy₀ fun U hU U₁ U₂ h₁ h₂ s t u hs ht hu => ?_
  obtain rfl : U₁ = ⟨i₁ ⁻¹' U, U.2.preimage hP.1.1⟩ := Opens.ext (Set.ext h₁)
  obtain rfl : U₂ = ⟨i₂ ⁻¹' U, U.2.preimage hP.1.2⟩ := Opens.ext (Set.ext h₂)
  exact z.bounding.isSignature_restrictOpens_unique U hU hu
    (isSignature_add_of_isSourceGood hy hP U hU hs ht)

/-- Stacking onto a piece of weight zero which is good at its target transports the weights of
the second piece. -/
theorem IsStackedGluing.transports_right (hz : IsStackedGluing x y z j₁ j₂ i₁ i₂)
    (hx : IsTargetGood x) (hx₀ : x.bounding.HasZeroSignature) : Transports y z j₂ i₂ := by
  obtain ⟨-, -, hP, -, -, -, he, -⟩ := hz
  refine transports_of_add hP.1.2 hP.1.1 he hx₀ fun U hU U₂ U₁ h₂ h₁ t s u ht hs hu => ?_
  obtain rfl : U₁ = ⟨i₁ ⁻¹' U, U.2.preimage hP.1.1⟩ := Opens.ext (Set.ext h₁)
  obtain rfl : U₂ = ⟨i₂ ⁻¹' U, U.2.preimage hP.1.2⟩ := Opens.ext (Set.ext h₂)
  rw [add_comm t s]
  exact z.bounding.isSignature_restrictOpens_unique U hU hu
    (isSignature_add_of_isTargetGood hx hP U hU hs ht)

/-- **Gluing good pieces of weight zero is neutral.** -/
theorem isNeutral : IsNeutral where
  stacked_left hz hy hy₀ := hz.transports_left hy hy₀
  stacked_right hz hx hx₀ := hz.transports_right hx hx₀
  horizontal_right hz he hψ hx₀ :=
    hz.transports_right_of_isProductOver he continuous_id surjective_id hψ hx₀
  horizontal_left hz he hψ hy₀ := hz.transports_left_of_isProductOver he hψ hy₀

end BordismPresentation.Signature
