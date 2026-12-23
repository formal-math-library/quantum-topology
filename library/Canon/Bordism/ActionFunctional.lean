/-
Action functionals on the fields of bordisms: functions that add at a gluing and by which the
measures on the fields have their densities.
-/
import Canon.Bordism.PushPull
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Measure.Complex
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# Action functionals

Let `F` be a local system of fields: at the gluing of two bordisms `X` and `X'` the fields on the
glued bordism are the fibre product of the fields on `X` and on `X'` over those on the common
end, with the restrictions `r` and `r'` as projections.  An action functional gives every bordism
`X` a complex function `S_X` of its fields.  It comes with a measure `μref X` on the fields of
`X`, with respect to which the measure `μ X` of the theory has the density `e^{-S_X}`, and it is
additive: `S (X' ∘ X) Φ = S X (r Φ) + S X' (r' Φ)` for every field `Φ` on the glued bordism.

The functions and measures live on the isomorphism classes of fields, as in
`Unoriented.BordismB.IsPushPull`: a function of the fields takes one value on two fields joined
by a symmetry.

## Main definitions

* `Unoriented.BordismB.IsActionFunctional F μ μref S`: the functions `S` are an action functional
  for the measures `μ`, with the reference measures `μref`.
-/

universe v u

open CategoryTheory MeasureTheory Opposite

noncomputable section

namespace Unoriented

namespace BordismB

variable {m : ℕ}

/-- The functions `S X`, one on the fields of every bordism `X`, are an **action functional** of
the local system of fields `F`, postulated with the reference measures `μref X`: the measure
`μ X` on the fields of `X` is `e^{-S X}` times `μref X`, that is, it gives a measurable set the
integral of `e^{-S X}` over it; and at every gluing the action of a field is the sum of the
actions of its restrictions to the two pieces.

See more: fht-consistent-orientation-moduli p.4
See more: freed-remarks-chern-simons p.9
See more: freed-remarks-chern-simons p.8
See more: fht-consistent-orientation-moduli p.4
See more: freed-remarks-chern-simons p.9
Convention: actions and measures live on isomorphism classes of fields; the measures `μ X` are complex, hence finite, so `e^{-S X}` is required to be integrable for `μref X`; that the fields on a glued bordism are the fibre product is a law. -/
structure IsActionFunctional (F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u})
    [∀ A : Restriction m, MeasurableSpace (FieldClass F A)]
    (μ : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁),
      ComplexMeasure (FieldClass F X.toRestriction))
    (μref : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁),
      Measure (FieldClass F X.toRestriction))
    (S : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁),
      FieldClass F X.toRestriction → ℂ) : Prop where
  /-- The fields are local: those on a glued bordism are the fibre product of those on the
  pieces. -/
  isFibreProductOfFields : ∀ ⦃Y₀ Y₁ Y₂ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁)
    (X' : BordismB Y₁ Y₂), IsFibreProductOfFields F X X'
  /-- The weight `e^{-S X}` is integrable for the reference measure. -/
  integrable : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁),
    Integrable (fun Φ => Complex.exp (-S X Φ)) (μref X)
  /-- The measure of the theory factors through the action. -/
  factor : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁),
    μ X = (μref X).withDensityᵥ fun Φ => Complex.exp (-S X Φ)
  /-- The action adds at every gluing. -/
  map_glue : ∀ ⦃Y₀ Y₁ Y₂ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂)
    (Φ : FieldClass F (glue X X').toRestriction),
    S (glue X X') Φ = S X (FieldClass.restrict F (glueLeftHom X X') Φ) +
      S X' (FieldClass.restrict F (glueRightHom X X') Φ)

end BordismB

end Unoriented
