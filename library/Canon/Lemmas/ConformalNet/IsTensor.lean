/-
The four actions of a tensor product of sectors.
-/
import Canon.Lemmas.ConformalNet.Dual.SectorTensor

/-!
# The actions of a tensor product of sectors

A tensor product of sectors is acted on through its factors by the white and the black intervals
and by those around either defect point. Here the four actions are written with the homomorphisms
of the algebras as functions, one by one.

## Main results

* `ConformalNet.Sector.IsTensor.white`, `ConformalNet.Sector.IsTensor.black`,
  `ConformalNet.Sector.IsTensor.upper`, `ConformalNet.Sector.IsTensor.lower`: the actions.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet.Sector

attribute [local instance] instHomCoe instElementsCoe instElementsRepCoe

variable {A A' B B' P Q : Net} {τ : Net.TensorProduct A A' P} {σ : Net.TensorProduct B B' Q}
  {D E : BicolouredNet A B} {D' E' : BicolouredNet A' B'} {F G : BicolouredNet P Q}
  {φ : BicolouredNet.TensorProduct τ σ D D' F} {ψ : BicolouredNet.TensorProduct τ σ E E' G}
  {H : Sector D E} {K : Sector D' E'} {L : Sector F G}
  {U : L.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space}

variable (hU : IsTensor φ ψ H K L U)

include hU

/-- A white interval acts through either factor. -/
theorem IsTensor.white (J h z v) : (∀ x, τ.iso J z = leftFactor _ x →
      U (L.white J h z v) = leftAmp (H.white J h x) (U v)) ∧
    ∀ y, τ.iso J z = rightFactor _ y → U (L.white J h z v) = rightAmp (K.white J h y) (U v) :=
  (isTensor_iff.1 hU).1 J h z v

/-- A black interval acts through either factor. -/
theorem IsTensor.black (J h z v) : (∀ x, σ.iso J z = leftFactor _ x →
      U (L.black J h z v) = leftAmp (H.black J h x) (U v)) ∧
    ∀ y, σ.iso J z = rightFactor _ y → U (L.black J h z v) = rightAmp (K.black J h y) (U v) :=
  (isTensor_iff.1 hU).2.1 J h z v

/-- An interval around the upper defect point acts through either factor. -/
theorem IsTensor.upper (I h z v) : (∀ x, φ.iso I z = leftFactor _ x →
      U (L.upper I h z v) = leftAmp (H.upper I h x) (U v)) ∧
    ∀ y, φ.iso I z = rightFactor _ y → U (L.upper I h z v) = rightAmp (K.upper I h y) (U v) :=
  (isTensor_iff.1 hU).2.2.1 I h z v

/-- An interval around the lower defect point acts through either factor. -/
theorem IsTensor.lower (I h z v) : (∀ x, ψ.iso I z = leftFactor _ x →
      U (L.lower I h z v) = leftAmp (H.lower I h x) (U v)) ∧
    ∀ y, ψ.iso I z = rightFactor _ y → U (L.lower I h z v) = rightAmp (K.lower I h y) (U v) :=
  (isTensor_iff.1 hU).2.2.2 I h z v

end ConformalNet.Sector

end
