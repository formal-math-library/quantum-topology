import Canon.RingTheory.FormalGroup.FormalAModule.CartierRing
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section

namespace HT.Witnesses.RingTheory.FormalGroup.FormalAModule.CartierRing

/-- The residue field of `ℤ₂` is finite, being `𝔽₂` (`PadicInt.residueField`). -/
instance finiteResidueFieldPadicTwo : Finite (IsLocalRing.ResidueField ℤ_[2]) :=
  Finite.of_equiv _ PadicInt.residueField.symm.toEquiv

/-- `q = #𝔽₂ = 2` for `A = ℤ₂`. -/
theorem card_residueField_padicTwo : Nat.card (IsLocalRing.ResidueField ℤ_[2]) = 2 := by
  rw [Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod]

/-- The operator `[π] = [2] : γ ↦ [2]_F(γ)` of `Cart_{ℤ₂}(ℤ₂)`, `K = ℚ₂`, index sets in `Type`:
the image of the uniformiser `2` under `ℤ₂ → W^{ℤ₂}_{2,∞}(ℤ₂) ↪ Cart_{ℤ₂}(ℤ₂)`.
See more: Hazewinkel, Formal Groups and Applications, (26.3.1)-(26.3.2).
Catalogue: ht-def-the-ring-cart-a-b-for-formal-a-modules. -/
def cartierRingPadicTwo :
    FormalAModuleCat.CartierRing.{0, 0, 0, 0} ℤ_[2] ℚ_[2] ℤ_[2] :=
  FormalAModuleCat.CartierRing.scalar (2 : ℤ_[2])

end HT.Witnesses.RingTheory.FormalGroup.FormalAModule.CartierRing
