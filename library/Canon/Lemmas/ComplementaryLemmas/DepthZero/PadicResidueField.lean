/-
The residue field of the p-adic numbers.
-/
import Canon.NumberTheory.Padics.LocalField
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The residue field of the `p`-adic numbers

## Main results

* `ComplementaryLemmas.DepthZero.card_padicResidueField`: it has `p` elements.
-/

open ValuativeRel

namespace ComplementaryLemmas.DepthZero

variable (p : ℕ) [Fact p.Prime]

/-- The ring of integers of `ℚ_[p]`, as a local field, is the ring of `p`-adic integers. -/
def padicIntegersEquiv : 𝒪[ℚ_[p]] ≃+* ℤ_[p] where
  toFun x := ⟨x, (Padic.valuation_le_one_iff _).1 x.2⟩
  invFun x := ⟨x, (Padic.valuation_le_one_iff _).2 x.2⟩
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem card_padicResidueField : Nat.card 𝓀[ℚ_[p]] = p :=
  (Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv (padicIntegersEquiv p)).trans
    PadicInt.residueField).toEquiv).trans (Nat.card_zmod p)

end ComplementaryLemmas.DepthZero
