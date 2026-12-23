import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Algebra.Valued.ValuedField

namespace Aliases.RingB

open scoped NormedField Valued

/-- Let `K` be a complete nontrivially normed field with ultrametric norm, `R = 𝒪[K]` its ring of
integers and `℘` the maximal ideal of `R`. Then `R = {x ∈ K | ‖x‖ ≤ 1}`, `℘ = {x ∈ R | ‖x‖ < 1}`,
the residue map `R → IsLocalRing.ResidueField R` is onto with kernel `℘`, and there is a ring
isomorphism `R/℘ ≃ IsLocalRing.ResidueField R` sending the class of `x` to the residue of `x`:
the residue field of `K` is `f = R/℘`.
Catalogue: nt-def-residue-field. -/
theorem residueField_integer_agreement (K : Type*) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] :
    (∀ x : K, x ∈ 𝒪[K] ↔ ‖x‖ ≤ 1) ∧
      (∀ x : 𝒪[K], x ∈ IsLocalRing.maximalIdeal 𝒪[K] ↔ ‖(x : K)‖ < 1) ∧
      Function.Surjective (IsLocalRing.residue 𝒪[K]) ∧
      RingHom.ker (IsLocalRing.residue 𝒪[K]) = IsLocalRing.maximalIdeal 𝒪[K] ∧
      ∃ e : (𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K]) ≃+* IsLocalRing.ResidueField 𝒪[K],
        ∀ x : 𝒪[K], e (Ideal.Quotient.mk _ x) = IsLocalRing.residue 𝒪[K] x := by
  refine ⟨fun x => ?_, fun x => ?_, IsLocalRing.residue_surjective, IsLocalRing.ker_residue,
    ⟨(Ideal.quotEquivOfEq IsLocalRing.ker_residue.symm).trans
      (RingHom.quotientKerEquivOfSurjective IsLocalRing.residue_surjective), fun x => rfl⟩⟩
  · rw [Valuation.mem_integer_iff, ← NNReal.coe_le_coe]
    rfl
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one, ← NNReal.coe_lt_coe]
    rfl

/-- For a prime `p`, the ring of integers `𝒪[ℚ_[p]]` of the `p`-adic numbers has a residue field
with exactly `p` elements: `𝒪[ℚ_[p]]` is the closed unit ball, that is `ℤ_[p]`, whose residue
field is `ℤ/pℤ`.
Catalogue: nt-def-residue-field. -/
theorem residueField_integer_value (p : ℕ) [Fact p.Prime] :
    Nat.card (IsLocalRing.ResidueField 𝒪[ℚ_[p]]) = p := by
  have h : 𝒪[ℚ_[p]] = PadicInt.subring p := by
    ext x
    rw [PadicInt.mem_subring_iff]
    exact (residueField_integer_agreement ℚ_[p]).1 x
  let e : 𝒪[ℚ_[p]] ≃+* ℤ_[p] := RingEquiv.subringCongr h
  rw [Nat.card_congr (IsLocalRing.ResidueField.mapEquiv e).toEquiv,
    Nat.card_congr (PadicInt.residueField (p := p)).toEquiv, Nat.card_zmod]

end Aliases.RingB
