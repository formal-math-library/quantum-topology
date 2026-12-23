import Canon.RingTheory.LaurentSeries.Twisted
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

open IsLocalRing

namespace HT.Witnesses.RingTheory.LaurentSeries.Twisted

section General

variable (p : ℕ) [hp : Fact p.Prime]

local notation "k" => AlgebraicClosure (ZMod p)
local notation "𝕎" => WittVector p

theorem maximalIdeal_wittVector_eq : maximalIdeal (𝕎 k) = Ideal.span {(p : 𝕎 k)} :=
  (WittVector.irreducible p).maximalIdeal_eq

/-- The residue field of `W(k)` is `k`. -/
noncomputable def residueFieldEquiv : ResidueField (𝕎 k) ≃+* k :=
  (Ideal.quotEquivOfEq (maximalIdeal_wittVector_eq p)).trans WittVector.quotientPEquiv

theorem standingHypotheses_wittVector :
    TwistedLaurentSeries.StandingHypotheses (𝕎 k) (WittVector.frobeniusEquiv p k) p
      (p : 𝕎 k) where
  isAdicComplete := by
    rw [maximalIdeal_wittVector_eq]
    infer_instance
  isAlgClosed := IsAlgClosed.of_ringEquiv k _ (residueFieldEquiv p).symm
  exists_charP := ⟨p, 1, hp.out, one_pos, (pow_one p).symm,
    charP_of_injective_ringHom (f := (residueFieldEquiv p).symm.toRingHom)
      (residueFieldEquiv p).symm.injective p⟩
  irreducible := WittVector.irreducible p
  frobenius_congr a := by
    rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero, WittVector.frobeniusEquiv_apply,
      WittVector.frobenius_eq_map_frobenius, ← WittVector.constantCoeff_apply,
      map_sub, map_pow, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
      WittVector.map_coeff, frobenius_def, sub_self]
  map_uniformizer := map_natCast _ p

end General

/-- Hazewinkel's standing hypotheses (28.4.1) realised by `A = W(𝔽̄₂)`, the Witt vectors of
the algebraic closure of `𝔽₂`, with `Φ` the Witt vector Frobenius, `q = 2` and uniformizer
`π = 2`.
See more: Hazewinkel, *Formal groups and applications*, §28.4, (28.4.1) The setting. -/
theorem witt2 :
    TwistedLaurentSeries.StandingHypotheses (WittVector 2 (AlgebraicClosure (ZMod 2)))
      (WittVector.frobeniusEquiv 2 (AlgebraicClosure (ZMod 2))) 2
      (2 : WittVector 2 (AlgebraicClosure (ZMod 2))) := by
  exact_mod_cast standingHypotheses_wittVector 2

end HT.Witnesses.RingTheory.LaurentSeries.Twisted

