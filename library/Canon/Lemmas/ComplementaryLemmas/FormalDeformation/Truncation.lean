import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# The truncations of a local ring

The quotient of a local ring by a power of its maximal ideal is a local ring whose maximal ideal is
nilpotent; in particular it is complete.
-/

open IsLocalRing

namespace ComplementaryLemmas

/-- A module is complete for a nilpotent ideal. -/
theorem isAdicComplete_of_pow_eq_bot {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {I : Ideal R} {N : ℕ} (hI : I ^ N = ⊥) : IsAdicComplete I M where
  haus' x hx := by
    have := hx N
    rwa [hI, Submodule.bot_smul, SModEq.bot] at this
  prec' f hf := by
    refine ⟨f N, fun n ↦ ?_⟩
    obtain h | h := le_total n N
    · exact hf h
    · have := hf h
      rw [hI, Submodule.bot_smul, SModEq.bot] at this
      rw [this]

variable (E : Type*) [CommRing E] [IsLocalRing E] (s : ℕ)

/-- The quotient of a local ring by a positive power of its maximal ideal is not zero. -/
theorem nontrivial_truncation : Nontrivial (E ⧸ maximalIdeal E ^ (s + 1)) :=
  Ideal.Quotient.nontrivial_iff.2 fun h ↦ (maximalIdeal.isMaximal E).ne_top
    (top_le_iff.1 (h ▸ Ideal.pow_le_self s.succ_ne_zero))

/-- The quotient of a local ring by a positive power of its maximal ideal is local. -/
theorem isLocalRing_truncation : IsLocalRing (E ⧸ maximalIdeal E ^ (s + 1)) :=
  haveI := nontrivial_truncation E s
  .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

/-- The maximal ideal of the quotient by `m ^ (s + 1)` has power `s + 1` equal to zero. -/
theorem maximalIdeal_truncation_pow [IsLocalRing (E ⧸ maximalIdeal E ^ (s + 1))] :
    maximalIdeal (E ⧸ maximalIdeal E ^ (s + 1)) ^ (s + 1) = ⊥ := by
  rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk (maximalIdeal E ^ (s + 1)))
    Ideal.Quotient.mk_surjective, ← Ideal.map_pow, Ideal.map_quotient_self]

end ComplementaryLemmas
