/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.Cyclotomic

/-!
# Complex conjugation of the maximal cyclotomic subfield

## Main results

* `eq_cyclotomicConj_iff`: it is the only automorphism that inverts the roots of unity.
-/

/-- **`cyclotomicConj` is the only automorphism of the maximal cyclotomic subfield which inverts
every root of unity**, over a field of characteristic zero. -/
theorem eq_cyclotomicConj_iff {k : Type*} [Field k] [CharZero k]
    {σ : maxCyclotomic k ≃+* maxCyclotomic k} :
    σ = cyclotomicConj k ↔
      ∀ ζ : maxCyclotomic k, (∃ n : ℕ, n ≠ 0 ∧ ζ ^ n = 1) → σ ζ = ζ⁻¹ := by
  refine ⟨?_, fun h => RingEquiv.toRingHom_injective (RootsOfUnityClosure.ringHom_ext ?_)⟩
  · rintro rfl ζ ⟨n, hn, hζ⟩
    exact cyclotomicConj.apply_eq_inv hn hζ
  · rintro ζ ⟨n, hn, hζ⟩
    have hζ' : ζ ^ n = 1 := Subtype.ext hζ
    exact (h ζ ⟨n, hn, hζ'⟩).trans (cyclotomicConj.apply_eq_inv hn hζ').symm
