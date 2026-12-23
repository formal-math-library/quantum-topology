/-
The series of a knot as an outright Borel resummation.
-/
import Canon.Lemmas.GukovManolescu.Antisymmetrization
import Canon.Lemmas.GukovManolescu.BorelExpansion

/-!
# The series of a knot as an outright Borel resummation

Gukov and Manolescu conjecture that the Borel resummation of the large colour expansion of a knot is
a series in `q` with integral coefficients.  This holds for a knot exactly when the claim of
`GukovManolescu.exists_series_hasExpExpansion` is true for it and its expansion has a Borel
resummation that is a series in `q` at all.

* `AdditionalLemmas.KnotSeries.exists_isBorelResummation_iff`: this equivalence.
-/

open GukovManolescu LaurentPolynomial
open scoped Topology

namespace AdditionalLemmas.KnotSeries

/-- **The conjecture with an outright Borel resummation.**  Let `Δ` be the Alexander polynomial of a
knot, `P` its sequence of Melvin–Morton–Rozansky polynomials and `a_m(h)`, `m ≥ 1` odd, the
coefficients of its large colour expansion.  There are series `f_m ∈ 2^{-c} q^d ℤ((q))` such that
`f_m / 2` is the Borel resummation of `a_m(h)` for every `m` if and only if every `a_m(h)` has a
Borel resummation that is a series in `q` and the claim of
`GukovManolescu.exists_series_hasExpExpansion`, which is repeated here, is true for the knot. -/
theorem exists_isBorelResummation_iff (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]) :
    (∃ (c : ℕ) (d : ℚ) (f : ℤ → HahnSeries ℚ ℚ), ∀ m : ℤ, Odd m → 0 < m →
      IsTwoPowerIntegral c d (f m) ∧
      IsBorelResummation (fun k => boundaryCoeff Δ P k m) (antisymmetrization f m)) ↔
    (∀ m : ℤ, Odd m → 0 < m →
      ∃ g : HahnSeries ℚ ℚ, IsBorelResummation (fun k => boundaryCoeff Δ P k m) g) ∧
    ∃ (c : ℕ) (d : ℚ) (f : ℤ → HahnSeries ℚ ℚ), ∀ m : ℤ, Odd m → 0 < m →
      IsTwoPowerIntegral c d (f m) ∧ ConvergesInUnitDisc (f m) ∧
      HasExpExpansion (antisymmetrization f m) (fun k => boundaryCoeff Δ P k m) ∧
      ∀ g : HahnSeries ℚ ℚ, ConvergesInUnitDisc g →
        (∀ᶠ h : ℝ in 𝓝[<] 0, ∃ s₁ s₂ : ℂ,
          (PowerSeries.mk fun k => (boundaryCoeff Δ P k m : ℂ)).HasUpperLateralBorelSum h s₁ ∧
          (PowerSeries.mk fun k => (boundaryCoeff Δ P k m : ℂ)).HasLowerLateralBorelSum h s₂ ∧
          (evalExp g h : ℂ) = (s₁ + s₂) / 2) →
        antisymmetrization f m = g := by
  constructor
  · rintro ⟨c, d, f, hf⟩
    refine ⟨fun m hm hm0 => ⟨_, (hf m hm hm0).2⟩, c, d, f, fun m hm hm0 => ?_⟩
    obtain ⟨hc, hb⟩ := hf m hm hm0
    refine ⟨hc, ?_, hb.hasExpExpansion, fun g hg hgs => hb.eq ⟨hg, hgs⟩⟩
    have h := (hb.smul 2).1
    rwa [antisymmetrization_eq_ite, if_pos hm, if_pos hm0, smul_smul,
      mul_one_div_cancel two_ne_zero, one_smul] at h
  · rintro ⟨hg, c, d, f, hf⟩
    refine ⟨c, d, f, fun m hm hm0 => ⟨(hf m hm hm0).1, ?_⟩⟩
    obtain ⟨g, hg⟩ := hg m hm hm0
    rwa [(hf m hm hm0).2.2.2 g hg.1 hg.2]

end AdditionalLemmas.KnotSeries
