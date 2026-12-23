/-
The Gaussian average of a formal series is an asymptotic expansion.
-/
import Canon.Lemmas.FieldTheory.BVBFV.FormalIntegral.Asymptotics
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward

/-!
# The Gaussian average of a formal series as an asymptotic expansion

The coefficients of a formal series in the vertex variable may be the Taylor series of functions of
the coordinates on the lines.  Then each coefficient of its Gaussian average, a polynomial in `ħ`,
is the asymptotic expansion of the oscillatory integral of the function, divided by the Gaussian
integral.

## Main results

* `BVBFV.IsSeriesExpectation.isBigO_integral`: the average is the asymptotic expansion.
-/

open Module Matrix MeasureTheory Filter Topology Asymptotics
open Supplements.FibreIntegral
open scoped SchwartzMap

noncomputable section

namespace BVBFV

variable {m : ℕ} {deg : Fin m → ℤ} {W : GradedSpace.{0}}

/-- Contractions of a series of complex numbers. -/
theorem coeff_iterate_seriesContraction (q : Matrix (Fin m) (Fin m) ℝ)
    (f : ℕ → List (W.prod (lineSpace deg)).Point → ℂ) (K j : ℕ)
    (l : List (W.prod (lineSpace deg)).Point) :
    PowerSeries.coeff K ((seriesContraction deg q W)^[j]
      (fun l => PowerSeries.mk fun K => hbarMonomial (f K l) 0) l) =
        hbarMonomial ((wickContraction (R := ℂ) deg q W)^[j] (f K) l) 0 := by
  induction j generalizing l with
  | zero => exact PowerSeries.coeff_mk K fun K => hbarMonomial (f K l) 0
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', seriesContraction,
      wickContraction, hbarMonomial_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hbarMonomial_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Complex.coe_smul (q⁻¹ r s), smul_eq_mul, ← smul_hbarMonomial, ← ih, Complex.coe_smul]
    rfl

/-- The coefficients of the average of a series of complex numbers. -/
theorem IsSeriesExpectation.coeff_coeff {q : GL (Fin m) ℝ}
    {f : ℕ → List (W.prod (lineSpace deg)).Point → ℂ} {Ψ : List W.Point → StateRing}
    (h : IsSeriesExpectation deg q W
      (fun l => PowerSeries.mk fun K => hbarMonomial (f K l) 0) Ψ) (l : List W.Point) (K k : ℕ) :
    (PowerSeries.coeff K (Ψ l)).coeff (k : ℤ) = (expectationValue deg q W (f K) l).coeff k := by
  have hc (a b : ℂ) (j : ℕ) :
      (hbarMonomial a j * hbarMonomial b 0).coeff (k : ℤ) = if j = k then a * b else 0 := by
    rw [hbarMonomial_mul, add_zero, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp only [Nat.cast_inj]
  obtain ⟨h1, h2⟩ := h l K
  simp only [coeff_iterate_seriesContraction] at h1 h2
  rw [h2, expectationValue, PowerSeries.coeff_mk]
  refine ((AddMonoidHom.mk' (fun p : LaurentPolynomial ℂ => p.coeff (k : ℤ)) fun _ _ => rfl)
    |>.map_finsum (h1.subset fun j => right_ne_zero_of_mul)).trans ?_
  exact (finsum_congr fun j => hc _ _ j).trans
    ((finsum_eq_single _ k fun j hj => if_neg hj).trans (if_pos rfl))

/-- **The Gaussian average is the asymptotic expansion** of the normalised oscillatory integral:
when the order `K` in the vertex variable of a series is the Taylor series of a Schwartz function
`g K` of coordinates of even degree, the order `K` of its average is the expansion in `ħ` of the
integral of `g K` against `exp (i xᵀqx / 2ħ)`, divided by the Gaussian integral. -/
theorem IsSeriesExpectation.isBigO_integral (hdeg : ∀ r, Even (deg r)) {q : GL (Fin m) ℝ}
    (hq : (q : Matrix (Fin m) (Fin m) ℝ).IsSymm) {g : ℕ → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)}
    {Ψ : List W.Point → StateRing} (h : IsSeriesExpectation deg q W
      (fun l => PowerSeries.mk fun K => hbarMonomial (taylor (g K) l) 0) Ψ) (K n : ℕ) :
    (fun ħ : ℝ => (∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (Complex.I / (2 * ħ) *
        (x ⬝ᵥ (q : Matrix (Fin m) (Fin m) ℝ) *ᵥ x : ℝ)) * g K x) - gaussianIntegral deg q ħ *
          ∑ k ∈ Finset.range n, (ħ : ℂ) ^ k * (PowerSeries.coeff K (Ψ [])).coeff (k : ℤ))
      =O[𝓝[>] 0] fun ħ : ℝ => gaussianIntegral deg q ħ * (ħ : ℂ) ^ n := by
  simp only [h.coeff_coeff]
  exact isBigO_expectationValue hdeg q hq (g K) n

end BVBFV
