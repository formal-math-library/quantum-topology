import Canon.RingTheory.FormalGroup.FormalAModule.CartierTheory

noncomputable section

open MvPowerSeries

namespace HT.Witnesses.RingTheory.FormalGroup.FormalAModule.CartierTheory

/-- An integral form of a series over `ℚ[ι]` from coefficientwise integrality. -/
theorem exists_integral_of_coeff {ι σ : Type*} (u : MvPowerSeries σ (MvPolynomial ι ℚ))
    (h : ∀ n, coeff n u ∈ (MvPolynomial.map (algebraMap ℤ ℚ)).range) :
    ∃ w : MvPowerSeries σ (MvPolynomial ι ℤ), map (MvPolynomial.map (algebraMap ℤ ℚ)) w = u :=
  ⟨fun n ↦ (h n).choose, by ext n : 1; exact (h n).choose_spec⟩

end HT.Witnesses.RingTheory.FormalGroup.FormalAModule.CartierTheory
