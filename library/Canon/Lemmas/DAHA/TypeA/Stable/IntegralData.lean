/-
The Macdonald data from the stable integral forms.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Knop
import Canon.Lemmas.DAHA.TypeA.Stable.MacdonaldFamily

/-!
# Integral Macdonald data

The stable integral forms give the data of the Macdonald polynomials with their coefficients in
`ℤ[q⁻¹, t]` over `boxNorm`, `q = r²`, `t = v²`.

## Main results

* `DAHA.TypeA.exists_integral_macdonaldData`: the data with integral forms and values at `t^(-ρ)`.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {r v : Kˣ}

/-- Stable Macdonald polynomials whose multiples by `boxNorm` are stable over `ℤ[q⁻¹, t]`. -/
theorem exists_integral_macdonaldData (hgen : IndependentParameters (r ^ 2) v) :
    ∃ D : MacdonaldData r v,
      (∀ ν, ∃ J, IsStable (Subring.closure {(((r ^ 2)⁻¹ : Kˣ) : K), (v : K) ^ 2}) v
          (ν.colLen 0) 0 J ∧
        ∀ n, ν.colLen 0 ≤ n + 1 → boxNorm (r ^ 2) v ν • D.poly ν n = J n) ∧
      ∀ ν, D.value ⊥ ν = Polynomial.C (boxNorm (r ^ 2) v ν)⁻¹ * boxValue (r ^ 2) v ν := by
  choose J hJ h using exists_integralForm (c := r)
    (A := Subring.closure {(((r ^ 2)⁻¹ : Kˣ) : K), (v : K) ^ 2}) hgen (sq r).symm
    (Subring.subset_closure (by simp)) (Subring.subset_closure (by simp))
  have htop : ∀ μ, IsStable ⊤ v (μ.colLen 0) 0 (J μ) := fun μ =>
    let ⟨ψ, hψ, hJψ⟩ := hJ μ
    ⟨ψ, stableFamilies_mono le_top v le_rfl hψ, hJψ⟩
  obtain ⟨D, hD, hval⟩ := exists_macdonaldData hgen J htop (fun μ n hn => (h μ n hn).1)
    (fun μ n hn => (h μ n hn).2.1) (fun μ n hn => (h μ n hn).2.2.1)
    (fun μ n hn => (h μ n hn).2.2.2.1) (fun μ n hn => (h μ n hn).2.2.2.2.1)
    (fun μ n hn => (h μ n hn).2.2.2.2.2)
  exact ⟨D, fun ν => ⟨J ν, hJ ν, fun n hn => hD ν n hn⟩, hval⟩

end DAHA.TypeA
