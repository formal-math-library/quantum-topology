/-
The extension of an oscillating density to functions that do not decay.
-/
import Canon.Lemmas.Analysis.DampedIntegral
import Canon.Lemmas.Analysis.OscillatoryIntegral.BoundedContinuity
import Canon.Lemmas.Analysis.OscillatoryIntegral.Limit

/-!
# Extension of oscillating densities

A smooth density on a vector space that oscillates along a subspace and decays in some of the other
directions extends from integrable functions to smooth functions that decay in the remaining
directions only.  The extension is linear, and continuous for pointwise convergence of functions
whose derivatives have common bounds.

## Main results

* `OscillatoryIntegral.exists_extension`
-/

open Module MeasureTheory Filter Topology Complex
open scoped ContDiff

namespace OscillatoryIntegral

/-- An iterated integral that depends linearly on a function extends to a linear functional on all
functions. -/
theorem exists_linearMap_eq_integral_integral {α β V : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ρ : Measure β} [SFinite ρ]
    (K : (V → ℂ) →ₗ[ℂ] α → β → ℂ) :
    ∃ T : (V → ℂ) →ₗ[ℂ] ℂ, ∀ ψ, (∀ᵐ n ∂μ, Integrable (K ψ n) ρ) →
      Integrable (fun n => ∫ q, K ψ n q ∂ρ) μ → T ψ = ∫ n, ∫ q, K ψ n q ∂ρ ∂μ := by
  have hadd : ∀ ψ χ, (∀ᵐ n ∂μ, Integrable (K ψ n) ρ) → (∀ᵐ n ∂μ, Integrable (K χ n) ρ) →
      (fun n => ∫ q, K (ψ + χ) n q ∂ρ) =ᵐ[μ] fun n => ∫ q, K ψ n q ∂ρ + ∫ q, K χ n q ∂ρ :=
    fun ψ χ h h' => by
      filter_upwards [h, h'] with n hn hn'
      rw [map_add]
      exact integral_add hn hn'
  have hsmul : ∀ (z : ℂ) ψ n, ∫ q, K (z • ψ) n q ∂ρ = z * ∫ q, K ψ n q ∂ρ := fun z ψ n => by
    rw [map_smul]
    exact integral_const_mul z _
  let D : Submodule ℂ (V → ℂ) :=
    { carrier := {ψ | (∀ᵐ n ∂μ, Integrable (K ψ n) ρ) ∧ Integrable (fun n => ∫ q, K ψ n q ∂ρ) μ}
      zero_mem' := by simp
      add_mem' := fun {ψ χ} h h' => ⟨by
        filter_upwards [h.1, h'.1] with n hn hn'
        rw [map_add]
        exact hn.add hn', (h.2.add h'.2).congr (hadd ψ χ h.1 h'.1).symm⟩
      smul_mem' := fun z ψ h => ⟨h.1.mono fun n hn => by
        rw [map_smul]
        exact hn.const_mul z, by simpa only [hsmul] using h.2.const_mul z⟩ }
  let T₀ : D →ₗ[ℂ] ℂ :=
    { toFun := fun ψ => ∫ n, ∫ q, K ψ n q ∂ρ ∂μ
      map_add' := fun ψ χ => by
        rw [← integral_add ψ.2.2 χ.2.2]
        exact integral_congr_ae (hadd ψ χ ψ.2.1 χ.2.1)
      map_smul' := fun z ψ => by
        simp only [Submodule.coe_smul, hsmul, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
  obtain ⟨T, hT⟩ := T₀.exists_extend
  exact ⟨T, fun ψ h h' => LinearMap.congr_fun hT ⟨ψ, h, h'⟩⟩

variable {V U W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [MeasurableSpace V] [BorelSpace V] (ν : Measure V) [ν.IsAddHaarMeasure]

/-- **Extension of an oscillating density.**  The density `F` gains the phase `β n v` from a
translation by `n ∈ N`, where the form `β` vanishes on `N` and embeds it into the dual space, and
decays, with its derivatives, in the directions that `S` sees.  It extends to smooth functions that
decay in the directions that `L` sees, if `N` is the common kernel of `S` and `L`. -/
theorem exists_extension {N : Submodule ℝ V} {β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (h0 : ∀ n ∈ N, ∀ n' ∈ N, β n n' = 0) (hβ : ∀ n ∈ N, β n = 0 → n = 0) {F : V → ℂ}
    (hFN : ∀ v, ∀ n ∈ N, F (v + n) = F v * cexp ((β n v : ℝ) * I)) {w : V → ℝ} {a : ℕ → ℕ}
    (hF : HasUniformDecay w a fun _ : Unit => F) (S : V →L[ℝ] W) (hw : ∀ v, 1 + ‖S v‖ ≤ w v)
    (L : V →L[ℝ] U) (hLN : ∀ n ∈ N, L n = 0) (hSL : ∀ v, S v = 0 → L v = 0 → v ∈ N) :
    ∃ T : (V → ℂ) →ₗ[ℂ] ℂ,
      (∀ ψ : V → ℂ, Integrable (fun v => F v * ψ v) ν → T ψ = ∫ v, F v * ψ v ∂ν) ∧
      IsBoundedlyContinuous L T := by
  obtain ⟨k, R, Θ, hN, hN', hβΘ⟩ := DampedIntegral.exists_frequency_coordinates N β h0 hβ
  obtain ⟨c, -, hc, hci⟩ := DampedIntegral.exists_integral_eq_coordinates ν Θ
  set ρ := (volume : Measure (Fin k → ℝ)).prod (Measure.addHaar : Measure R)
  let A : (Fin k → ℝ) × R →L[ℝ] V := Θ.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)
  let K : (V → ℂ) →ₗ[ℂ] (Fin k → ℝ) → (Fin k → ℝ) × R → ℂ :=
    { toFun := fun ψ n q => cexp ((∑ i, n i * q.1 i : ℝ) * I) * (F (A q) * ψ (A q + Θ (n, 0)))
      map_add' := fun ψ χ => funext fun n => funext fun q => by simp only [Pi.add_apply]; ring
      map_smul' := fun z ψ => funext fun n => funext fun q => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hK : ∀ ψ, (fun p => F (Θ p) * ψ (Θ p)) = fun p => K ψ p.1 p.2 := fun ψ => funext fun p => by
    have hA : Θ p = A p.2 + Θ (p.1, 0) := by
      change _ = Θ (0, p.2) + _
      rw [← map_add]
      simp
    change _ = cexp ((∑ i, p.1 i * p.2.1 i : ℝ) * I) * (F (A p.2) * ψ (A p.2 + Θ (p.1, 0)))
    rw [hA, hFN _ _ (hN _), show β (Θ (p.1, 0)) (A p.2) = ∑ i, p.1 i * p.2.1 i from hβΘ p.1 p.2]
    ring
  obtain ⟨T, hT⟩ := exists_linearMap_eq_integral_integral (μ := volume) (ρ := ρ) K
  have key : ∀ (ψ : ℕ → V → ℂ) (ψ₀ : V → ℂ), (∀ j, ContDiff ℝ ∞ (ψ j)) →
      (∀ k p : ℕ, ∃ C : ℝ, ∀ j v, ‖L v‖ ^ k * ‖iteratedFDeriv ℝ p (ψ j) v‖ ≤ C) →
      (∀ v, Tendsto (fun j => ψ j v) atTop (𝓝 (ψ₀ v))) →
      T ψ₀ = ∫ n, ∫ q, K ψ₀ n q ∂ρ ∧
        Tendsto (fun j => ∫ n, ∫ q, K (ψ j) n q ∂ρ) atTop (𝓝 (∫ n, ∫ q, K ψ₀ n q ∂ρ)) := by
    intro ψ ψ₀ hψ hb hlim
    obtain ⟨h1, h2, h3⟩ := tendsto_integral_integral ρ
      (fun j => ((hF.contDiff ()).continuous.comp (by fun_prop)).mul
        ((hψ j).continuous.comp (by fun_prop)))
      (fun j n => ((hF.contDiff ()).comp A.contDiff).mul
        ((hψ j).comp (A.contDiff.add contDiff_const)))
      (exists_bound_mul_translate hF S hw L hψ hb (c := fun n : Fin k → ℝ => Θ (n, 0))
        (fun n => hLN _ (hN n)) A fun q h h' => hN' q (hSL _ h h'))
      fun n q => (hlim (A q + Θ (n, 0))).const_mul _
    exact ⟨hT _ (Eventually.of_forall h1) h2, h3⟩
  refine ⟨(c : ℂ) • T, fun ψ hψ => ?_, fun ψ ψ₀ hψ hb hlim => ?_⟩
  · have h := hci _ hψ
    rw [hK] at h
    rw [hc, hK, integral_prod _ h, LinearMap.smul_apply, hT ψ h.prod_right_ae h.integral_prod_left,
      smul_eq_mul]
  · have h : ∀ j, T (ψ j) = ∫ n, ∫ q, K (ψ j) n q ∂ρ := fun j =>
      (key (fun _ => ψ j) (ψ j) (fun _ => hψ j) (fun k p => (hb k p).imp fun C hC _ => hC j)
        fun v => tendsto_const_nhds).1
    obtain ⟨h1, h2⟩ := key ψ ψ₀ hψ hb hlim
    simp only [LinearMap.smul_apply, h, h1]
    exact h2.const_smul _

end OscillatoryIntegral
