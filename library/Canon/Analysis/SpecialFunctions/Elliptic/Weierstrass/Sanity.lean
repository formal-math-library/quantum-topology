import Canon.Analysis.SpecialFunctions.Elliptic.Weierstrass

open Filter Asymptotics
open scoped Topology UpperHalfPlane

noncomputable section

namespace PeriodPair.Sanity

/-- Near `z = 0`, `℘(z; Λ) = z⁻² + O(z²)`. The
normalisation `- 1 / λ²` in each summand kills the constant term, and the symmetry `λ ↔ -λ` of `Λ`
kills the linear term. -/
theorem weierstrassP_sub_inv_sq_isBigO (L : PeriodPair) :
    (fun z : ℂ => L.weierstrassP z - 1 / z ^ 2) =O[𝓝 0] fun z => z ^ 2 := by
  have h := (L.hasFPowerSeriesAt_weierstrassPExcept 0).isBigO_sub_partialSum_pow 2
  have hG3 : L.G 3 = 0 := L.G_eq_zero_of_odd 3 (by decide)
  have hp : ∀ y : ℂ, (FormalMultilinearSeries.ofScalars (𝕜 := ℂ) ℂ fun i : ℕ =>
      if i = 0 then L.weierstrassPExcept 0 0 else (i + 1) * L.sumInvPow 0 (i + 2)).partialSum 2 y
        = 0 := by
    intro y
    simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, hG3]
  have hn : (fun y : ℂ => ‖y‖ ^ 2) = fun y => ‖y ^ 2‖ := by
    ext y
    simp [norm_pow]
  simp only [zero_add, hp, sub_zero, hn, isBigO_norm_right] at h
  have he : (fun z : ℂ => L.weierstrassP z - 1 / z ^ 2) = L.weierstrassPExcept 0 := by
    ext z
    have := L.weierstrassPExcept_def 0 z
    simp only [ZeroMemClass.coe_zero, sub_zero] at this
    rw [this]
    simp [sub_eq_add_neg]
  rw [he]
  exact h

/-- `Λ(i) = ℤ + ℤ i` is stable under multiplication by `i`: the Gaussian integers act on it
(complex multiplication by `ℤ[i]`). This fails for `ℤ τ + ℤ · 2` or `ℤ τ` in place of
`Λ(τ) = ℤ τ + ℤ`. -/
theorem I_mul_mem_lattice_periodPair_I {z : ℂ}
    (hz : z ∈ (UpperHalfPlane.periodPair UpperHalfPlane.I).lattice) :
    Complex.I * z ∈ (UpperHalfPlane.periodPair UpperHalfPlane.I).lattice := by
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp hz
  refine mem_lattice.mpr ⟨n, -m, ?_⟩
  simp only [UpperHalfPlane.periodPair, UpperHalfPlane.coe_I, Int.cast_neg]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- `Λ(τ)` contains `1` and `τ` but not `1 / 2`: it is the lattice `ℤ · 1 + ℤ · τ`, not a
sublattice of index `2` and not a lattice that contains it with index `2`. -/
theorem one_mem_tau_mem_half_notMem (τ : ℍ) :
    (1 : ℂ) ∈ (UpperHalfPlane.periodPair τ).lattice ∧
      (τ : ℂ) ∈ (UpperHalfPlane.periodPair τ).lattice ∧
      (1 / 2 : ℂ) ∉ (UpperHalfPlane.periodPair τ).lattice :=
  ⟨(UpperHalfPlane.periodPair τ).ω₂_mem_lattice, (UpperHalfPlane.periodPair τ).ω₁_mem_lattice,
    by simpa [UpperHalfPlane.periodPair] using
      (UpperHalfPlane.periodPair τ).ω₂_div_two_notMem_lattice⟩

end PeriodPair.Sanity
