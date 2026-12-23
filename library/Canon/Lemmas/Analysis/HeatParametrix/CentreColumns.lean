/-
The parametrix of a family of operators as a family of kernels, one at each centre.
-/
import Canon.Lemmas.Analysis.HeatParametrix.PointKernel
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Kernels at the centres

From a jet with uniform remainders and leading symbols over a compact space of centres one gets,
for every centre, a kernel with support in the ball that solves the heat equation of the operator
at that centre up to a power of the time, starts at the delta function, has size `t ^ (-d / 2)`,
and whose quadratic expressions killing total degree three are bounded uniformly in the centre
and have the limit given by the symbols.
-/

open Finset MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace HeatParametrix

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Kernels `P` with time derivatives `Q`, one at each centre, supported in the ball of radius
`r`, that solve the heat equation of the operators `a`, `b`, `c` at the centres up to
`C * t ^ (k / 2)` and start at the delta function. -/
structure IsKernelFamily (r : ℝ) (a : (Fin d → ℝ) → Fin d → Fin d → C(X, A))
    (b : (Fin d → ℝ) → Fin d → C(X, A)) (c : (Fin d → ℝ) → C(X, A))
    (P Q : X → ℝ → (Fin d → ℝ) → A) (C : ℝ) (k : ℕ) : Prop where
  /-- The kernels are smooth. -/
  contDiff : ∀ x t, ContDiff ℝ ∞ (P x t)
  /-- The derivatives are smooth. -/
  contDiff_deriv : ∀ x t, ContDiff ℝ ∞ (Q x t)
  /-- The kernels live in the ball. -/
  eq_zero : ∀ x t z, z ∉ Metric.closedBall (0 : Fin d → ℝ) r → P x t z = 0 ∧ Q x t z = 0
  /-- The constant is not negative. -/
  nonneg : 0 ≤ C
  /-- The residual is small. -/
  norm_residual_le : ∀ x, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ z,
    ‖Q x t z + opApply (fun i j => a z i j x) (fun i => b z i x) (c z x) (P x t) z‖
      ≤ C * Real.sqrt t ^ k
  /-- The size of the kernels. -/
  norm_le : ∀ x, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ z, ‖P x t z‖ ≤ C * (Real.sqrt t ^ d)⁻¹
  /-- Pairings with functions continuous on the ball are differentiable in time. -/
  hasDerivAt : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : A →L[ℝ] F →L[ℝ] ℝ)
    (g : (Fin d → ℝ) → F), ContinuousOn g (Metric.closedBall 0 r) → ∀ x, ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s => ∫ z, L (P x s z) (g z)) (∫ z, L (Q x t z) (g z)) t
  /-- The kernels start at the delta function. -/
  tendsto : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : A →L[ℝ] F →L[ℝ] ℝ)
    (g : (Fin d → ℝ) → F), ContinuousOn g (Metric.closedBall 0 r) → ∀ x,
      Tendsto (fun s => ∫ z, L (P x s z) (g z)) (𝓝[>] 0) (𝓝 (L 1 (g 0)))

/-- **Kernels at all centres from a jet.** -/
theorem exists_isKernelFamily {r : ℝ} (hr : 0 < r)
    {a : (Fin d → ℝ) → Fin d → Fin d → C(X, A)} {b : (Fin d → ℝ) → Fin d → C(X, A)}
    {c : (Fin d → ℝ) → C(X, A)} {J : Jet C(X, A) d} {N : ℕ} (hN : d + 1 ≤ N) (hN4 : 4 ≤ N)
    (hJ : HasExpansion J N r a b c) {G : ℕ → Submodule ℝ A} {E : C(X, A)}
    {B Qs : Fin d → Fin d → C(X, A)} (hS : J.HasSymbols (fun k => pointwise (G k)) E B Qs)
    (L : A →L[ℝ] A →L[ℝ] ℝ)
    (hL : ∀ i j : ℕ, i + j ≤ 3 → ∀ u ∈ G i, ∀ v ∈ G j, L u v = 0) :
    ∃ (P Q : X → ℝ → (Fin d → ℝ) → A) (C : ℝ), IsKernelFamily r a b c P Q C (N - 1 - d) ∧
      (∀ M' : ℝ, ∃ K, ∀ x (ρ : (Fin d → ℝ) → ℝ), StronglyMeasurable ρ → (∀ z, |ρ z| ≤ M') →
        ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          |Real.sqrt t ^ ((d : ℤ) - 4) * ∫ z, ρ z * L (P x t z) (P x t z)| ≤ K) ∧
      ∀ x (ρ : (Fin d → ℝ) → ℝ), StronglyMeasurable ρ → ∀ M', (∀ z, |ρ z| ≤ M') →
        ContinuousAt ρ 0 → ρ 0 = 1 →
        Tendsto (fun t => Real.sqrt t ^ ((d : ℤ) - 4) * ∫ z, ρ z * L (P x t z) (P x t z))
          (𝓝[>] 0) (𝓝 ((Real.sqrt (8 * Real.pi))⁻¹ ^ d *
            (L 1 ((2⁻¹ : ℝ) • (E x * E x) - (2 / 3 : ℝ) • ∑ i, Qs i i x)
              + L ((2⁻¹ : ℝ) • (E x * E x) - (2 / 3 : ℝ) • ∑ i, Qs i i x) 1
              + L (E x) (E x)))) := by
  let f : ContDiffBump (0 : Fin d → ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  set χ : (Fin d → ℝ) → ℝ := fun z => f z
  have hχ : ContDiff ℝ ∞ χ := f.contDiff
  have hsupp : tsupport χ ⊆ Metric.closedBall 0 r := f.tsupport_eq.subset
  have hone : ∀ z, ‖z‖ < r / 2 → χ z = 1 := fun z hz => f.one_of_mem_closedBall
    (mem_closedBall_zero_iff.2 hz.le)
  have hχM : ∀ z, |χ z| ≤ 1 := fun z => abs_le.2 ⟨by linarith [f.nonneg (x := z)], f.le_one⟩
  have hχ0 : χ 0 = 1 := hone 0 (by simpa using half_pos hr)
  obtain ⟨Cr, hCr, hres⟩ :=
    hJ.exists_norm_residual_le (by omega) hχ hsupp (half_pos hr) hone
  obtain ⟨Cb, hCb, hbd⟩ := Jet.exists_norm_approx_le (A := C(X, A)) J N hχM
  have hev : ∀ x : X, ContDiff ℝ ∞ (ContinuousMap.evalCLM ℝ x : C(X, A) →L[ℝ] A) := fun x =>
    ContinuousLinearMap.contDiff _
  have hsqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t => Real.sqrt_pos.2⟩
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨fun x t z => Jet.approx (A := C(X, A)) J N χ (Real.sqrt t) z x,
    fun x t z => (χ z • Jet.timeDeriv (A := C(X, A)) J N (Real.sqrt t) z) x, max Cr Cb,
    { contDiff := fun x t => (hev x).comp (Jet.contDiff_approx (A := C(X, A)) J N hχ _)
      contDiff_deriv := fun x t => (hev x).comp (hχ.smul
        ((ContDiff.sum fun j _ => contDiff_term (A := C(X, A)) _ _ _ _).const_smul _))
      eq_zero := fun x t z hz => ?_
      nonneg := hCr.trans (le_max_left _ _)
      norm_residual_le := fun x t ht z => ?_
      norm_le := fun x t ht z => ?_
      hasDerivAt := fun L' g hg x t ht =>
        (J.hasDerivAt_integral_approx_apply N hχ.continuous hr hsupp L' hg x ht).2
      tendsto := fun L' g hg x =>
        J.tendsto_integral_approx_apply N hχ.continuous hχM hχ0 hr hsupp L' hg x },
    fun M' => ?_, fun x ρ hρ M' hρM hρ0 hρ1 => ?_⟩
  · have h0 : χ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hsupp hm)
    simp [Jet.approx, h0]
  · rw [J.timeDeriv_apply_eq N hχ a b c, sub_add_cancel]
    refine (ContinuousMap.norm_coe_le_norm _ _).trans
      ((hres _ (Real.sqrt_pos.2 ht.1) (Real.sqrt_le_one.2 ht.2) z).trans ?_)
    rw [show (N : ℤ) - 1 - d = ((N - 1 - d : ℕ) : ℤ) by omega, zpow_natCast]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · refine (ContinuousMap.norm_coe_le_norm _ _).trans
      ((hbd _ (Real.sqrt_pos.2 ht.1) (Real.sqrt_le_one.2 ht.2) z).trans ?_)
    rw [zpow_neg, zpow_natCast]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · obtain ⟨K, hK⟩ := hS.toIsFiltered.exists_norm_integral_approx_approx_apply_le N hχ.continuous
      hχM M' L hL
    exact ⟨K, fun x ρ hρ hρM t ht =>
      hK x ρ hρ hρM _ (Real.sqrt_pos.2 ht.1) (Real.sqrt_le_one.2 ht.2)⟩
  · exact (hS.tendsto_integral_approx_approx_apply hN4 hχ.continuous hχM hχ0 hρ hρM hρ0 hρ1 L hL
      x).comp hsqrt

end HeatParametrix
