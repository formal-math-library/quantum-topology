/-
Integrals over the manifold of functions that depend smoothly on parameters.
-/
import Canon.Lemmas.Analysis.JetBoundedForm
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Density
import Canon.Lemmas.FieldTheory.BV.Fubini

/-!
# Integrals depending on parameters

The integral against a smooth positive density of a smooth function of parameters and a point,
zero outside a compact set of points, depends smoothly on the parameters.

## Main results

* `BVTheory.contDiff_integral_of_eq_zero`
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **The integral of a smooth family with uniformly compact support is smooth.** -/
theorem contDiff_integral_of_eq_zero (hμ : IsSmoothPositiveDensity n μ) {m : ℕ} {C : Set M}
    (hC : IsCompact C) {h : EuclideanSpace ℝ (Fin m) → M → ℝ}
    (hh : ContMDiff ((𝓡 m).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin m) × M => h q.1 q.2)
    (h0 : ∀ t x, x ∉ C → h t x = 0) : ContDiff ℝ ∞ fun t => ∫ x, h t x ∂μ := by
  have := hμ.isLocallyFiniteMeasure
  let ι : M → Fin 1 → M := fun x _ => x
  have hι : ContMDiff (𝓡 n) (powModel n 1) ∞ ι := contMDiff_pow_iff.2 fun _ => contMDiff_id
  choose e g χ he hg hχ hχ1 hinv using fun z => exists_pow_coordinates n (M := M) (k := 1) z
  choose b hb hbc hb1 using fun z : Fin 1 → M =>
    (exists_pow_bump (n := n) isOpen_univ (mem_univ z)).imp fun b hb =>
      show _ ∧ _ ∧ _ from ⟨hb.1, hb.2.1, hb.2.2.2⟩
  obtain ⟨P, ψ, -, hψ, O, -, hCO, hsum⟩ := exists_cutoffs (hC.image hι.continuous)
    (fun z => χ z * b z) (fun z _ => (hχ z).mul (hb z)) fun z _ => by
      filter_upwards [hχ1 z, hb1 z] with y h1 h2
      simp [h1, h2]
  have hψc : ∀ z ∈ P, IsCompact (tsupport (ψ z)) := fun z hz =>
    (hbc z).of_isClosed_subset (isClosed_tsupport _)
      ((hψ z hz).2.1.trans tsupport_mul_subset_right)
  have hψg : ∀ z ∈ P, ∀ x, ψ z (ι x) ≠ 0 → g z (e z (ι x)) 0 = x := fun z hz x hx =>
    congrFun (hinv z (ι x)
      (((hψ z hz).2.1.trans tsupport_mul_subset_left) (subset_tsupport _ hx))) 0
  have hc : ∀ z ∈ P, HasCompactSupport fun x => ψ z (ι x) := fun z hz =>
    HasCompactSupport.intro ((hψc z hz).image (continuous_apply 0)) fun x hx =>
      image_eq_zero_of_notMem_tsupport fun hm => hx ⟨_, hm, rfl⟩
  have hfib : ∀ t, Continuous (h t) := fun t =>
    (hh.comp (contMDiff_const.prodMk contMDiff_id)).continuous
  have hterm : ∀ z ∈ P, ∀ t, Integrable (fun x => ψ z (ι x) * h t x) μ := fun z hz t =>
    (((hψ z hz).1.comp hι).continuous.mul (hfib t)).integrable_of_hasCompactSupport
      (hc z hz).mul_right
  have e' : ∀ t, ∫ x, h t x ∂μ = ∑ z ∈ P, ∫ x, ψ z (ι x) * h t (g z (e z (ι x)) 0) ∂μ := fun t => by
    rw [Finset.sum_congr rfl fun z hz => integral_congr_ae (g := fun x => ψ z (ι x) * h t x)
      (.of_forall fun x => by
        by_cases hx : ψ z (ι x) = 0
        · simp [hx]
        · simp [hψg z hz x hx]), ← integral_finsetSum _ fun z hz => hterm z hz t]
    refine integral_congr_ae (.of_forall fun x => ?_)
    show h t x = ∑ z ∈ P, ψ z (ι x) * h t x
    by_cases hx : x ∈ C
    · rw [← Finset.sum_mul, hsum (ι x) (hCO ⟨x, hx, rfl⟩), one_mul]
    · simp [h0 t x hx]
  simp only [e']
  refine ContDiff.sum fun z hz => ?_
  have hgs : ∀ u : (Fin 1 → EuclideanSpace ℝ (Fin n)) → ℝ, ContDiff ℝ ∞ u →
      Integrable (fun x => ψ z (ι x) * u (e z (ι x))) μ := fun u hu =>
    (((hψ z hz).1.comp hι).continuous.mul (hu.continuous.comp
      ((he z).comp hι).continuous)).integrable_of_hasCompactSupport (hc z hz).mul_right
  refine JetBoundedForm.contDiff_apply_family
    (H := fun u : (Fin 1 → EuclideanSpace ℝ (Fin n)) → ℝ => ∫ x, ψ z (ι x) * u (e z (ι x)) ∂μ)
    (N := 0) ((hψc z hz).image (he z).continuous)
    (integral_nonneg (μ := μ) fun x => abs_nonneg (ψ z (ι x))) (fun u v hu hv => ?_)
    (fun a u _ => by simp [mul_left_comm, integral_const_mul]) (fun u hu c hc0 hb => ?_)
    (S := fun q : EuclideanSpace ℝ (Fin m) × (Fin 1 → EuclideanSpace ℝ (Fin n)) =>
      h q.1 (g z q.2 0))
    (contMDiff_iff_contDiff.1 (hh.comp (contDiff_fst.contMDiff.prodMk
      (((contMDiff_pow_apply 0).comp (hg z)).comp contDiff_snd.contMDiff))))
  · simp only [Pi.add_apply, mul_add]
    exact integral_add (hgs u hu) (hgs v hv)
  · rw [← Real.norm_eq_abs, ← integral_mul_const]
    refine norm_integral_le_of_norm_le
      ((((hψ z hz).1.comp hι).continuous.abs.integrable_of_hasCompactSupport
        (hc z hz).abs).mul_const c) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hx : ψ z (ι x) = 0
    · simp [hx]
    · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      simpa using hb 0 le_rfl _ ⟨ι x, subset_tsupport _ hx, rfl⟩

end BVTheory
