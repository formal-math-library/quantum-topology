/-
A plane curve whose tangent is not horizontal is a graph over the vertical axis.
-/
import Canon.Bordism.Higher.Submanifold
import Canon.Lemmas.Analysis.ImplicitSmooth
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Rows
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Plane curves with a tangent that is not horizontal

Near a point at which the height is a submersion on a smooth plane curve, the curve is the graph of
a smooth function over the vertical axis.
-/

open Set Filter HigherBord
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy

/-- Near a point with a tangent that is not horizontal a smooth curve in the plane is the graph of a
smooth function over the vertical axis. -/
theorem exists_contDiff_graph {M : Set ℂ} {p : ℂ} (h : IsSubmersiveOnAt 1 M Complex.imLm ⊤ p) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g p.im = p.re ∧ ∀ᶠ z in 𝓝 p, z ∈ M ↔ z.re = g z.im := by
  obtain ⟨hp, c, F, hc, ⟨hF, hsurj, U, hU, hpU, hMU⟩, -, hker⟩ := h
  obtain rfl : c = 1 := by
    rw [Complex.finrank_real_complex] at hc
    omega
  obtain ⟨e, he, hei⟩ := hker 1 Submodule.mem_top
  obtain ⟨v, hv⟩ := hsurj 1
  have hmem : ∀ z ∈ U, z ∈ M ↔ F z 0 = 0 := fun z hz => by
    have h1 : z ∈ M ∩ U ↔ z ∈ F ⁻¹' {0} ∩ U := by rw [hMU]
    simp only [mem_inter_iff, hz, and_true, mem_preimage, mem_singleton_iff] at h1
    rw [h1]
    exact ⟨fun h => by rw [h]; rfl, fun h => funext fun i => by rw [Subsingleton.elim i 0, h]; rfl⟩
  -- the derivative does not vanish on horizontal vectors
  have h1 : fderiv ℝ F p 1 ≠ 0 := by
    intro h1
    have hI : fderiv ℝ F p Complex.I = 0 := by
      have h2 : Complex.I = e - e.re • (1 : ℂ) := by
        have h3 : e.im = 1 := hei
        apply Complex.ext <;> simp [h3]
      rw [h2, map_sub, map_smul, he, h1, smul_zero, sub_zero]
    have h2 : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
    rw [h2, map_add, map_smul, map_smul, h1, hI, smul_zero, smul_zero, add_zero] at hv
    exact zero_ne_one (congrFun hv 0)
  let κ : ℝ × ℝ →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))
  have hκ : ∀ y x : ℝ, κ (y, x) = ⟨x, y⟩ := fun y x => rfl
  have hκp : κ (p.im, p.re) = p := rfl
  let G : ℝ × ℝ → ℝ := fun q => F (κ q) 0
  have hF0 : ContDiff ℝ ∞ fun z => F z 0 := (contDiff_pi.1 hF) 0
  have hG : ContDiff ℝ ∞ G := hF0.comp κ.contDiff
  have hd : deriv (fun x => G (p.im, x)) p.re ≠ 0 := by
    have h2 : HasFDerivAt F (fderiv ℝ F p) p := (hF.differentiable (by simp) p).hasFDerivAt
    have h3 : HasDerivAt (fun x : ℝ => κ (p.im, x)) 1 p.re := by
      have h4 := κ.hasFDerivAt.comp_hasDerivAt p.re
        ((hasDerivAt_const p.re p.im).prodMk (hasDerivAt_id p.re))
      exact h4
    have h5 : HasDerivAt (fun x : ℝ => F (κ (p.im, x))) (fderiv ℝ F p 1) p.re :=
      HasFDerivAt.comp_hasDerivAt (x := p.re) (l := F) (l' := fderiv ℝ F p)
        (by rw [hκp]; exact h2) h3
    have h6 : HasDerivAt (fun x => G (p.im, x)) (fderiv ℝ F p 1 0) p.re := (hasDerivAt_pi.1 h5) 0
    rw [h6.deriv]
    exact fun h7 => h1 (funext fun i => by rw [Subsingleton.elim i 0, h7]; rfl)
  obtain ⟨ψ, ε, δ, hε, hδ, -, hψ, hψ0, hsol⟩ := ParametricMorse.exists_contDiff_implicit hG
    (p₀ := p.im) (y₀ := p.re) ((hmem p hpU).1 hp) hd one_pos
  refine ⟨ψ, hψ, hψ0, ?_⟩
  have him : ∀ᶠ z in 𝓝 p, dist z.im p.im < ε :=
    Complex.continuous_im.continuousAt.eventually (Metric.ball_mem_nhds _ hε)
  have hre : ∀ᶠ z in 𝓝 p, dist z.re p.re < δ :=
    Complex.continuous_re.continuousAt.eventually (Metric.ball_mem_nhds _ hδ)
  filter_upwards [hU.mem_nhds hpU, him, hre] with z hz him hre
  obtain ⟨-, h0, huniq⟩ := hsol z.im him
  rw [hmem z hz]
  constructor
  · exact fun h => huniq z.re hre h
  · intro h
    rw [← h] at h0
    exact h0

end ComparisonTheorems.AnnularIsotopy
