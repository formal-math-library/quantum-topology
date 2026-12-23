/-
The circles around the tunnels.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TunnelSurface
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The circles around the tunnels

The circle at a given height on the side of a tunnel is a smoothly embedded circle of the manifold
and lies on the surface of the tube with tunnels, off the boundary torus.

## Main results

* `FloerAnalysis.Surgery.isSmoothEmbedding_sideCircle`.
* `FloerAnalysis.Surgery.sideCircle_mem_frontier`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling

noncomputable section

namespace FloerAnalysis.Surgery

/-- A circle on the side of the tunnel model is smoothly embedded. -/
theorem isSmoothEmbedding_sidePoint {z : ℝ} (hz : |z| ≤ 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (sidePoint z) := by
  have hr : √(sideSq z) ≠ 0 := Real.sqrt_ne_zero'.2 (sideSq_pos hz)
  set γ : ℝ → E3 := fun θ =>
    WithLp.toLp 2 ![√(sideSq z) * Real.cos θ, √(sideSq z) * Real.sin θ, z] with hγ
  have hper : Periodic γ (2 * π) := fun θ => by simp [hγ]
  have hγs : ContDiff ℝ ∞ γ := by
    rw [contDiff_piLp]
    intro k
    fin_cases k
    · simpa [hγ] using (contDiff_const (c := √(sideSq z))).mul Real.contDiff_cos
    · simpa [hγ] using (contDiff_const (c := √(sideSq z))).mul Real.contDiff_sin
    · simpa [hγ] using contDiff_const
  have heq : sidePoint z = Manifold.circleDescent γ := by
    funext u
    have h1 : Real.cos (Complex.arg u) = (u : ℂ).re := by
      rw [Complex.cos_arg (Circle.coe_ne_zero u), Circle.norm_coe, div_one]
    have h2 : Real.sin (Complex.arg u) = (u : ℂ).im := by
      rw [Complex.sin_arg, Circle.norm_coe, div_one]
    simp [Manifold.circleDescent, sidePoint, hγ, h1, h2]
  rw [heq]
  refine Manifold.isSmoothEmbedding_circleDescent (by simp) hγs.contMDiff hper (fun θ h0 => ?_)
    fun a b hab => ?_
  · rw [mfderiv_eq_fderiv] at h0
    have hd : deriv γ θ = 0 := by
      rw [← fderiv_apply_one_eq_deriv]
      exact DFunLike.congr_fun h0 (1 : ℝ)
    have hdk : ∀ k, HasDerivAt (fun x => γ x k) 0 θ := fun k => by
      have h := (hγs.differentiable (by simp) θ).hasDerivAt
      rw [hd] at h
      simpa [comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt θ h
    have h0' : HasDerivAt (fun x => γ x 0) (√(sideSq z) * -Real.sin θ) θ := by
      simpa [hγ] using (Real.hasDerivAt_cos θ).const_mul (√(sideSq z))
    have h1' : HasDerivAt (fun x => γ x 1) (√(sideSq z) * Real.cos θ) θ := by
      simpa [hγ] using (Real.hasDerivAt_sin θ).const_mul (√(sideSq z))
    have hs : Real.sin θ = 0 := by simpa [hr] using h0'.unique (hdk 0)
    have hc : Real.cos θ = 0 := by simpa [hr] using h1'.unique (hdk 1)
    have := Real.sin_sq_add_cos_sq θ
    rw [hs, hc] at this
    norm_num at this
  · have h1 : sidePoint z (Circle.exp a) = sidePoint z (Circle.exp b) := by
      rw [heq, Manifold.circleDescent_exp hper, Manifold.circleDescent_exp hper, hab]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (sidePoint_injective hz h1).2
    exact ⟨m, by linarith⟩

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y]
  {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K} {φ : Fin t → E3 → Y}
  (hφ : IsTunnelCharts T.closedTube φ)

include hφ

/-- The circles around the tunnels are smoothly embedded. -/
theorem isSmoothEmbedding_sideCircle [IsManifold (𝓡 3) ∞ Y] (i : Fin t) {z : ℝ} (hz : |z| ≤ 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ fun u => φ i (sidePoint z u) := by
  obtain ⟨h1, h2, h3⟩ :=
    (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 (isSmoothEmbedding_sidePoint hz)
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨(hφ.1 i).1.contMDiff.comp h1, (hφ.1 i).2.comp h2, fun u => ?_⟩
  rw [show (fun v => φ i (sidePoint z v)) = φ i ∘ sidePoint z from rfl,
    mfderiv_comp u ((hφ.1 i).1.mdifferentiable (by simp) _) (h1.mdifferentiable (by simp) _)]
  refine Injective.comp (g := mfderiv (𝓡 3) (𝓡 3) (φ i) (sidePoint z u)) ?_ (h3 u)
  rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe ((hφ.1 i).1 _) (by simp)]
  exact (((hφ.1 i).1 _).mfderivToContinuousLinearEquiv (by simp)).injective

/-- The circles around the tunnels lie on the surface. -/
theorem sideCircle_mem_frontier (i : Fin t) {z : ℝ} (hz : |z| < 1) (u : Circle) :
    φ i (sidePoint z u) ∈ frontier (tunnelBody T φ) := by
  rw [frontier_tunnelBody hφ, tunnelSide_eq]
  exact Or.inr (mem_iUnion.2 ⟨i, _, ⟨(z, u), ⟨abs_lt.1 hz, mem_univ _⟩, rfl⟩, rfl⟩)

omit [T2Space Y] in
/-- The circles around the tunnels miss the boundary torus. -/
theorem sideCircle_notMem_boundaryTorus (i : Fin t) {z : ℝ} (hz : |z| < 1) (u : Circle) :
    φ i (sidePoint z u) ∉ T.boundaryTorus 0 := fun h => by
  have h' : sidePoint z u ∈ {q : E3 | |q 2| = 1} := preimage_boundaryTorus hφ i ▸ h
  rw [mem_ofPred_eq, sidePoint_two] at h'
  exact hz.ne h'

end FloerAnalysis.Surgery
