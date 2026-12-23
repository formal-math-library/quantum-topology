/-
Clean discs in the symmetric product near a given point of the surface.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.LocalPoly
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Clean discs are graphs near the given point

Where a clean disc in the symmetric product of a surface meets the given point of the surface, its
curve is a graph: the parameter is a holomorphic function of the point.

## Main result

* `FloerAnalysis.GenericCurves.IsCleanAt.exists_graph`
-/

open Filter Metric Set Topology HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}

/-- **Clean curves are graphs** over the surface near the given point. -/
theorem IsCleanAt.exists_graph {z : S} {v : ℂ → SymmetricProductSpace S d} {ζ₀ : ℂ}
    (h : IsCleanAt z v ζ₀) (hv : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) ω v ζ₀) (hz : z ∈ points (v ζ₀))
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hzφ : z ∈ φ.source) : ∃ f : ℂ → ℂ, f (φ z) = ζ₀ ∧ ContDiffAt ℂ ω f (φ z) ∧
      ∀ᶠ x in 𝓝 (ζ₀, z), x.2 ∈ points (v x.1) ↔ f (φ x.2) = x.1 := by
  obtain ⟨ψ, hψ, c, r, hc, hzψ, hzr, hs, F, hF, -, hF₀⟩ := h z hz
  have hzc : ψ z ∈ ball c r := by rwa [mem_ball, dist_eq_norm]
  have hψφ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun w => ψ (φ.symm w)) (φ z) :=
    ContMDiffAt.comp (φ z) (g := ψ) (f := φ.symm)
      (by rw [φ.left_inv hzφ]; exact contMDiffAt_of_mem_maximalAtlas hψ hzψ)
      (contMDiffAt_symm_of_mem_maximalAtlas hφ (φ.map_source hzφ))
  have hψ₀ : ψ (φ.symm (φ z)) = ψ z := by rw [φ.left_inv hzφ]
  -- the local polynomial in the coordinate `φ`
  let G (a : ℂ × ℂ) : ℂ := localPoly ψ c r (v a.2) (ψ (φ.symm a.1))
  have hG : ContDiffAt ℂ ω G (φ z, ζ₀) :=
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (φ z, ζ₀)
      (g := fun a : SymmetricProductSpace S d × ℂ => localPoly ψ c r a.1 a.2)
      (f := fun a : ℂ × ℂ => (v a.2, ψ (φ.symm a.1)))
      (by rw [hψ₀]; exact contMDiffAt_localPoly hψ hc hs (ψ z))
      ((hv.comp (φ z, ζ₀) contDiffAt_snd.contMDiffAt).prodMk
        (ContMDiffAt.comp (φ z, ζ₀) (g := fun w => ψ (φ.symm w)) (f := Prod.fst) hψφ
          contDiffAt_fst.contMDiffAt)))
  have hG₀ : G (φ z, ζ₀) = 0 := by
    simp only [G, hψ₀]
    exact (localPoly_eq_zero_iff hc hzc).2 (by rwa [ψ.left_inv hzψ])
  have hL : fderiv ℂ G (φ z, ζ₀) ∘L .inr ℂ ℂ ℂ = F ∘L .inl ℂ ℂ ℂ := by
    have h1 := (hG.differentiableAt (by simp)).hasFDerivAt.comp ζ₀
      (hasFDerivAt_prodMk_right (φ z) ζ₀)
    have h2 := HasFDerivAt.comp (f := fun ζ => (ζ, ψ z)) ζ₀ hF (hasFDerivAt_prodMk_left ζ₀ (ψ z))
    refine h1.unique (h2.congr_of_eventuallyEq (.of_forall fun ζ => ?_))
    simp [G, hψ₀]
  have hi : (fderiv ℂ G (φ z, ζ₀) ∘L .inr ℂ ℂ ℂ).IsInvertible := by
    rw [hL]
    refine .of_inverse (g := (F (1, 0))⁻¹ • .id ℂ ℂ) ?_ ?_ <;> ext <;> simp [(hF₀ rfl).1]
  refine ⟨hG.implicitFunction (by simp) hi, hG.implicitFunction_apply_self (by simp) hi,
    hG.contDiffAt_implicitFunction (by simp) hi, ?_⟩
  have h1 : ContinuousAt (fun x : ℂ × S => (φ x.2, x.1)) (ζ₀, z) :=
    ((φ.continuousAt hzφ).comp continuousAt_snd).prodMk continuousAt_fst
  filter_upwards [h1.eventually (hG.eventually_apply_eq_iff_implicitFunction (by simp) hi),
    continuousAt_snd.eventually_mem (φ.open_source.mem_nhds hzφ),
    continuousAt_snd.eventually_mem (ψ.open_source.mem_nhds hzψ),
    ((ψ.continuousAt hzψ).comp continuousAt_snd).eventually_mem (isOpen_ball.mem_nhds hzc)]
    with x hx hxφ hxψ hxc
  rw [← hx, hG₀]
  simp only [G, φ.left_inv hxφ]
  exact (ψ.left_inv hxψ ▸ localPoly_eq_zero_iff hc hxc).symm

end FloerAnalysis.GenericCurves
