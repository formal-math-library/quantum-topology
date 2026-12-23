/-
The coordinate of the point of a clean disc near the basepoint.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.LocalPoly
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Clean discs near the basepoint

Where the tuples of a disc in the symmetric product contain the basepoint and the disc is clean, one
point of the nearby tuples is near the basepoint. Its coordinate is a holomorphic function with a
simple zero.

## Main results

* `FloerAnalysis.GenericCurves.IsCleanPoint.exists_coordinate`: this coordinate.
-/

open Metric Topology SymmetricProductSpace
open scoped Manifold ContDiff

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}

/-- **The point near the basepoint** has a holomorphic coordinate with a simple zero. -/
theorem IsCleanPoint.exists_coordinate {κ : OpenPartialHomeomorph S ℂ}
    (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (h0 : 0 ∈ κ.target)
    {v : ℂ → SymmetricProductSpace S d} {ζ₀ : ℂ}
    (h : IsCleanPoint (κ.symm 0) v ζ₀ (κ.symm 0)) (hv : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) ω v ζ₀)
    (hp : κ.symm 0 ∈ points (v ζ₀)) : ∃ w : ℂ → ℂ, AnalyticAt ℂ w ζ₀ ∧ w ζ₀ = 0 ∧
      deriv w ζ₀ ≠ 0 ∧ ∀ᶠ a : ℂ × ℂ in 𝓝 (ζ₀, 0), κ.symm a.2 ∈ points (v a.1) ↔ w a.1 = a.2 := by
  obtain ⟨φ, hφ, c, r, hc, hpφ, hpr, hs, F, hF, -, h1⟩ := h
  obtain ⟨h1, h2⟩ := h1 rfl
  have hpc : φ (κ.symm 0) ∈ ball c r := by rwa [mem_ball, dist_eq_norm]
  have hG : ContDiffAt ℂ ω (fun a : ℂ × ℂ => localPoly φ c r (v a.1) a.2) (ζ₀, φ (κ.symm 0)) :=
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (ζ₀, φ (κ.symm 0))
      (g := fun a : SymmetricProductSpace S d × ℂ => localPoly φ c r a.1 a.2)
      (f := fun a : ℂ × ℂ => (v a.1, a.2)) (contMDiffAt_localPoly hφ hc hs (φ (κ.symm 0)))
      ((hv.comp (ζ₀, φ (κ.symm 0)) contDiffAt_fst.contMDiffAt).prodMk contDiffAt_snd.contMDiffAt))
  -- the change of coordinates
  let m (w : ℂ) : ℂ := φ (κ.symm w)
  have hm : ContDiffAt ℂ ω m 0 := contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_of_mem_maximalAtlas hφ hpφ).comp (0 : ℂ)
      (contMDiffAt_symm_of_mem_maximalAtlas hκ h0))
  have hm' : deriv m 0 ≠ 0 := fun h => by
    have h3 : ContDiffAt ℂ ω (fun z => κ (φ.symm z)) (m 0) := contMDiffAt_iff_contDiffAt.1
      (ContMDiffAt.comp (m 0) (g := κ) (by
        rw [φ.left_inv hpφ]
        exact contMDiffAt_of_mem_maximalAtlas hκ (κ.map_target h0))
        (contMDiffAt_symm_of_mem_maximalAtlas hφ (φ.map_source hpφ)))
    have h4 := (h3.differentiableAt (by simp)).hasDerivAt.comp (0 : ℂ)
      (hm.differentiableAt (by simp)).hasDerivAt
    rw [h, mul_zero] at h4
    refine zero_ne_one (h4.unique ((hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq ?_))
    filter_upwards [κ.open_target.mem_nhds h0,
      (κ.symm.continuousAt h0).eventually_mem (φ.open_source.mem_nhds hpφ)] with w hw hw'
    rw [Function.comp_apply, φ.left_inv hw', κ.right_inv hw, id]
  let G (a : ℂ × ℂ) : ℂ := localPoly φ c r (v a.1) (m a.2)
  have hGc : ContDiffAt ℂ ω G (ζ₀, 0) :=
    ContDiffAt.comp (g := fun a : ℂ × ℂ => localPoly φ c r (v a.1) a.2) (ζ₀, 0) hG
      (contDiffAt_fst.prodMk (ContDiffAt.comp (g := m) (ζ₀, 0) hm contDiffAt_snd))
  have hGd : HasFDerivAt G (F.comp ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv m 0)).comp (.snd ℂ ℂ ℂ)))) (ζ₀, 0) :=
    HasFDerivAt.comp (g := fun a : ℂ × ℂ => localPoly φ c r (v a.1) a.2) (ζ₀, (0 : ℂ)) hF
      (hasFDerivAt_fst.prodMk (HasFDerivAt.comp (g := m) (f := Prod.snd) (ζ₀, (0 : ℂ))
        (hm.differentiableAt (by simp)).hasDerivAt.hasFDerivAt hasFDerivAt_snd))
  have hG0 : G (ζ₀, 0) = 0 := (localPoly_eq_zero_iff hc hpc).2 (by rwa [φ.left_inv hpφ])
  have hFs (z w : ℂ) : F (z, w) = z * F (1, 0) + w * F (0, 1) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    simp
  have hinv : (fderiv ℂ G (ζ₀, 0) ∘L .inr ℂ ℂ ℂ).IsInvertible := by
    refine ⟨.unitsEquivAut ℂ (.mk0 _ (mul_ne_zero hm' h2)), ?_⟩
    ext
    have h3 := hFs 0 (deriv m 0)
    rw [zero_mul, zero_add] at h3
    simp [hGd.fderiv, h3]
  let w := hGc.implicitFunction (by simp) hinv
  have hw0 : w ζ₀ = 0 := hGc.implicitFunction_apply_self (by simp) hinv
  have hw : ContDiffAt ℂ ω w ζ₀ := hGc.contDiffAt_implicitFunction (by simp) hinv
  refine ⟨w, hw.analyticAt, hw0, fun h => ?_, ?_⟩
  · have h3 := (hw.differentiableAt (by simp)).hasDerivAt
    have h4 := HasFDerivAt.comp_hasDerivAt (l := G) ζ₀ (by rwa [hw0]) ((hasDerivAt_id ζ₀).prodMk h3)
    refine h1 ?_
    have h5 := h4.unique ((hasDerivAt_const ζ₀ (G (ζ₀, 0))).congr_of_eventuallyEq
      (hGc.eventually_apply_implicitFunction (by simp) hinv))
    simpa [h] using h5
  · filter_upwards [hGc.eventually_apply_eq_iff_implicitFunction (by simp) hinv,
      continuousAt_snd.eventually (hm.continuousAt.eventually_mem (isOpen_ball.mem_nhds hpc)),
      continuousAt_snd.eventually
        ((κ.symm.continuousAt h0).eventually_mem (φ.open_source.mem_nhds hpφ))] with a ha hac has
    rw [← ha, hG0, ← φ.left_inv has]
    exact (localPoly_eq_zero_iff hc hac).symm

end FloerAnalysis.GenericCurves
