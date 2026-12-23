/-
Velocities of curves read in band coordinates.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.HeegaardFloer.CurveFamily

/-!
# Velocities in band coordinates

A curve that is `G ∘ q` near a parameter has velocity the image of the derivative of `q` under the
differential of the band coordinates, read in the chart at the point.  So two curves are transverse
at a point of the band as soon as the derivatives of their band coordinates are independent.

## Main results

* `FloerAnalysis.Isotopy.IsBand.bandDeriv_periodic_int`
* `FloerAnalysis.Isotopy.IsBand.velocity_eq`
* `FloerAnalysis.Isotopy.IsBand.im_conj_velocity_mul_ne_zero`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Isotopy.IsBand

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

variable {G : ℝ × ℝ → S} (hG : IsBand G)

include hG

/-- The derivative of band coordinates is that of their reading in the chart at the value. -/
theorem hasFDerivAt_bandDeriv [IsManifold 𝓘(ℝ, ℂ) ∞ S] (p : ℝ × ℝ) :
    HasFDerivAt (chartAt ℂ (G p) ∘ G) (bandDeriv G p) p := by
  have h := ((contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := G p)).comp p
      (hG.contMDiff p))).differentiableAt (by simp)).hasFDerivAt
  have e : bandDeriv G p = fderiv ℝ (chartAt ℂ (G p) ∘ G) p := by
    rw [bandDeriv, (hG.contMDiff.mdifferentiableAt (by simp)).mfderiv]
    simp [writtenInExtChartAt]
    rfl
  rw [e]
  simpa using h

/-- The derivative of band coordinates repeats with the period. -/
theorem bandDeriv_periodic_int [IsManifold 𝓘(ℝ, ℂ) ∞ S] (k : ℤ) (s t : ℝ) :
    bandDeriv G (s + k * (2 * Real.pi), t) = bandDeriv G (s, t) := by
  set T : ℝ × ℝ → ℝ × ℝ := fun q => q + ((k : ℝ) * (2 * Real.pi), 0)
  have hT : G ∘ T = G := funext fun q => by
    simp only [T, comp_apply, Prod.add_def, add_zero, hG.periodic_int]
  have hTp : T (s, t) = (s + k * (2 * Real.pi), t) := by simp [T]
  have hd : HasFDerivAt T (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (s, t) :=
    (hasFDerivAt_id (s, t)).add_const _
  have h := (hTp.symm ▸ hG.hasFDerivAt_bandDeriv (s + k * (2 * Real.pi), t) :
    HasFDerivAt (chartAt ℂ (G (T (s, t))) ∘ G) (bandDeriv G (s + k * (2 * Real.pi), t))
      (T (s, t))).comp (s, t) hd
  rw [comp_assoc, hT, show G (T (s, t)) = G (s, t) from congrFun hT _,
    ContinuousLinearMap.comp_id] at h
  exact h.unique (hG.hasFDerivAt_bandDeriv (s, t))

/-- A curve that runs as `G ∘ q` near `θ` has there the velocity `bandDeriv G (q θ) v`,
`v` the derivative of `q`. -/
theorem velocity_eq [RiemannSurface S] {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun φ : ℝ => c (Circle.exp φ)) {q : ℝ → ℝ × ℝ} {θ : ℝ} {v : ℝ × ℝ}
    (hq : HasDerivAt q v θ) (he : ∀ᶠ φ in 𝓝 θ, c (Circle.exp φ) = G (q φ)) :
    velocity c (Circle.exp θ) = bandDeriv G (q θ) v := by
  have h := CurveFamily.hasDerivAt_velocity hc θ
  rw [he.self_of_nhds] at h
  exact h.unique (((hG.hasFDerivAt_bandDeriv (q θ)).comp_hasDerivAt θ hq).congr_of_eventuallyEq
    (he.mono fun φ hφ => congrArg (chartAt ℂ (G (q θ))) hφ))

/-- **Transversality in a band.**  Independent vectors have independent images. -/
theorem im_conj_mul_ne_zero [IsManifold 𝓘(ℝ, ℂ) ∞ S] {p : ℝ × ℝ} (hp : |p.2| < 1) {v w : ℝ × ℝ}
    (hvw : v.1 * w.2 - v.2 * w.1 ≠ 0) :
    ((starRingEnd ℂ) (bandDeriv G p v) * bandDeriv G p w).im ≠ 0 := by
  set D := bandDeriv G p with hD
  intro h
  have hinj := hG.bandDeriv_injective hp
  by_cases hv : D v = 0
  · rw [hinj (hv.trans (map_zero D).symm)] at hvw
    simp at hvw
  · obtain ⟨c, hc⟩ : ∃ c : ℝ, D w = c • D v := by
      refine ⟨((starRingEnd ℂ) (D v) * D w).re / Complex.normSq (D v), ?_⟩
      have hn : (Complex.normSq (D v) : ℂ) ≠ 0 := by
        simpa using hv
      have e : (starRingEnd ℂ) (D v) * D w = (((starRingEnd ℂ) (D v) * D w).re : ℂ) :=
        Complex.ext rfl (by simpa using h)
      rw [Complex.real_smul, Complex.ofReal_div, ← e, div_mul_eq_mul_div, eq_div_iff hn,
        Complex.normSq_eq_conj_mul_self]
      ring
    rw [← map_smul] at hc
    rw [hinj hc] at hvw
    simp [mul_comm, mul_left_comm] at hvw

end FloerAnalysis.Isotopy.IsBand
