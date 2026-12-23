/-
Smooth complex frames along maps into complex manifolds.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Transport

/-!
# Frame fields

A complex frame field along a map into a complex manifold gives a complex linear identification of
`ℂ^d` with the tangent space at each value, smooth in the charts.  Frame fields can be composed
with smooth maps and with smooth fields of matrices, and two of them differ by such a field.

## Main definitions

* `FarFloer.Signs.IsFrameAt`: the frame fields that are smooth near a point.
-/

open scoped Manifold ContDiff Topology
open Set Filter FloerAnalysis FloerAnalysis.Orientation

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarFloer.Signs

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The field `E` is a smooth complex frame along the map `G` near `p`. -/
structure IsFrameAt (G : V → X) (E : V → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : V) : Prop where
  /-- The map is smooth. -/
  map : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, Fin d → ℂ) ∞ G p
  /-- The frame is invertible. -/
  isUnit : IsUnit (E p)
  /-- The frame is complex linear. -/
  commute : Commute (E p) (Gauge.mulI d)
  /-- In the charts the frame is smooth. -/
  smooth : ∀ z, G p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source →
    ContDiffAt ℝ ∞ (fun q => chartDeriv z (G q) * E q) p

namespace IsFrameAt

variable {G G' : V → X} {E E' : V → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : V}

/-- Being a frame field near a point is seen near the point. -/
theorem congr (h : IsFrameAt G E p) (e : ∀ᶠ q in 𝓝 p, G' q = G q ∧ E' q = E q) :
    IsFrameAt G' E' p := by
  obtain ⟨hG, hE⟩ := e.self_of_nhds
  refine ⟨h.map.congr_of_eventuallyEq (e.mono fun _ h => h.1), hE ▸ h.isUnit, hE ▸ h.commute,
    fun z hz => (h.smooth z (hG ▸ hz)).congr_of_eventuallyEq ?_⟩
  filter_upwards [e] with q hq
  rw [hq.1, hq.2]

/-- The composite of a frame field with a smooth map. -/
theorem comp {f : W → V} {q : W} (h : IsFrameAt G E (f q)) (hf : ContDiffAt ℝ ∞ f q) :
    IsFrameAt (G ∘ f) (E ∘ f) q :=
  ⟨h.map.comp q hf.contMDiffAt, h.isUnit, h.commute, fun z hz => (h.smooth z hz).comp q hf⟩

/-- A frame field turned by a smooth field of complex matrices. -/
theorem mul {Q : V → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : IsFrameAt G E p)
    (hQ : ContDiffAt ℝ ∞ Q p) (hu : IsUnit (Q p)) (hI : Commute (Q p) (Gauge.mulI d)) :
    IsFrameAt G (fun q => E q * Q q) p :=
  ⟨h.map, h.isUnit.mul hu, h.commute.mul_left hI, fun z hz => by
    simpa only [mul_assoc] using (h.smooth z hz).mul hQ⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- Two frame fields along a map differ by a smooth field of matrices. -/
theorem contDiffAt_inverse_mul (h : IsFrameAt G E p) (h' : IsFrameAt G E' p) :
    ContDiffAt ℝ ∞ (fun q => Ring.inverse (E q) * E' q) p := by
  have hz := mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) (G p)
  have hu : IsUnit (chartDeriv (d := d) (G p) (G p) * E p) := (isUnit_chartDeriv hz).mul h.isUnit
  have hs := h.smooth (G p) hz
  obtain ⟨u, hu'⟩ := hu
  have hi : ContDiffAt ℝ ∞ (fun q => Ring.inverse (chartDeriv (d := d) (G p) (G q) * E q)) p :=
    (hu' ▸ u.contDiffAt_ringInverse : ContDiffAt ℝ ∞ Ring.inverse _).comp p hs
  refine (hi.mul (h'.smooth (G p) hz)).congr_of_eventuallyEq ?_
  filter_upwards [h.map.continuousAt.eventually_mem ((isOpen_extChartAt_source (G p)).mem_nhds hz),
    hs.continuousAt.eventually_mem (Units.isOpen.mem_nhds ⟨u, hu'⟩)] with q hq hEq
  have hc := isUnit_chartDeriv (d := d) hq
  have hEu : IsUnit (E q) := by
    have := hc.ringInverse.mul (show IsUnit _ from hEq)
    rwa [← mul_assoc, Ring.inverse_mul_cancel _ hc, one_mul] at this
  obtain ⟨a, ha⟩ := hc
  obtain ⟨b, hb⟩ := hEu
  rw [← ha, ← hb, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev,
    Units.val_mul, mul_assoc, ← mul_assoc (↑a⁻¹ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), Units.inv_mul,
    one_mul]

end IsFrameAt

end FarFloer.Signs
