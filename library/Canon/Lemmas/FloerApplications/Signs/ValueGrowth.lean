/-
The growth of the value of a form along a piece moved in time.
-/
import Canon.Lemmas.FloerApplications.Signs.SectionCoordinate
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The growth of a value along a piece

Where the value of a form at a point of a chart family grows with positive speed as a map is moved
in time, a short move makes it grow, and still does so for all maps near the moved ones.

## Main results

* `FarFloer.Signs.exists_forall_value_lt`: the growth near the moved maps.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer
open FloerAnalysis FloerAnalysis.Continuation

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X}
  {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- **The growth near the moved maps.**  For `k = 1` forwards and for `k = -1` backwards in
time. -/
theorem exists_forall_value_lt (hc : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ HeegaardFloer.strip) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : (p₀, stripForm u p₀) ∈ W) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {v : ℝ} (hv : 0 < v)
    (hder : HasDerivAt (fun h => coordinate Ψ p₀ ℓ h u) v 0) {k : ℝ} (hk : k = 1 ∨ k = -1)
    {η : ℝ} (hη : 0 < η) :
    ∃ h ∈ Ioc 0 η, ∃ ε > 0, ∀ x y, dist x (stripForm u p₀) < ε →
      dist y (stripForm u (p₀.1, p₀.2 + k * h)) < ε →
        k * ℓ (Ψ (p₀, x)) < k * ℓ (Ψ (p₀, y)) := by
  set f := fun h : ℝ => k * coordinate Ψ p₀ ℓ (k * h) u
  have hf : HasDerivAt f v 0 := by
    have h1 : HasDerivAt (fun h : ℝ => k * h) k 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul k
    have h2 : HasDerivAt (fun h => coordinate Ψ p₀ ℓ h u) v (k * 0) := by rwa [mul_zero]
    have h3 := (h2.comp (0 : ℝ) h1).const_mul k
    rwa [show k * (v * k) = v by rcases hk with rfl | rfl <;> ring] at h3
  have hslope : ∀ᶠ h in 𝓝[>] (0 : ℝ), f 0 < f h := by
    filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hf).mono_left
      (nhdsWithin_mono _ fun h (hh : 0 < h) => hh.ne')).eventually (eventually_gt_nhds hv),
      self_mem_nhdsWithin] with h hs (hh : 0 < h)
    rw [slope_def_field, sub_zero] at hs
    exact sub_pos.1 ((div_pos_iff_of_pos_right hh).1 hs)
  have hcont : Continuous fun h : ℝ => stripForm u (p₀.1, p₀.2 + k * h) := by
    have : (fun h : ℝ => stripForm u (p₀.1, p₀.2 + k * h)) =
        fun h => u (GLUB.stripPointIn ⟨p₀.1, hp₀.1⟩ (p₀.2 + k * h)) :=
      funext fun h => (GLUB.apply_stripPointIn u ⟨p₀.1, hp₀.1⟩ (p₀.2 + k * h)).symm
    rw [this]
    have h0 : Continuous fun h : ℝ => ((⟨p₀.1, hp₀.1⟩ : Icc (0 : ℝ) 1), p₀.2 + k * h) :=
      continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))
    exact (u.continuous.comp GLUB.continuous_stripPointIn).comp
      (f := fun h : ℝ => ((⟨p₀.1, hp₀.1⟩ : Icc (0 : ℝ) 1), p₀.2 + k * h)) h0
  have hopen : IsOpen {z | (p₀, z) ∈ W} :=
    hc.isOpen_target.preimage (continuous_const.prodMk continuous_id)
  have hin : ∀ᶠ h in 𝓝[>] (0 : ℝ), stripForm u (p₀.1, p₀.2 + k * h) ∈ {z | (p₀, z) ∈ W} :=
    (hcont.continuousAt (x := (0 : ℝ))).eventually_mem (hopen.mem_nhds (by simpa using hu))
      |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨h, ⟨hlt, hW⟩, hpos, hle⟩ :=
    ((hslope.and hin).and (Ioc_mem_nhdsGT hη)).exists
  have hval : ∀ z, (p₀, z) ∈ W → ContinuousAt (fun z => k * ℓ (Ψ (p₀, z))) z := fun z hz =>
    continuousAt_const.mul (ℓ.continuous.continuousAt.comp
      ((hc.contMDiffOn_inverse.continuousOn.continuousAt (hc.isOpen_target.mem_nhds hz)).comp
        (f := fun z => (p₀, z)) (continuous_const.prodMk continuous_id).continuousAt))
  have hf' : ∀ t : ℝ, f t = k * ℓ (Ψ (p₀, stripForm u (p₀.1, p₀.2 + k * t))) := fun t => by
    simp only [f, coordinate, FloerAnalysis.Continuation.stripForm_translate _ _ hp₀]
  rw [hf', hf', mul_zero, add_zero] at hlt
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.eventually_nhds_iff.1
    ((hval _ hu).eventually (eventually_lt_nhds (show _ < (k * ℓ (Ψ (p₀, stripForm u p₀)) +
      k * ℓ (Ψ (p₀, stripForm u (p₀.1, p₀.2 + k * h)))) / 2 by linarith)))
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.eventually_nhds_iff.1
    ((hval _ hW).eventually (eventually_gt_nhds (show (k * ℓ (Ψ (p₀, stripForm u p₀)) +
      k * ℓ (Ψ (p₀, stripForm u (p₀.1, p₀.2 + k * h)))) / 2 < _ by linarith)))
  exact ⟨h, ⟨hpos, hle⟩, min ε₁ ε₂, lt_min hε₁ hε₂, fun x y hx hy =>
    (h₁ (hx.trans_le (min_le_left _ _))).trans (h₂ (hy.trans_le (min_le_right _ _)))⟩

end FarFloer.Signs
