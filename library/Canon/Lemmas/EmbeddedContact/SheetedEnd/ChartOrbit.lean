/-
Fibred charts as neighbourhoods of closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CylinderWeight

/-!
# Fibred charts as neighbourhoods of closed orbits

A fibred chart gives coordinates near a closed orbit in the manifold: its points with a small last
coordinate are a neighbourhood of the orbit, and the height is proportional to the first coordinate
up to a bounded error.

## Main results

* `EmbeddedContact.Ends.IsFibredChart.exists_abs_sub_le`: the height in a fibred chart.
* `EmbeddedContact.Ends.IsFibredChart.isOpen_and_subset`: a neighbourhood of the orbit.
-/

open Filter Topology Function Metric Set FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends.IsFibredChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {C : Set M} {σ : ℤˣ}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}
  (hΦ : IsFibredChart α X σ C K Φ)
include hΦ

/-- **The height in a fibred chart** is proportional to the first coordinate up to a constant. -/
theorem exists_abs_sub_le : ∃ T > 0, ∃ B, ∀ (s t : ℝ) (z : ℂ), ‖z‖ < 1 →
    |(σ : ℤ) * (Φ (s, t, z)).1 - T * s| ≤ B := by
  obtain ⟨γ, T, hγ, -, -, h⟩ := hΦ.exists_isReebOrbit
  have h0 : IsCompact (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1) :=
    isCompact_Icc.prod (isCompact_closedBall 0 1)
  obtain ⟨B, hB⟩ := h0.exists_bound_of_continuousOn (f := fun p : ℝ × ℂ => (Φ (0, p.1, p.2)).1)
    (hΦ.contMDiff.continuous.fst.comp (by fun_prop)).continuousOn
  refine ⟨T, hγ.1, B, fun s t z hz => ?_⟩
  have h1 : Function.Periodic (fun t => (Φ (0, t, z)).1) 1 := fun t => by
    simpa using congrArg Prod.fst (hΦ.map_add_one (0, t, z))
  obtain ⟨t', ht', h2⟩ := h1.exists_mem_Ico₀ one_pos t
  have h3 := hB (t', z) ⟨Ico_subset_Icc_self ht', mem_closedBall_zero_iff.2 hz.le⟩
  have h4 : (Φ (s, t, z)).1 = (Φ (0, t, z)).1 + (σ : ℤ) * T * s := by
    simpa [raise] using congrArg Prod.fst (h s (0, t, z))
  have h5 : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self σ
  have h6 : (σ : ℤ) * (Φ (s, t, z)).1 - T * s = (σ : ℤ) * (Φ (0, t, z)).1 := by
    rw [h4]
    linear_combination (T * s) * h5
  have h7 : |((σ : ℤ) : ℝ)| = 1 := by exact_mod_cast Int.isUnit_iff_abs_eq.1 σ.isUnit
  rwa [h6, abs_mul, h7, one_mul, h2]

/-- The chart contains with a point all its translates. -/
theorem exists_translate (p : ℝ × ℝ × ℂ) (r : ℝ) : ∃ s, Φ (s, p.2) = (r, (Φ p).2) := by
  obtain ⟨γ, T, hγ, -, -, h1⟩ := hΦ.exists_isReebOrbit
  have hσ : ((σ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast σ.ne_zero
  refine ⟨p.1 + (r - (Φ p).1) / ((σ : ℤ) * T), ?_⟩
  have h2 := h1 ((r - (Φ p).1) / ((σ : ℤ) * T)) p
  have h3 : p + ((r - (Φ p).1) / ((σ : ℤ) * T), 0, 0) =
      (p.1 + (r - (Φ p).1) / ((σ : ℤ) * T), p.2) := by ext <;> simp
  rw [← h3, h2, raise, mul_div_cancel₀ _ (mul_ne_zero hσ hγ.1.ne'), add_sub_cancel]

/-- Points of the manifold have one coordinate across the orbit. -/
theorem eq_of_snd_eq {p p' : ℝ × ℝ × ℂ} (hp : ‖p.2.2‖ < 1) (hp' : ‖p'.2.2‖ < 1)
    (h : (Φ p).2 = (Φ p').2) : p.2.2 = p'.2.2 := by
  obtain ⟨s, hs⟩ := hΦ.exists_translate p (Φ p').1
  obtain ⟨k, hk⟩ := hΦ.exists_eq_add (s, p.2) p' hp hp' (hs.trans (Prod.ext rfl h))
  rw [hk]
  simp

/-- **The points with small coordinates** are a neighbourhood of the orbit. -/
theorem isOpen_and_subset {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IsOpen ((fun p => (Φ p).2) '' {p : ℝ × ℝ × ℂ | ‖p.2.2‖ < ε}) ∧
      C ⊆ (fun p => (Φ p).2) '' {p : ℝ × ℝ × ℂ | ‖p.2.2‖ < ε} := by
  constructor
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    have h1 : {p : ℝ × ℝ × ℂ | ‖p.2.2‖ < ε} ∈ 𝓝 p :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds hp
    have h2 := image_mem_map (m := Φ) h1
    rw [hΦ.map_nhds_eq (hp.trans_le hε1)] at h2
    have h3 := isOpenMap_snd.image_mem_nhds h2
    rwa [image_image] at h3
  · intro x hx
    obtain ⟨w, hw⟩ := hΦ.exists_eq (p := (0, x)) hx
    exact ⟨(w.re, w.im, 0), by simpa using hε, congrArg Prod.snd hw⟩

end EmbeddedContact.Ends.IsFibredChart
