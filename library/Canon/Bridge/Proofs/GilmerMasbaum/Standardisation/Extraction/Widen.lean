/-
Widening of thin bands inside their strips.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Extraction.Collar
import Canon.Lemmas.Analysis.SmoothReparam

/-!
# Widening

A thin band is spread across its strip by a motion along the lines across the strip, which
leaves the discs at its ends where they are.

## Main results

* `Standardisation.Extraction.exists_widen`: the motion.
-/

noncomputable section

open Set Filter Function Complex
open scoped Topology ContDiff Manifold

namespace Standardisation.Extraction

/-- The neighbourhood of a strip of half width `ρ` that sticks out of its ends by `δ`. -/
def longBox (δ ρ : ℝ) : Set ℂ := Ioo (-δ) (1 + δ) ×ℂ Ioo (-ρ) ρ

/-- A long box is open. -/
theorem isOpen_longBox (δ ρ : ℝ) : IsOpen (longBox δ ρ) := isOpen_Ioo.reProdIm isOpen_Ioo

/-- A smooth increasing function that stretches `[-r ε, r ε]` to `[-r, r]` and is the identity
off a given interval. -/
theorem exists_stretch {r ρ ε : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hε : 0 < ε) (hεr : r * ε < ρ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ (∀ t ∉ Icc (-ρ) ρ, g t = t) ∧
      ∀ s, |s| ≤ r → g (ε * s) = s := by
  have hrε : 0 < r * ε := mul_pos hr hε
  have hεi : 0 < ε⁻¹ := inv_pos.2 hε
  have hcancel : ε⁻¹ * (r * ε) = r := by field_simp
  obtain ⟨f₁, hf₁, hd₁, hl₁, hr₁⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := -ρ) (b := -(r * ε)) (α₀ := 1) (β₀ := 0) (α₁ := ε⁻¹) (β₁ := 0) (by linarith) one_pos hεi
    (by rw [show ε⁻¹ * -(r * ε) = -r by rw [mul_neg, hcancel]]; linarith)
  obtain ⟨f₂, hf₂, hd₂, hl₂, hr₂⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := r * ε) (b := ρ) (α₀ := ε⁻¹) (β₀ := 0) (α₁ := 1) (β₁ := 0) (by linarith) hεi one_pos
    (by rw [hcancel]; linarith)
  set g : ℝ → ℝ := fun t => if t ≤ 0 then f₁ t else f₂ t
  have hleft : ∀ t < r * ε, g t = f₁ t := fun t ht => by
    simp only [g]
    split_ifs with h
    · rfl
    · rw [hl₂ t ht.le, hr₁ t (by linarith [not_le.1 h])]
  have hright : ∀ t, -(r * ε) < t → g t = f₂ t := fun t ht => by
    simp only [g]
    split_ifs with h
    · rw [hr₁ t ht.le, hl₂ t (by linarith)]
    · rfl
  have hloc : ∀ t, ContDiffAt ℝ ∞ g t ∧ 0 < deriv g t := fun t => by
    rcases lt_or_ge t (r * ε) with h | h
    · have he : g =ᶠ[𝓝 t] f₁ := eventually_of_mem (Iio_mem_nhds h) hleft
      exact ⟨hf₁.contDiffAt.congr_of_eventuallyEq he, he.deriv_eq ▸ hd₁ t⟩
    · have he : g =ᶠ[𝓝 t] f₂ :=
        eventually_of_mem (Ioi_mem_nhds (show -(r * ε) < t by linarith)) hright
      exact ⟨hf₂.contDiffAt.congr_of_eventuallyEq he, he.deriv_eq ▸ hd₂ t⟩
  refine ⟨g, contDiff_iff_contDiffAt.2 fun t => (hloc t).1, fun t => (hloc t).2, fun t ht => ?_,
    fun s hs => ?_⟩
  · rcases lt_or_ge t 0 with h | h
    · have ht' : t ≤ -ρ := le_of_not_gt fun h' => ht ⟨h'.le, by linarith⟩
      simp [g, h.le, hl₁ t ht']
    · have ht' : ρ ≤ t := le_of_not_gt fun h' => ht ⟨by linarith, h'.le⟩
      rw [hright t (by linarith), hr₂ t ht']
      ring
  · obtain ⟨h1, h2⟩ := abs_le.1 hs
    rcases le_or_gt s 0 with h | h
    · rw [hleft _ (by nlinarith)]
      rcases le_or_gt (-(r * ε)) (ε * s) with h' | h'
      · rw [hr₁ _ h']
        field_simp
        ring
      · nlinarith
    · rw [hright _ (by nlinarith), hl₂ _ (by nlinarith)]
      field_simp
      ring

/-- **Widening.**  Strips drawn with disjoint long boxes have a motion of the plane that moves
each along its lines across by a given increasing function, the identity near the edges of the
box, and is the identity off the boxes. -/
theorem exists_widen {ι : Type*} [Finite ι] {E : ι → ℂ → ℂ} {δ ρ ρ' : ℝ} {g : ℝ → ℝ}
    (hδ : 0 < δ) (hρ' : ρ' < ρ) (hg : ContDiff ℝ ∞ g) (hg' : ∀ t, 0 < deriv g t)
    (hgid : ∀ t ∉ Icc (-ρ') ρ', g t = t) (hE : ∀ i, ContDiffOn ℝ ∞ (E i) (longBox δ ρ))
    (hEi : ∀ i, InjOn (E i) (longBox δ ρ))
    (hEd : ∀ i, ∀ z ∈ longBox δ ρ, (fderiv ℝ (E i) z).det ≠ 0)
    (hdisj : ∀ i j, i ≠ j → Disjoint (E i '' longBox δ ρ) (E j '' longBox δ ρ)) :
    ∃ W : ℂ ≃ₘ[ℝ] ℂ, (∀ z, 0 < (fderiv ℝ W z).det) ∧
      (∀ i, ∀ z ∈ longBox δ ρ, ∃ w ∈ longBox δ ρ, w.re = z.re ∧ W (E i z) = E i w ∧
        (z.re ∈ Icc (-(δ / 4)) (1 + δ / 4) → w.im = g z.im)) ∧
      ∀ z, (∀ i, z ∉ E i '' longBox δ ρ) → W z = z := by
  let χ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 + δ / 4, 1 / 2 + δ / 2, by linarith, by linarith⟩
  obtain ⟨h, hre, him, hid⟩ := exists_diffeomorph_vertical (g := g) (χ := χ) (lo := -ρ')
    (hi := ρ') (x₀ := -(δ / 2)) (x₁ := 1 + δ / 2) hg hg' hgid χ.contDiff
    (fun t => ⟨χ.nonneg, χ.le_one⟩) fun t ht => χ.zero_of_le_dist (by
      show 1 / 2 + δ / 2 ≤ dist t (1 / 2)
      rw [Real.dist_eq]
      by_contra hlt
      rw [not_le, abs_lt] at hlt
      exact ht ⟨by linarith, by linarith⟩)
  have hsupp : IsSupported h (longBox δ ρ) :=
    ⟨Icc (-(δ / 2)) (1 + δ / 2) ×ℂ Icc (-ρ') ρ', isCompact_Icc.reProdIm isCompact_Icc,
      fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
        ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩, hid⟩
  choose h' hsupp' hconj using fun i =>
    exists_diffeomorph_conj (isOpen_longBox δ ρ) (hE i) (hEi i) (hEd i) h hsupp
  obtain ⟨W, hWd, hWN, hWid⟩ := exists_diffeomorph_combine hdisj h' hsupp'
  refine ⟨W, hWd, fun i z hz => ⟨h z, hsupp.mapsTo hz, hre z, ?_, fun hzre => ?_⟩, hWid⟩
  · rw [hWN i _ ⟨z, hz, rfl⟩, hconj i z hz]
  · rw [him, χ.one_of_mem_closedBall]
    · ring
    · show z.re ∈ Metric.closedBall (1 / 2 : ℝ) (1 / 2 + δ / 4)
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [hzre.1, hzre.2]

end Standardisation.Extraction
