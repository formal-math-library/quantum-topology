/-
Drawings of isotopic lists of slices in the standard box.
-/
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Closing
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.IsotopicDrawings

/-!
# Drawings of isotopic lists in the standard box

The drawings of isotopic lists of slices in the standard box, and the discs about their vertices,
are carried onto each other by diffeomorphisms that move only points of a compact part of the open
box.

## Main results

* `Checks.BoxTangle.IsBoxDrawing.exists_image_eq`: that diffeomorphism.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy

noncomputable section

namespace Checks.BoxTangle

variable {ι : Type} {X : ι → ShadedPlanar.Colour} {k : ℕ} {u u' : List (ShadedPlanar.Slice ι)}
  {v v' : ι → ℂ} {ρ ρ' : ι → ℝ} {S S' : Set ℂ}

/-- **Drawings of isotopic lists in the standard box are carried onto each other**, and so are the
discs about their vertices. -/
theorem IsBoxDrawing.exists_image_eq (h : IsoIn X k k u u') (hu : ShadedPlanar.Valid X false k u k)
    (hd : (ShadedPlanar.discs u).Nodup) (hm : ∀ i, i ∈ ShadedPlanar.discs u)
    (hS : IsBoxDrawing X k u v ρ S) (hS' : IsBoxDrawing X k u' v' ρ' S') :
    ∃ φ : ℂ ≃ₜ ℂ, IsOrientedDiffeo φ ∧ IsInside k φ ∧ φ '' S = S' ∧
      ∀ i, ∀ z : ℂ, ‖z‖ ≤ 1 → φ (v i + ρ i * z) = v' i + ρ' i * z := by
  have hfin : Finite ι := finite_univ_iff.1 ((ShadedPlanar.discs u).finite_toSet.subset
    fun i _ => hm i)
  obtain ⟨δ, hδ, h1⟩ := hS.isDrawing
  obtain ⟨δ', hδ', h1'⟩ := hS'.isDrawing
  set c : ℝ := ((k : ℝ) + 1) / 2 with hc
  have hc0 : 0 < c := by positivity
  -- a smaller box that contains all that happens
  obtain ⟨r₁, hr₁, h2⟩ := h1.exists_abs_re_le
  obtain ⟨r₁', hr₁', h2'⟩ := h1'.exists_abs_re_le
  obtain ⟨r, hr, hrc⟩ := exists_between (max_lt (max_lt hr₁ hr₁') hc0)
  obtain ⟨hr, hr0⟩ := max_lt_iff.1 hr
  obtain ⟨hr, hr'⟩ := max_lt_iff.1 hr
  obtain ⟨μ, hμ, hμδ⟩ := exists_between (lt_min hδ.1 hδ'.1)
  obtain ⟨hμδ, hμδ'⟩ := lt_min_iff.1 hμδ
  have h3 := h1.mono hμδ.le (by linarith : 1 - δ ≤ 1 - μ) le_rfl
  have h3' := h1'.mono hμδ'.le (by linarith : 1 - δ' ≤ 1 - μ) le_rfl
  obtain ⟨ψ₀, hψ₀, hbox, hψS, hv⟩ := isCarried_of_isoIn h hu hd (by linarith [hδ.2] : μ < 1 - μ) hr0
    (ncard_places k) (ncard_places k) { h3 with abs_re_lt := fun z hz => (h2 z hz).trans_lt hr }
    { h3' with abs_re_lt := fun z hz => (h2' z hz).trans_lt hr' } (half_lt_self hμ)
    (by linarith : 1 - μ < 1 - μ / 2)
  -- back to the standard box
  have hT := PlaneDiffeo.isOrientedDiffeo_affineHomeomorph (c : ℂ) 0 one_pos
  set T := PlaneDiffeo.affineHomeomorph (c : ℂ) 0 1 one_ne_zero
  have hTz : ∀ z, T z = z - c := fun z => by
    rw [PlaneDiffeo.affineHomeomorph_apply, one_smul, zero_add]
  have hψ : IsOrientedDiffeo ((T.trans ψ₀).trans T.symm) :=
    isOrientedDiffeo_iff.2 ((hT.trans (isOrientedDiffeo_iff.1 hψ₀)).trans hT.symm)
  have hψz : ∀ z, (T.trans ψ₀).trans T.symm z = ψ₀ (z - c) + c := fun z => by
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, T.symm_apply_eq, hTz, hTz,
      add_sub_cancel_right]
  have hψS' : (T.trans ψ₀).trans T.symm '' S = S' := by
    have h4 (A : Set ℂ) : T '' A = (fun z => z - (c : ℂ)) '' A := image_congr fun z _ => hTz z
    have h5 : (T.trans ψ₀).trans T.symm '' S = T.symm '' (ψ₀ '' (T '' S)) := by
      rw [← image_comp, ← image_comp]
      rfl
    rw [h5, h4, hψS, ← h4]
    exact T.toEquiv.symm_image_image S'
  have hψv : ∀ i, ∀ᶠ z in 𝓝 (v i), (T.trans ψ₀).trans T.symm z = z + (v' i - v i) := fun i => by
    have h4 : Tendsto (fun z : ℂ => z - c) (𝓝 (v i)) (𝓝 (v i - c)) :=
      (continuous_sub_right _).tendsto _
    filter_upwards [h4.eventually (hv i (hm i))] with z hz
    rw [hψz, hz]
    ring
  obtain ⟨φ, hφ, hφS, hφv, hφψ⟩ := exists_isOrientedDiffeo_discs hS.pos hS'.pos hS.mem_iff
    hS'.mem_iff hS.disjoint hS'.disjoint hψ hψS' hψv
  refine ⟨φ, hφ, ⟨(Icc (c - r) (c + r) ×ℂ Icc (μ / 2) (1 - μ / 2)) ∪
    ⋃ i, (closedBall (v i) (2 * ρ i) ∪ closedBall (v' i) (2 * ρ' i)), union_subset (fun z hz => ?_)
      (iUnion_subset fun i => union_subset (hS.subset i) (hS'.subset i)),
    (isCompact_Icc.reProdIm isCompact_Icc).union (isCompact_iUnion fun i =>
      (isCompact_closedBall _ _).union (isCompact_closedBall _ _)), fun z hz => ?_⟩, hφS, hφv⟩
  · obtain ⟨h4, h5⟩ := hz
    exact mem_interior_standardBox.2 ⟨⟨by linarith [h4.1], by linarith [h4.2]⟩, by linarith [h5.1],
      by linarith [h5.2]⟩
  · by_contra hne
    rcases hφψ z hne with h4 | h4
    · rw [hψz] at h4
      obtain ⟨h5, h6, h7⟩ := hbox (z - c) fun h5 => h4 (by rw [h5, sub_add_cancel])
      rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h5
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h6 h7
      exact hz (.inl ⟨⟨by linarith, by linarith⟩, h6.le, h7.le⟩)
    · exact hz (.inr (mem_iUnion.2 h4))

end Checks.BoxTangle
