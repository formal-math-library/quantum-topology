/-
Maps of space that rest off two bands of times.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Shapes

/-!
# Maps that rest off the bands

A continuous injective map of space that is the identity off the two bands of times
`|T - 1/2| ∈ [p, q]` fixes the ends of the bands and carries the inside of each band into itself.

## Main results

* `FurtherProofs.Orbifold.bandMap_fixed`: the ends are fixed with the outside.
* `FurtherProofs.Orbifold.bandMap_mem`: each band is kept.
* `FurtherProofs.Orbifold.bandMap_mem_iff`: nothing else comes into a band.
-/

open Set Filter Function Topology RibbonGraphB

noncomputable section

namespace FurtherProofs.Orbifold

variable {M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {p q : ℝ}

/-- **The ends of the bands are fixed.** -/
theorem bandMap_fixed (hc : Continuous M) (hpq : p < q) (hp : 0 < p)
    (hid : ∀ y : ℝ × ℝ × ℝ, |y.2.2 - 1 / 2| ∉ Icc p q → M y = y)
    {y : ℝ × ℝ × ℝ} (hy : |y.2.2 - 1 / 2| ∉ Ioo p q) : M y = y := by
  by_cases h : |y.2.2 - 1 / 2| ∈ Icc p q
  swap
  · exact hid y h
  have hend : |y.2.2 - 1 / 2| = p ∨ |y.2.2 - 1 / 2| = q := by
    rcases h.1.lt_or_eq with h₁ | h₁
    · rcases h.2.lt_or_eq with h₂ | h₂
      · exact absurd ⟨h₁, h₂⟩ hy
      · exact .inr h₂
    · exact .inl h₁.symm
  -- a segment of the line in time that leaves the band
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ), |y.2.2 + σ * s - 1 / 2| ∉ Icc p q := by
    have hlt : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s < p :=
      Eventually.and self_mem_nhdsWithin ((eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds)
    rcases hend with e | e <;> rcases le_total (1 / 2) y.2.2 with o | o
    · refine ⟨-1, hlt.mono fun s hs hm => ?_⟩
      rw [abs_of_nonneg (by linarith)] at e
      rw [abs_of_nonneg (by linarith [hs.2])] at hm
      linarith [hm.1, hs.1]
    · refine ⟨1, hlt.mono fun s hs hm => ?_⟩
      rw [abs_of_nonpos (by linarith)] at e
      rw [abs_of_nonpos (by linarith [hs.2])] at hm
      linarith [hm.1, hs.1]
    · refine ⟨1, hlt.mono fun s hs hm => ?_⟩
      rw [abs_of_nonneg (by linarith)] at e
      rw [abs_of_nonneg (by linarith [hs.1])] at hm
      linarith [hm.2, hs.1]
    · refine ⟨-1, hlt.mono fun s hs hm => ?_⟩
      rw [abs_of_nonpos (by linarith)] at e
      rw [abs_of_nonpos (by linarith [hs.1])] at hm
      linarith [hm.2, hs.1]
  set line : ℝ → ℝ × ℝ × ℝ := fun s => (y.1, y.2.1, y.2.2 + σ * s)
  have hl : Continuous line := by fun_prop
  have h₀ : line 0 = y := by simp [line]
  have t₁ : Tendsto (fun s => M (line s)) (𝓝[>] 0) (𝓝 (M y)) := by
    simpa [h₀, Function.comp_def] using ((hc.comp hl).tendsto 0).mono_left nhdsWithin_le_nhds
  have t₂ : Tendsto (fun s => M (line s)) (𝓝[>] 0) (𝓝 y) := by
    refine Tendsto.congr' (hσ.mono fun s hs => (hid (line s) hs).symm) ?_
    simpa [h₀] using (hl.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique t₁ t₂

/-- **Each band is kept.** -/
theorem bandMap_mem (hc : Continuous M) (hi : Injective M) (hpq : p < q) (hp : 0 < p)
    (hid : ∀ y : ℝ × ℝ × ℝ, |y.2.2 - 1 / 2| ∉ Icc p q → M y = y)
    {c : Bool} {y : ℝ × ℝ × ℝ} (hy : sheetTime c y.2.2 ∈ Ioo p q) :
    sheetTime c (M y).2.2 ∈ Ioo p q := by
  have habs : ∀ T, |sheetTime c T| = |T - 1 / 2| := fun T => by
    cases c <;> simp [sheetTime, outward, abs_sub_comm]
  set f : ℝ → ℝ := fun s => sheetTime c (M (y.1, y.2.1, 1 / 2 + outward c * s)).2.2
  have hsheet : ∀ s, sheetTime c (1 / 2 + outward c * s) = s := fun s => by
    cases c <;> simp [sheetTime, outward]
  have hfc : Continuous f := by
    simp only [f, sheetTime]
    fun_prop
  have hin : ∀ s ∈ Ioo p q, |f s| ∈ Ioo p q := fun s hs => by
    by_contra hn
    simp only [f, habs] at hn
    have hfix := bandMap_fixed hc hpq hp hid hn
    have e := congrArg (fun z : ℝ × ℝ × ℝ => |z.2.2 - 1 / 2|) (hi hfix)
    simp only at e
    rw [e, ← habs, hsheet, abs_of_pos (hp.trans hs.1)] at hn
    exact hn hs
  have hfp : f p = p := by
    have := bandMap_fixed hc hpq hp hid (y := (y.1, y.2.1, 1 / 2 + outward c * p))
      (fun h => by rw [← habs, hsheet, abs_of_pos hp] at h; exact lt_irrefl _ h.1)
    simp only [f, this, hsheet]
  set s := sheetTime c y.2.2
  have hpos : 0 < f s := by
    by_contra hle
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hy.1.le hfc.continuousOn
      ⟨not_lt.1 hle, by rw [hfp]; exact hp.le⟩
    rcases hu.1.lt_or_eq with h | h
    · exact absurd (hin u ⟨h, hu.2.trans_lt hy.2⟩).1 (by rw [hu0, abs_zero]; exact hp.not_gt)
    · rw [← h, hfp] at hu0
      exact hp.ne' hu0
  have := hin s hy
  rw [abs_of_pos hpos] at this
  have e : (y.1, y.2.1, 1 / 2 + outward c * s) = y := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    cases c <;> simp [s, sheetTime, outward]
  simpa only [f, e] using this

/-- **Nothing else comes into a band.** -/
theorem bandMap_mem_iff (hc : Continuous M) (hi : Injective M) (hpq : p < q) (hp : 0 < p)
    (hid : ∀ y : ℝ × ℝ × ℝ, |y.2.2 - 1 / 2| ∉ Icc p q → M y = y) (y : ℝ × ℝ × ℝ) :
    |(M y).2.2 - 1 / 2| ∈ Ioo p q ↔ |y.2.2 - 1 / 2| ∈ Ioo p q := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hn
    exact hn (bandMap_fixed hc hpq hp hid hn ▸ h)
  · by_contra hn
    exact hn ((hi (bandMap_fixed hc hpq hp hid hn)).symm ▸ h)

end FurtherProofs.Orbifold

end
