/-
Sard's theorem for smooth maps from a finite-dimensional space to the circle.
-/
import Canon.Lemmas.Analysis.CircleValued
import Canon.Lemmas.Analysis.Sard

/-!
# Sard's theorem for circle-valued maps

A map from a finite-dimensional real normed space to the circle `ℝ / p` that has smooth real
lifts near the points of a set `Ω` (`AddCircle.HasSmoothLiftsOn`) has few critical values on `Ω`:
countably many of the local lifts cover `Ω`, the critical values of each of them form a null set
by Sard's theorem for real functions (`Sard.volume_image_setOf_fderiv_eq_zero`), and the real
numbers whose class is a critical value are the translates of these by the multiples of `p`.

## Main results

* `AddCircle.ae_isRegularValueOn`: the class of almost every real number is a regular value.
* `AddCircle.exists_mem_isRegularValueOn`: every non-empty open subset of the circle contains a
  regular value.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

universe u

namespace AddCircle

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {p : ℝ}

/-- **Sard's theorem for circle-valued maps.**  Let `ψ` be a map from a finite-dimensional real
normed space to the circle `ℝ / p` that is smooth on a set `Ω`.  Then the class of almost every
real number is a regular value of `ψ` on `Ω`. -/
theorem ae_isRegularValueOn {ψ : E → AddCircle p} {Ω : Set E} (hψ : HasSmoothLiftsOn ψ Ω) :
    ∀ᵐ c : ℝ, IsRegularValueOn ψ Ω (c : AddCircle p) := by
  choose! V hVo hxV G hG hGψ using hψ
  obtain ⟨t, htΩ, ht, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := V) (s := Ω)
    fun z hz => mem_nhdsWithin_of_mem_nhds ((hVo z hz).mem_nhds (hxV z hz))
  rw [ae_iff]
  have hnull : volume (⋃ z ∈ t, ⋃ k : ℤ, (fun c : ℝ => c + k • p) ''
      (G z '' {x | x ∈ V z ∧ fderiv ℝ (G z) x = 0})) = 0 := by
    refine (measure_biUnion_null_iff ht).2 fun z hz => measure_iUnion_null fun k => ?_
    rw [image_add_right, measure_preimage_add_right]
    exact Sard.volume_image_setOf_fderiv_eq_zero (hVo z (htΩ hz)) (hG z (htΩ hz))
  refine measure_mono_null (fun c hc => ?_) hnull
  by_contra hcon
  refine hc fun x hxΩ hxc U f hU hxU hf hfψ hfx => hcon ?_
  obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.1 (hcov hxΩ)
  have hzΩ : z ∈ Ω := htΩ hzt
  -- the lift `G z` has the differential of `f` at `x`, and `c` is a translate of its value
  have hderiv : fderiv ℝ (G z) x = 0 := by
    rw [← hfx]
    exact fderiv_eq_of_lifts (hVo z hzΩ) hxz (hG z hzΩ) (hGψ z hzΩ) hU hxU hf hfψ
  have hcx : (c : AddCircle p) = G z x := by rw [← hxc, hGψ z hzΩ x hxz]
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 hcx)
  refine mem_iUnion₂.2 ⟨z, hzt, mem_iUnion.2 ⟨k, G z x, ⟨x, ⟨hxz, hderiv⟩, rfl⟩, ?_⟩⟩
  simp only [hk]
  ring

/-- **Sard's theorem for circle-valued maps.**  A map from a finite-dimensional real normed
space to the circle `ℝ / p` that is smooth on a set `Ω` has a regular value on `Ω` in every
non-empty open subset of the circle. -/
theorem exists_mem_isRegularValueOn {ψ : E → AddCircle p} {Ω : Set E}
    (hψ : HasSmoothLiftsOn ψ Ω) {I : Set (AddCircle p)} (hI : IsOpen I) (hIne : I.Nonempty) :
    ∃ c ∈ I, IsRegularValueOn ψ Ω c := by
  have hJ : IsOpen (((↑) : ℝ → AddCircle p) ⁻¹' I) := hI.preimage (AddCircle.continuous_mk' p)
  have hJne : (((↑) : ℝ → AddCircle p) ⁻¹' I).Nonempty := by
    obtain ⟨c, hc⟩ := hIne
    obtain ⟨c₀, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact ⟨c₀, hc⟩
  obtain ⟨c₀, hc₀, hreg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hJ.measure_pos volume hJne).ne' (ae_restrict_of_ae (ae_isRegularValueOn hψ))
  exact ⟨c₀, hc₀, hreg⟩

end AddCircle

