/-
The time of a translate.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenLength
import Canon.Lemmas.FloerAnalysis.TR.TranslationAction

/-!
# The time of a translate

Translates of a map that is not constant tend to it only as their times tend to zero, as the
translations of the disc act properly on its orbit.  A clock reads the translates near the map at
its rate.

## Main results

* `FloerAnalysis.Orbits.tendsto_zero_of_tendsto_translate`: the times tend to zero.
* `FloerAnalysis.Orbits.IsClock.hasDerivAt_translate`: the rate along moving translates.
-/

open Metric Set Filter
open scoped Topology unitInterval

noncomputable section

namespace FloerAnalysis.Orbits

variable {X : Type*} [TopologicalSpace X]

/-- **Translates near a map are moved by short times.** -/
theorem tendsto_zero_of_tendsto_translate [T2Space X] {w : C(closedBall (0 : ℂ) 1, X)}
    (hw : ∃ z z', w z ≠ w z') {α : Type*} {l : Filter α} {τ : α → ℝ}
    (h : Tendsto (fun a => translate (τ a) w) l (𝓝 w)) : Tendsto τ l (𝓝 0) := by
  set M := range fun a => translate a w
  have hne : ∀ u ∈ M, ∃ z z', u z ≠ u z' := by
    rintro _ ⟨a, rfl⟩
    by_contra hc
    push Not at hc
    obtain ⟨z, z', hzz⟩ := hw
    have hwc : ∀ z z', w z = w z' := fun z z' => by
      have e : translate (-a) (translate a w) = w := by
        rw [translate_translate, add_neg_cancel, translate_zero]
      rw [← e, translate_eq_comp_diskShift]
      exact hc _ _
    exact hzz (hwc z z')
  have hinv : ∀ b, ∀ u ∈ M, u.comp (diskShift b) ∈ M := by
    rintro b _ ⟨a, rfl⟩
    exact ⟨a + b, by simp only [← translate_eq_comp_diskShift, translate_translate]⟩
  have hp := isProperMap_comp_diskShift hne hinv
  rw [tendsto_iff_ultrafilter]
  intro U hU
  set w₀ : M := ⟨w, 0, translate_zero w⟩
  obtain ⟨q, hq, hqU⟩ := hp.ultrafilter_le_nhds_of_tendsto (𝒰 := U.map fun a => (τ a, w₀))
    (y := (w₀, w₀)) (by
      rw [Ultrafilter.coe_map, tendsto_map'_iff]
      refine Tendsto.prodMk_nhds (tendsto_subtype_rng.2 ?_) tendsto_const_nhds
      refine ((h.mono_left hU).congr fun a => ?_)
      exact translate_eq_comp_diskShift (τ a) w)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hq
  have h0 : q.1 = 0 := by
    have h1' := congrArg Subtype.val h1
    simp only at h1' h2
    rw [h2] at h1'
    exact eq_zero_of_comp_diskShift_eq hw h1'
  rw [Ultrafilter.coe_map] at hqU
  rw [← h0]
  exact ((continuous_fst.tendsto q).comp hqU).congr fun _ => rfl

/-- **The rate of a clock along moving translates.** -/
theorem IsClock.hasDerivAt_translate {w : C(closedBall (0 : ℂ) 1, X)} {G G' : C(ℝ × I, X) → ℝ}
    (hG : IsClock w G G') {τ : ℝ → ℝ} {θ : ℝ} (hτ : HasDerivAt τ θ 0) (hτ0 : τ 0 = 0) :
    HasDerivAt (fun a => G (arcForm (translate (τ a) w))) (G' (arcForm w) * θ) 0 := by
  have h := (hG.hasDerivAt (arcForm w) (τ 0)).comp 0 hτ
  rw [hτ0, shiftForm_zero] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun a => by
    simp only [Function.comp_apply, arcForm_translate])

end FloerAnalysis.Orbits
