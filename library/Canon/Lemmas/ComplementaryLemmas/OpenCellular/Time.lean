/-
Smooth parametrisations of an interval as diffeomorphisms of `[0, 1]`.
-/
import Canon.Lemmas.Clasper.ArcReparam
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Parametrisations of an interval

## Main results

* `ComplementaryLemmas.OpenCellular.exists_diffeomorph_mul_eq`: a smooth function on `[0, 1]` that vanishes
  at `0` and has positive derivative is a multiple of a diffeomorphism of `[0, 1]`.
-/

open Set Clasper
open scoped Manifold ContDiff

namespace ComplementaryLemmas.OpenCellular

/-- A smooth function `g` on `[0, 1]` with `g 0 = 0` and positive derivative is `g 1` times a
diffeomorphism of `[0, 1]` that fixes `0`. -/
theorem exists_diffeomorph_mul_eq {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Icc 0 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin g (Icc 0 1) t) (h0 : g 0 = 0) :
    ∃ φ : unitInterval ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ unitInterval, φ 0 = 0 ∧ ∀ t, g 1 * φ t = g t := by
  have hmono : StrictMonoOn g (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hg.continuousOn fun t ht => by
      rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 ht)]
      exact hd t (interior_subset ht)
  have hg1 : 0 < g 1 := h0 ▸ hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    zero_lt_one
  obtain ⟨G, hG, hGg⟩ := exists_contDiff_eqOn_Icc zero_lt_one hg
  have hGd := hG.differentiable (by simp)
  have hd' : ∀ t : unitInterval, 0 < deriv G t := fun t => by
    rw [← hGd.differentiableAt.derivWithin (uniqueDiffOn_Icc_zero_one t t.2),
      derivWithin_congr hGg (hGg t.2)]
    exact hd t t.2
  have hα : ∀ t : unitInterval, mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s : unitInterval => g 1 * s) t ≠ 0 :=
    fun t h => by
      have h1 := mfderiv_comp_subtypeVal_Icc_one (g := fun s => g 1 * s) t (by fun_prop)
      rw [h, deriv_const_mul_field, deriv_id'', mul_one] at h1
      exact hg1.ne h1
  have hβ : ∀ t : unitInterval, mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s : unitInterval => G s) t ≠ 0 :=
    fun t h => by
      have h1 := mfderiv_comp_subtypeVal_Icc_one t hGd.differentiableAt
      rw [h] at h1
      exact (hd' t).ne h1
  have hr : range (fun t : unitInterval => G t) = range fun t : unitInterval => g 1 * (t : ℝ) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      have h1 := hmono.monotoneOn (left_mem_Icc.2 zero_le_one) t.2 t.2.1
      have h2 := hmono.monotoneOn t.2 (right_mem_Icc.2 zero_le_one) t.2.2
      rw [h0] at h1
      exact ⟨⟨g t / g 1, div_nonneg h1 hg1.le, (div_le_one hg1).2 h2⟩,
        (mul_div_cancel₀ _ hg1.ne').trans (hGg t.2).symm⟩
    · rintro _ ⟨t, rfl⟩
      obtain ⟨s, hs, hst⟩ := intermediate_value_Icc zero_le_one hg.continuousOn
        ⟨h0.trans_le (mul_nonneg hg1.le t.2.1), mul_le_of_le_one_right hg1.le t.2.2⟩
      exact ⟨⟨s, hs⟩, (hGg hs).trans hst⟩
  obtain ⟨φ, hφ, h⟩ := exists_diffeomorph_Icc_of_range_eq (I := 𝓘(ℝ, ℝ))
    (α := fun t : unitInterval => g 1 * t) (β := fun t : unitInterval => G t)
    ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_subtypeVal_Icc)
    (hG.contMDiff.comp contMDiff_subtypeVal_Icc)
    (fun s t h => Subtype.ext (mul_left_cancel₀ hg1.ne' h))
    (fun s t h => Subtype.ext (hmono.injOn s.2 t.2 ((hGg s.2).symm.trans (h.trans (hGg t.2)))))
    hα hβ hr (by simp [hGg (left_mem_Icc.2 zero_le_one), h0])
  exact ⟨φ, hφ, fun t => ((h t).symm.trans (hGg t.2))⟩

end ComplementaryLemmas.OpenCellular
