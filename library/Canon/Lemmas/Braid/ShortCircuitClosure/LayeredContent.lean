/-
A layered form of the doubled word of a pure word is a content of the box.
-/
import Canon.Lemmas.Braid.ShortCircuitClosure.Model

/-!
# The layered form of a pure word in the box

For a pure word `v` on `k + 1` strands there is a layer profile for which the layered form of the
doubled word of `v` (`Braid.layered`) carries `v` in the box of the braids on `2 * k + 1` strands
in the sense of `Braid.ShortCircuitClosure.IsBoxContent`
(`Braid.ShortCircuitClosure.exists_isBoxContent_layered`): the time runs from `0` to `1` while
the depth runs from `1 / 3` to `2 / 3`, the braid is squeezed by the factor `1 / 4`, and the
layers of the even and of the odd strands are pushed apart by `1 / 4` each while the depth is
between `1 / 6` and `5 / 6`.
-/

open scoped ContDiff

namespace Braid.ShortCircuitClosure

/-- **A pure word has a layered form that is a content of the box.**  For a word `v` whose
strands end where they begin there are a thickness `c`, a change of time `σ` and depths `α`,
`β` of the two layers that form a layer profile with the even strands behind the odd ones, such
that the layered form of the doubled word of `v` carries `v` in the box at the time `σ`. -/
theorem exists_isBoxContent_layered {k : ℕ} (v : List (Fin (k + 1 - 1) × Bool))
    (hv : strandPerm v = 1) :
    ∃ (c : ℝ) (σ α β : ℝ → ℝ), IsLayerProfile true c σ α β ∧
      IsBoxContent v σ (layered v c σ α β) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → ℝ, ∀ s, σ s = Real.smoothTransition (3 * s - 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ → ℝ, ∀ s,
      χ s = Real.smoothTransition (6 * s) * Real.smoothTransition (6 - 6 * s) :=
    ⟨_, fun _ => rfl⟩
  have hσc : ContDiff ℝ ∞ σ := by
    rw [funext hσ]
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hχc : ContDiff ℝ ∞ χ := by
    rw [funext hχ]
    exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hσ0 : ∀ s, s ≤ 0 → σ s = 0 := fun s hs => by
    rw [hσ, Real.smoothTransition.zero_of_nonpos (by linarith)]
  have hσ1 : ∀ s, 1 ≤ s → σ s = 1 := fun s hs => by
    rw [hσ, Real.smoothTransition.one_of_one_le (by linarith)]
  have h : IsLayerProfile true (1 / 4 : ℝ) σ
      (fun s => (bif true then (1 / 4 : ℝ) else -(1 / 4)) * χ s)
      fun s => (bif true then -(1 / 4 : ℝ) else 1 / 4) * χ s := by
    refine IsLayerProfile.of_bump true (by norm_num) (by norm_num) (by norm_num) hσc hχc
      (fun s hs => (hσ0 s hs).le) (fun s hs => (hσ1 s hs).ge) (fun s hs => ?_) (fun s => ?_)
      (fun s h0 h1 => ?_)
    · rcases hs with hs | hs
      · rw [hχ, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
      · rw [hχ, Real.smoothTransition.zero_of_nonpos (x := 6 - 6 * s) (by linarith), mul_zero]
    · rw [hχ]
      exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
        mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.le_one _)⟩
    · have h3 : 0 < 3 * s - 1 := by
        by_contra hle
        rw [hσ, Real.smoothTransition.zero_of_nonpos (not_lt.1 hle)] at h0
        exact lt_irrefl _ h0
      have h4 : 3 * s - 1 < 1 := by
        by_contra hle
        rw [hσ, Real.smoothTransition.one_of_one_le (not_lt.1 hle)] at h1
        exact lt_irrefl _ h1
      rw [hχ, Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have hperm : strandPerm (doubleWord true v) =
      strandPerm ([] : List (Fin (2 * k + 1 - 1) × Bool)) := by
    rw [strandPerm_nil]
    exact (strandPerm_doubleWord_eq_one_iff true v).2 hv
  refine ⟨_, _, _, _, h, BoxFamily.isBraidFamily_layered h hperm, hσc, hσ0, hσ1,
    fun s => by rw [hσ]; exact Real.smoothTransition.le_one _, fun a s => ?_,
    fun q s => ?_, fun a b s hab hre => ?_, fun a q s hre => ?_,
    fun s => BoxFamily.injective_layered h v s⟩
  · rw [layered_evenStrand]
  · rw [layered_oddStrand]
  · exact BoxFamily.layered_evenStrand_im_sub_mul_pos h.pos v _ _ _ hab s hre
  · have h1 := BoxFamily.layered_im_lt_of_re_eq h v a q s hre
    rwa [if_pos rfl] at h1

end Braid.ShortCircuitClosure
