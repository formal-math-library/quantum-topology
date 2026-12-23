/-
An isotopy of the plane between the two bends.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.Bends
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Shear

/-!
# The bend pushed down

Shears along the horizontals, each by a small part of the difference of the two bends, carry the
bend which the chart shows to the one below the insertion.  They move points only at the right of
`8 / 5` and below the field.

## Main results

* `DefectTQFT.FRS.exists_bendShear`: the isotopy.
-/

open Set Real Clasper
open scoped ContDiff Manifold

noncomputable section

namespace DefectTQFT.FRS

/-- The cut-off of the shears, `1` over the values of the bends. -/
def bendWindow (x : ℝ) : ℝ :=
  smoothStep (8 / 5) 2 x - smoothStep 8 9 x

theorem contDiff_bendWindow : ContDiff ℝ ∞ bendWindow :=
  (contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _)

theorem bendWindow_of_mem {x : ℝ} (h : x ∈ Icc (2 : ℝ) 8) : bendWindow x = 1 := by
  rw [bendWindow, smoothStep_of_ge (by norm_num) h.1, smoothStep_of_le (by norm_num) h.2]
  norm_num

theorem bendWindow_of_notMem {x : ℝ} (h : x ∉ Icc (8 / 5 : ℝ) 9) : bendWindow x = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · rw [bendWindow, smoothStep_of_le (by norm_num) h.le,
      smoothStep_of_le (by norm_num) (by linarith)]
    norm_num
  · rw [bendWindow, smoothStep_of_ge (by norm_num) (by linarith),
      smoothStep_of_ge (by norm_num) h.le]
    norm_num

/-- Off the levels at which the bends differ they are equal. -/
theorem slitBend_eq_chartBend {y : ℝ} (h : y ∉ Icc (-8 : ℝ) (1 - 53 / 10 * chartEps)) :
    slitBend y = chartBend y := by
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · rw [slitBend_of_le h.le, chartBend_of_le (by linarith [chartEps_le])]
  · rw [chartBend_of_ge h.le, slitBend_of_ge (by linarith [chartEps_le])]

/-- **The bend is pushed down** by an isotopy of the plane which moves no point at the left of
`8 / 5` or above the levels below the field at which the bends differ. -/
theorem exists_bendShear :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
      ψ.support ⊆ Icc (8 / 5) 9 ×ˢ Icc (-8) (1 - 53 / 10 * chartEps) ∧
      ∀ y, ψ.toFun 1 (chartBend y, y) = (slitBend y, y) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (8 / 5 : ℝ)) (b := 9)).exists_bound_of_continuousOn
    (contDiff_bendWindow.continuous_deriv (by simp)).continuousOn
  have hM' : ∀ x, |deriv bendWindow x| ≤ max M 0 := fun x => by
    by_cases hx : x ∈ Icc (8 / 5 : ℝ) 9
    · exact (hM x hx).trans (le_max_left _ _)
    · have hev : bendWindow =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with u hu
        exact bendWindow_of_notMem hu
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact le_max_right _ _
  obtain ⟨n, hn⟩ := exists_nat_gt (6 * max M 0)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  set d : ℝ → ℝ := fun y => (slitBend y - chartBend y) / n with hd
  have hds : ContDiff ℝ ∞ d :=
    (isBend_slitBend.contDiff.sub isBend_chartBend.contDiff).div_const _
  set g : ℝ × ℝ → ℝ := fun q => d q.2 * bendWindow q.1 with hg
  obtain ⟨φ, hφs, hφ, -⟩ := exists_shearX (g := g)
    ((hds.comp contDiff_snd).mul (contDiff_bendWindow.comp contDiff_fst))
    (isCompact_Icc.prod isCompact_Icc) (S := Icc (8 / 5) 9 ×ˢ Icc (-8) (1 - 53 / 10 * chartEps))
    (fun q hq => by
      rw [mem_prod, not_and_or] at hq
      rcases hq with h | h
      · simp only [hg, bendWindow_of_notMem h, mul_zero]
      · simp only [hg, hd, slitBend_eq_chartBend h, sub_self, zero_div, zero_mul])
    fun x y => by
      show -1 < deriv (fun x => d y * bendWindow x) x
      rw [deriv_const_mul _ (contDiff_bendWindow.differentiable (by simp) x)]
      have hb : |d y| ≤ 6 / n := by
        rw [hd, abs_div, abs_of_pos hn0]
        refine div_le_div_of_nonneg_right ?_ hn0.le
        obtain ⟨h1, h2⟩ := isBend_slitBend.mem y
        obtain ⟨h3, h4⟩ := isBend_chartBend.mem y
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have h1 : |d y * deriv bendWindow x| < 1 := by
        rw [abs_mul]
        refine (mul_le_mul hb (hM' x) (abs_nonneg _) (by positivity)).trans_lt ?_
        rw [div_mul_eq_mul_div, div_lt_one hn0]
        exact hn
      linarith [(abs_lt.1 h1).1]
  have key : ∀ j : ℕ, j ≤ n → ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
      ψ.support ⊆ Icc (8 / 5) 9 ×ˢ Icc (-8) (1 - 53 / 10 * chartEps) ∧
      ∀ y, ψ.toFun 1 (chartBend y, y) = (chartBend y + j * d y, y) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨SupportedIsotopy.refl, empty_subset _, fun y => by
        show (chartBend y, y) = _
        simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨ψ, hψs, hψ⟩ := ih (by lia)
      refine ⟨ψ.trans φ, ?_, fun y => ?_⟩
      · rw [SupportedIsotopy.trans_support]
        exact union_subset hψs hφs.subset
      · have hjn : (j : ℝ) ≤ n := by exact_mod_cast (show j ≤ n by lia)
        have hmem : chartBend y + j * d y ∈ Icc (2 : ℝ) 8 := by
          obtain ⟨h1, h2⟩ := isBend_slitBend.mem y
          obtain ⟨h3, h4⟩ := isBend_chartBend.mem y
          have hc : chartBend y + j * d y =
              (1 - j / n) * chartBend y + j / n * slitBend y := by
            simp only [hd]
            ring
          have ht : (j : ℝ) / n ≤ 1 := (div_le_one hn0).2 hjn
          have ht0 : (0 : ℝ) ≤ j / n := by positivity
          rw [hc]
          constructor <;> nlinarith
        rw [SupportedIsotopy.trans_toFun, hψ, hφ]
        refine Prod.ext ?_ rfl
        show chartBend y + j * d y + Real.smoothTransition 1 * g (_, _) = _
        rw [Real.smoothTransition.one_of_one_le le_rfl]
        simp only [hg, bendWindow_of_mem hmem]
        push_cast
        ring
  obtain ⟨ψ, hψs, hψ⟩ := key n le_rfl
  refine ⟨ψ, hψs, fun y => (hψ y).trans (Prod.ext ?_ rfl)⟩
  show chartBend y + n * d y = slitBend y
  simp only [hd]
  field_simp
  ring

end DefectTQFT.FRS
