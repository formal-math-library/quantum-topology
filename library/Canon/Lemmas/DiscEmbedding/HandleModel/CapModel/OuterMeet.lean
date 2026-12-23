/-
Where the planar part of a cap model meets the kinky handles about the rows.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Outer
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.OuterEdge

/-!
# Where the planar part of a cap model meets the kinky handles

A thin fibre over a point outside the fills is on the kinky handle in the plumbed disc about a
row only over its outline: if it is near a preimage of the double point it is read in the chart of
that row on the circle about it.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_rowMove_eq_of_rowPlumbing_eq`: the reading.
-/

open Set Metric Complex

noncomputable section

namespace DiscEmbedding.PlumbedDiscs.CornerPlan

open CapModel StageHandle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)} {R e : ℝ}

/-- **The reading of a thin point which is in the plumbed disc about a row:** its place is in the
window, over the same place or over one of the two end discs. -/
theorem exists_rowMove_eq_of_rowPlumbing_eq (he : 0 < e) (h6 : 6 * e ≤ R) (hR : R ≤ P.scale)
    (hrow : P.RowsIn R) (h : pq ∈ C.pairs) (r : Bool) {y v : ℂ} (hy : ‖y‖ ≤ 1)
    (hv : ‖v‖ < C.radius)
    (hthin : ∀ pq' ∈ C.pairs, pq'.1.1 = pq.1.1 → ‖y - pq'.1.2‖ < C.radius ∨
      ‖y - pq'.2.2‖ < C.radius → ‖v‖ ≤ e)
    {z : ℂ × ℂ} (hz : z ∈ closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1)
    (heq : C.toFun pq.1.1 (y, v) = P.rowPlumbing pq e r z) :
    ∃ x : ℂ, ‖x‖ ≤ 6 ∧ y = P.move pq.1.1 (rowMove (P.start pq) P.scale P.len e x) ∧ ‖v‖ ≤ e ∧
      (x = z.1 ∨ ∃ u : ℂ, ‖u‖ ≤ 1 ∧ (x = -4 + u ∨ x = 4 + u)) := by
  obtain ⟨ht, htr, hlen⟩ := P.scale_pos
  have h6t : 6 * e ≤ P.scale := h6.trans hR
  obtain ⟨hz1, hz2⟩ := hz
  rw [mem_closedBall_zero_iff] at hz1 hz2
  set F := e • (rowTwist r (rowCoord P.scale P.len e z.1.re / P.scale) * sheetFlip r z.2)
  have hF : ‖F‖ ≤ e := by
    rw [norm_smul, norm_mul, norm_rowTwist, PlumbedDiscs.norm_sheetFlip, one_mul,
      Real.norm_of_nonneg he.le]
    exact mul_le_of_le_one_right he.le hz2
  obtain ⟨σ, hσ, b, hb, hrm⟩ :=
    rowMove_mem he h6t hlen.le (P.start pq) (hz1.trans (by norm_num))
  set X := P.move pq.1.1 (rowMove (P.start pq) P.scale P.len e z.1) with hXdef
  have hX : ‖X‖ ≤ 1 := by
    obtain ⟨⟨c1, c2⟩, -, -⟩ := P.rowCoord_mem he h6t hz1
    have hi : |e * z.1.im| ≤ R := by
      rw [abs_mul, abs_of_pos he]
      exact (mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans hz1) he.le).trans (by linarith)
    rw [hXdef, rowMove]
    set c := rowCoord P.scale P.len e z.1.re
    by_cases hc : c ∈ Icc 0 P.len
    · exact hrow pq h c hc _ hi
    simp only [mem_Icc, not_and_or, not_le] at hc
    rcases hc with hc | hc
    · have hs8 : ‖(c : ℂ) + ((e * z.1.im : ℝ) : ℂ) * I‖ < 8 * P.scale :=
        (norm_add_mul_I_le _ _).trans_lt (by rw [abs_of_neg hc]; linarith)
      rw [P.move_fst pq h _ hs8]
      exact mem_closedBall_zero_iff.1 (add_mem_closedBall_fst h (hs8.trans_le htr))
    · have hs8 : ‖((c - P.len : ℝ) : ℂ) + ((e * z.1.im : ℝ) : ℂ) * I‖ < 8 * P.scale :=
        (norm_add_mul_I_le _ _).trans_lt (by rw [abs_of_pos (by linarith)]; linarith)
      rw [show P.start pq + ((c : ℂ) + ((e * z.1.im : ℝ) : ℂ) * I) = P.start pq + P.len +
        (((c - P.len : ℝ) : ℂ) + ((e * z.1.im : ℝ) : ℂ) * I) by push_cast; ring,
        P.move_snd pq h _ hs8]
      exact mem_closedBall_zero_iff.1 (add_mem_closedBall_snd h (hs8.trans_le htr))
  have hFr : ‖F‖ < C.radius := by linarith
  obtain ⟨-, e1, e2⟩ | ⟨pq', h', ⟨i1, i2, hy', hX'⟩ | ⟨i1, i2, hX', hy'⟩⟩ :=
    C.eq_cases (mem_closedBall_zero_iff.2 hy) (mem_closedBall_zero_iff.2 hX) hv hFr heq
  · exact ⟨z.1, hz1, e1, e2 ▸ hF, Or.inl rfl⟩
  all_goals
    have hi : pq'.1.1 = pq.1.1 := (P.self pq' h').trans (by first | exact i2 | exact i1)
    have hy0 : ‖y - pq'.1.2‖ < C.radius ∨ ‖y - pq'.2.2‖ < C.radius := by
      first
        | exact Or.inl (by rw [hy', add_sub_cancel_left, PlumbedDiscs.norm_sheetFlip]; exact hFr)
        | exact Or.inr (by rw [hy', add_sub_cancel_left, PlumbedDiscs.norm_sheetFlip]; exact hFr)
    have hve : ‖v‖ ≤ e := hthin pq' h' hi hy0
    -- the other end is in the window of `pq`, so the pair is `pq`
    have hv8 : ‖sheetFlip (C.sign pq') v‖ < 8 * P.scale := by
      rw [PlumbedDiscs.norm_sheetFlip]
      linarith
    have hvre : |(sheetFlip (C.sign pq') v).re| ≤ P.scale :=
      (abs_re_le_norm _).trans (by rw [PlumbedDiscs.norm_sheetFlip]; linarith)
    obtain ⟨v1, v2⟩ := abs_le.1 hvre
  · rw [← P.move_snd pq' h' _ hv8, hi] at hX'
    have hinj := P.injective _ hX'
    rw [hrm] at hinj
    obtain rfl : pq = pq' := P.eq_of_window h h' hi.symm
      (σ := σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      (σ' := P.len + (sheetFlip (C.sign pq') v).re) ⟨by linarith, by linarith⟩ (by
        have := congrArg Complex.re hinj
        simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
          add_zero] at this
        linarith)
    have hu : ‖sheetFlip (C.sign pq) (e⁻¹ • F)‖ ≤ 1 := by
      rw [PlumbedDiscs.norm_sheetFlip, norm_smul, norm_inv, Real.norm_of_nonneg he.le,
        inv_mul_le_iff₀ he, mul_one]
      exact hF
    refine ⟨-4 + sheetFlip (C.sign pq) (e⁻¹ • F), (norm_add_le _ _).trans ?_, ?_, hve,
      Or.inr ⟨_, hu, Or.inl rfl⟩⟩
    · rw [norm_neg, Complex.norm_ofNat]
      linarith
    · rw [(P.move_rowMove_ends h he h6t hu).1, hy']
      congr 1
      cases C.sign pq <;> simp [sheetFlip, Complex.real_smul, he.ne']
  · rw [← P.move_fst pq' h' _ hv8, hi] at hX'
    have hinj := P.injective _ hX'
    rw [hrm] at hinj
    obtain rfl : pq = pq' := P.eq_of_window h h' hi.symm
      (σ := σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      (σ' := (sheetFlip (C.sign pq') v).re) ⟨by linarith, by linarith⟩ (by
        have := congrArg Complex.re hinj
        simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
          add_zero] at this
        linarith)
    have hu : ‖sheetFlip (C.sign pq) (e⁻¹ • F)‖ ≤ 1 := by
      rw [PlumbedDiscs.norm_sheetFlip, norm_smul, norm_inv, Real.norm_of_nonneg he.le,
        inv_mul_le_iff₀ he, mul_one]
      exact hF
    refine ⟨4 + sheetFlip (C.sign pq) (e⁻¹ • F), (norm_add_le _ _).trans ?_, ?_, hve,
      Or.inr ⟨_, hu, Or.inr rfl⟩⟩
    · rw [Complex.norm_ofNat]
      linarith
    · rw [(P.move_rowMove_ends h he h6t hu).2, hy']
      congr 1
      cases C.sign pq <;> simp [sheetFlip, Complex.real_smul, he.ne']

end DiscEmbedding.PlumbedDiscs.CornerPlan
