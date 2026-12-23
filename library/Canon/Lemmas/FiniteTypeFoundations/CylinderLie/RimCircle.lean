/-
The rim of the standard surface as an embedded circle.
-/
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.SurfaceBoundary
import Canon.Lemmas.FiniteTypeFoundations.CobordismEnds
import Canon.Lemmas.FundamentalGroup.FreeLoopBased

/-!
# The boundary circle of `F_g`

The rim of the square passes once through every boundary point of `F_g`, so it is an embedded
circle.

## Main results

* `FiniteTypeFoundations.SurfaceBoundary.range_rimLoop`: the rim is the boundary.
* `FiniteTypeFoundations.SurfaceBoundary.exists_rimCircle`: the rim, run anticlockwise, as an
  embedding of the circle.
-/

open Set TopManifold
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations.SurfaceBoundary

variable {g : ℕ}

/-- The point of the rim at time `t`, run clockwise. -/
theorem rimLoop_apply (t : I) : (rimLoop g t : Space) =
    if (t : ℝ) ≤ 1 / 4 then !₂[-4 * (t : ℝ), -1, 0]
    else if (t : ℝ) ≤ 1 / 2 then !₂[-1, 8 * (t : ℝ) - 3, 0]
    else if (t : ℝ) ≤ 3 / 4 then !₂[8 * (t : ℝ) - 5, 1, 0]
    else if (t : ℝ) ≤ 7 / 8 then !₂[1, 13 - 16 * (t : ℝ), 0]
    else !₂[8 - 8 * (t : ℝ), -1, 0] := by
  have seg : ∀ (x y : standardSurface g) h (t : I), (segPath x y h t : Space) =
    (1 - (t : ℝ)) • (x : Space) + (t : ℝ) • (y : Space) := fun _ _ _ _ => rfl
  rw [rimLoop]
  simp only [Path.trans_apply]
  split_ifs <;> first | (exfalso; linarith) | skip
  all_goals
    rw [seg]
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [corner, surfaceBasepoint]
  all_goals ring

/-- The rim passes through no point twice. -/
theorem eq_or_of_rimLoop_eq {s t : I} (h : rimLoop g s = rimLoop g t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have h0 := congrArg (fun p : standardSurface g => (p : Space) 0) h
  have h1 := congrArg (fun p : standardSurface g => (p : Space) 1) h
  simp only [rimLoop_apply] at h0 h1
  have hs := s.2
  have ht := t.2
  rw [Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff,
    Icc.coe_zero, Icc.coe_one]
  split_ifs at h0 h1 <;> simp at h0 h1 <;>
    first
    | (left; linarith)
    | (exfalso; linarith [hs.1, hs.2, ht.1, ht.2])
    | (right; left; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2])
    | (right; right; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2])

/-- **The rim is the boundary of `F_g`.** -/
theorem range_rimLoop : range (rimLoop g) = boundary 2 (standardSurface g) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    have ht := t.2
    rw [boundary_standardSurface, mem_ofPred_eq, rimLoop_apply]
    split_ifs
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_mul, abs_neg, abs_of_nonneg ht.1,
        abs_one]
      exact max_eq_right (by norm_num; linarith)
    · simpa [abs_le] using ⟨by linarith, by linarith⟩
    · simpa [abs_le] using ⟨by linarith, by linarith⟩
    · simpa [abs_le] using ⟨by linarith, by linarith⟩
    · simpa [abs_le] using ⟨by linarith [ht.2], by linarith⟩
  · intro hx
    have h2 := apply_two_of_mem_boundary hx
    rw [boundary_standardSurface, mem_ofPred_eq] at hx
    have h0 := abs_le.1 (x.2.1 : |(x : Space) 0| ≤ 1)
    have h1 := abs_le.1 (x.2.2.1 : |(x : Space) 1| ≤ 1)
    have key : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1), ((rimLoop g ⟨t, ht⟩ : Space) 0 = (x : Space) 0 ∧
        (rimLoop g ⟨t, ht⟩ : Space) 1 = (x : Space) 1 ∧ (rimLoop g ⟨t, ht⟩ : Space) 2 = 0) →
        x ∈ range (rimLoop g) := fun t ht h => ⟨⟨t, ht⟩, Subtype.ext (PiLp.ext fun k => by
      fin_cases k
      · exact h.1
      · exact h.2.1
      · exact h.2.2.trans h2.symm)⟩
    rcases max_choice |(x : Space) 0| |(x : Space) 1| with e | e <;> rw [e] at hx <;>
      rcases eq_or_eq_neg_of_abs_eq hx with e | e
    · refine key ((13 - (x : Space) 1) / 16) ⟨by linarith, by linarith⟩ ?_
      rw [rimLoop_apply]
      split_ifs <;> first | (exfalso; linarith) | skip
      · simp [e]; constructor <;> linarith
      · simp [e]; linarith
    · refine key (((x : Space) 1 + 3) / 8) ⟨by linarith, by linarith⟩ ?_
      rw [rimLoop_apply]
      split_ifs <;> first | (exfalso; linarith) | skip
      · simp [e]; constructor <;> linarith
      · simp [e]; linarith
    · refine key (((x : Space) 0 + 5) / 8) ⟨by linarith, by linarith⟩ ?_
      rw [rimLoop_apply]
      split_ifs <;> first | (exfalso; linarith) | skip
      · simp [e]; constructor <;> linarith
      · simp [e]; linarith
    · rcases le_or_gt ((x : Space) 0) 0 with hn | hn
      · refine key (-(x : Space) 0 / 4) ⟨by linarith, by linarith⟩ ?_
        rw [rimLoop_apply]
        split_ifs <;> first | (exfalso; linarith) | skip
        simp [e]; linarith
      · refine key (1 - (x : Space) 0 / 8) ⟨by linarith, by linarith⟩ ?_
        rw [rimLoop_apply]
        split_ifs <;> first | (exfalso; linarith) | skip
        · simp [e]; constructor <;> linarith
        · simp [e]; linarith

/-- **The rim as a circle**, run anticlockwise seen from above. -/
theorem exists_rimCircle (g : ℕ) : ∃ γ : C(Circle, standardSurface g), Function.Injective γ ∧
    range γ = boundary 2 (standardSurface g) ∧
    ∀ t : I, γ (Circle.exp (2 * Real.pi * t)) = (rimLoop g).symm t := by
  obtain ⟨γ, hγ⟩ := FundamentalGroup.exists_circleMap (rimLoop g).symm
  refine ⟨γ, fun z w h => ?_, ?_, hγ⟩
  · obtain ⟨s, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
    obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq w
    rw [hγ, hγ] at h
    rcases eq_or_of_rimLoop_eq h with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [unitInterval.symm_inj.1 h]
    · rw [unitInterval.symm_eq_zero.1 h, unitInterval.symm_eq_one.1 h']
      simp
    · rw [unitInterval.symm_eq_one.1 h, unitInterval.symm_eq_zero.1 h']
      simp
  · rw [← range_rimLoop]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨s, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
      exact ⟨unitInterval.symm s, (hγ s).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨_, (hγ (unitInterval.symm s)).trans (by simp)⟩

end FiniteTypeFoundations.SurfaceBoundary

end
