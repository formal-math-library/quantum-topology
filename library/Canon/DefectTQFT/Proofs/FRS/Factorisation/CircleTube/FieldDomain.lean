/-
Where the picture of a sheet that is cut meets the column.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.ColumnDrawing
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PictureTails

/-!
# The picture of a sheet that is cut in the domain of the pulls

The picture of a sheet that is cut is given over less than a turn of the core, where it meets the
slab of the column the pulls are given by their formulas, and so they are at its coupons.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.Horseshoe.mem_pullDomain`: points of the slab near the core or in the planes
  of the poles.
* `DefectTQFT.FRS.fieldPicture_domain`: the picture of a sheet that is cut.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Real
open DGGPR.Spanning (columnSlab)

noncomputable section

universe v u

namespace DefectTQFT.FRS

open Net (Plane)

namespace Horseshoe

/-- The turns across undone move a point either not at all or within `3 / 5` of a vertical. -/
theorem abs_spiralsUndo_fst_le (p : ℝ × ℝ × ℝ) :
    |(spiralsUndo p).1| ≤ max |p.1| (3 / 5) := by
  have key : ∀ c σ p, |(spiral c σ p).1| ≤ max |p.1| (3 / 5) := fun c σ p => by
    by_cases h : 9 / 25 ≤ (p.2.1 - c) ^ 2 + p.1 ^ 2
    · rw [spiral_of_far σ h]
      exact le_max_left _ _
    · refine le_max_of_le_right (abs_le_of_sq_le_sq ?_ (by norm_num))
      have hsq := sq_planeSpin (σ * spiralTurn ((p.2.1 - c) ^ 2 + p.1 ^ 2)) (p.2.1 - c, p.1)
      simp only [spiral]
      nlinarith
  exact (key _ _ _).trans (max_le (key _ _ _) (le_max_right _ _))

/-- **In the slab near the core, or in the planes of the poles, the pulls are given.** -/
theorem mem_pullDomain {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) {q : ℝ × ℝ × ℝ}
    (hslab : loopUndo ε q ∈ columnCoord ε '' columnSlab)
    (hq : |q.2.1| + |q.2.2| ≤ 2 * ε ∨ (q.1 = 0 ∨ q.1 = π) ∧ q.2.2 = 0) :
    q ∈ pullDomain ε := by
  have hh : |(tubeUndo q).1| ≤ 2 * ε := by
    obtain ⟨u, a, b⟩ := q
    rcases hq with h | ⟨h, rfl⟩
    · exact (abs_planeSpin_le (-tubeTurn (π - u)) (a, b)).2.trans h
    · rcases h with rfl | rfl
      · rw [show tubeUndo ((0 : ℝ), a, (0 : ℝ)) = (0, π, a) by
          simp [tubeUndo, tubeTurn_of_ge (show 6 / 5 ≤ π by linarith [pi_gt_three]),
            planeSpin_zero]]
        simpa using hε.le
      · rw [show tubeUndo (π, a, (0 : ℝ)) = (0, 0, -a) by
          simp [tubeUndo, tubeTurn_of_le (show (0 : ℝ) ≤ 4 / 5 by norm_num), planeSpin]]
        simpa using hε.le
  obtain ⟨p, hp, e⟩ := hslab
  refine ⟨e ▸ columnCoord_mem hε (DGGPR.Spanning.columnSlab_subset_column hp), ?_⟩
  exact ((abs_spiralsUndo_fst_le _).trans (max_le (hh.trans (by linarith)) le_rfl)).trans_lt
    (by norm_num)

end Horseshoe

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {A : C}
  [FrobeniusObj A] {ε l s₀ s δ : ℝ}

/-- **The picture of a sheet that is cut in the domain of the pulls.** -/
theorem fieldPicture_domain (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hl : 0 < l) (hlε : l ≤ ε / 64)
    (hs₀ : s₀ < 1) (hs : |s| ≤ 1) (hδ : |δ| ≤ ε) {U V U' V' : C} (φ : (U ⊗ A) ⊗ V ⟶ A)
    (φ' : (U' ⊗ A) ⊗ V' ⟶ A) (h : (U'ᘁ : C) ⟶ U) :
    (∀ z ∈ (fieldPicture A φ φ' h l s₀ s δ).1, z.1.1 ∈ Icc (-(π / 2)) (3 * π / 2)) ∧
    (∀ z ∈ (fieldPicture A φ φ' h l s₀ s δ).1,
      Horseshoe.loopUndo ε z.1 ∈ Horseshoe.columnCoord ε '' columnSlab →
        z.1 ∈ Horseshoe.pullDomain ε) ∧
    ∀ w ∈ (fieldPicture A φ φ' h l s₀ s δ).2, ∀ q, w.1 q ∈ Horseshoe.pullDomain ε := by
  have hπ := pi_gt_three
  refine ⟨fun z hz => ?_, fun z hz hslab => ?_, fun w hw q => ?_⟩
  · have hcap : ∀ b, capAngle b ∈ Icc (-(π / 2)) (3 * π / 2) := fun b => by
      cases b <;> simp [capAngle] <;> constructor <;> linarith
    have hcol : ∀ b above, ∀ t ∈ columnTimes s,
        (columnStrand b above l s₀ t).1 ∈ Icc (-(π / 2)) (3 * π / 2) := fun b above t ht => by
      have h0 : 0 ≤ π / 2 * (1 - t) ^ 2 := by positivity
      have h1 : π / 2 * (1 - t) ^ 2 ≤ π / 2 :=
        mul_le_of_le_one_right (by positivity) (by nlinarith [ht.1.1, ht.1.2])
      rw [columnStrand_fst, columnTurn]
      cases b <;> cases above <;> simp [capAngle, side] <;> constructor <;> linarith
    simp only [fieldPicture, capPicture, Prod.fst_sup, sup_eq_union, mem_union,
      mem_empty_iff_false, or_false] at hz
    rcases hz with (((hz | hz) | hz) | hz) | (((hz | hz) | hz) | hz)
    · rcases hz with hz | hz <;> obtain ⟨t, -, a, -, b', -, e, rfl⟩ := hz <;> exact hcap true
    · obtain ⟨t, -, a, -, b', -, e, rfl⟩ := hz
      exact hcap true
    iterate 2
      · obtain ⟨t, ht, a, -, b', -, e, rfl⟩ := hz
        exact hcol _ _ t ht
    · rcases hz with hz | hz <;> obtain ⟨t, -, a, -, b', -, e, rfl⟩ := hz <;> exact hcap false
    · obtain ⟨t, -, a, -, b', -, e, rfl⟩ := hz
      exact hcap false
    iterate 2
      · obtain ⟨t, ht, a, -, b', -, e, rfl⟩ := hz
        exact hcol _ _ t ht
  · exact Horseshoe.mem_pullDomain hε hε1 hslab (near_of_mem_fieldPicture A hl hlε hs₀ φ φ' h hz)
  have hnear : ∀ b {z : Plane}, z ∈ CapPiece.box →
      windowPlace b (l / 16) 0 z ∈ Horseshoe.pullDomain ε := fun b z hz => by
    have hn := windowPlace_near hl hlε b (by linarith : 0 < l / 16) (by linarith)
      ⟨le_rfl, by norm_num⟩ hz
    refine Horseshoe.mem_pullDomain hε hε1 (Horseshoe.loopUndo_mem_columnSlab hε hε1 ?_ hn)
      (.inl hn)
    cases b <;> simp [capAngle] <;> constructor <;> linarith
  obtain ⟨hq₁, hq₂⟩ := affineSquare_mem_box q.2
  simp only [fieldPicture, capPicture, windowLoop, windowLine, Prod.snd_sup, curveFigureOn_snd,
    sup_eq_union, empty_union, mem_union, mem_insert_iff, mem_singleton_iff, mem_range] at hw
  rcases hw with ((⟨i, rfl⟩ | rfl | rfl) | ⟨i, rfl⟩ | rfl | rfl) | rfl
  · exact hnear true (hq₁ i.1)
  · exact hnear true (hq₂ true)
  · exact hnear true (hq₂ false)
  · exact hnear false (hq₁ i.1)
  · exact hnear false (hq₂ true)
  · exact hnear false (hq₂ false)
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := q.2
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have hv : |s * (2 * (q : ℝ × ℝ).2 - 1)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ hs (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  have hn : |(handleSquare s δ q).2.1| + |(handleSquare s δ q).2.2| ≤ 2 * ε := by
    simp only [handleSquare]
    rw [abs_zero, add_zero, abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 16 by norm_num)]
    have hx : |(q : ℝ × ℝ).1 - 1 / 2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith [mul_le_mul hδ hx (abs_nonneg _) hε.le]
  refine Horseshoe.mem_pullDomain hε hε1 (Horseshoe.loopUndo_mem_columnSlab hε hε1 ?_ hn) (.inl hn)
  constructor <;> nlinarith

end DefectTQFT.FRS

end
