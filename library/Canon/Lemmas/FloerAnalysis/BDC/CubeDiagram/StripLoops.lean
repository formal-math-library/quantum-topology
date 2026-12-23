/-
The loops of the strip of a crossing.
-/
import Canon.Lemmas.FloerAnalysis.BDC.CubeDiagram.StripModel
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Tactic.Linarith

/-!
# The loops of a strip

In a strip one disc holds the short lower arc before the crossing, and the upper stubs and the
pieces on the levels have a chain of discs, none meeting an upper arc outside it: a rectangle
about the stub after the gap, a disc which also holds the stub after the crossing and whose
boundary bends in across the under strand, a square about all stubs, and one rectangle along the
strip for each level, up to just above it.  Each disc is a rectangle in some coordinates of the
plane.

## Main definitions

* `FloerAnalysis.BDC.StripModel.upperDisc`, `FloerAnalysis.BDC.StripModel.gapDisc`.

## Main results

* `FloerAnalysis.BDC.StripModel.exists_closedBall_homeomorph`: preimages of rectangles are discs.
-/

open Set Metric

noncomputable section

namespace FloerAnalysis.BDC.StripModel

/-- The ramp from zero to one. -/
def ramp (x : ℝ) : ℝ :=
  max 0 (min 1 x)

theorem continuous_ramp : Continuous ramp :=
  continuous_const.max (continuous_const.min continuous_id)

theorem ramp_mem_Icc (x : ℝ) : ramp x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The left side of the disc of the stub after the crossing: it bends in across the under strand
between the heights `2/5` and `12/25`. -/
def bendLeft (y : ℝ) : ℝ :=
  -(3 / 4) + 4 / 5 * ramp ((y - 2 / 5) * 50) - 1 / 5 * ramp ((y - 11 / 25) * 25)

/-- The right side of the disc of the stub after the crossing. -/
def bendRight (y : ℝ) : ℝ :=
  23 / 10 - 43 / 20 * ramp ((y - 2 / 5) * 50)

theorem bendLeft_lt_bendRight (y : ℝ) : bendLeft y < bendRight y := by
  have h := ramp_mem_Icc ((y - 2 / 5) * 50)
  have h' := ramp_mem_Icc ((y - 11 / 25) * 25)
  simp only [bendLeft, bendRight]
  linarith [h.1, h.2, h'.1, h'.2]

theorem continuous_bendLeft : Continuous bendLeft := by
  have := continuous_ramp
  unfold bendLeft
  fun_prop

theorem continuous_bendRight : Continuous bendRight := by
  have := continuous_ramp
  unfold bendRight
  fun_prop

/-- Coordinates in which the disc of the stub after the crossing is a rectangle. -/
def bendMap : ℂ ≃ₜ ℂ where
  toFun z := ⟨(2 * z.re - bendLeft z.im - bendRight z.im) / (bendRight z.im - bendLeft z.im), z.im⟩
  invFun z := ⟨(z.re * (bendRight z.im - bendLeft z.im) + bendLeft z.im + bendRight z.im) / 2, z.im⟩
  left_inv z := by
    have := sub_ne_zero.2 (bendLeft_lt_bendRight z.im).ne'
    refine Complex.ext ?_ rfl
    field_simp
    ring
  right_inv z := by
    have := sub_ne_zero.2 (bendLeft_lt_bendRight z.im).ne'
    refine Complex.ext ?_ rfl
    field_simp
    ring
  continuous_toFun := by
    have h1 := continuous_bendLeft.comp Complex.continuous_im
    have h2 := continuous_bendRight.comp Complex.continuous_im
    refine Complex.equivRealProdCLM.toHomeomorph.comp_continuous_iff.1 ?_
    exact ((((continuous_const (y := (2 : ℝ))).mul Complex.continuous_re).sub h1).sub h2 |>.div (h2.sub h1)
      fun z => sub_ne_zero.2 (bendLeft_lt_bendRight z.im).ne').prodMk Complex.continuous_im
  continuous_invFun := by
    have h1 := continuous_bendLeft.comp Complex.continuous_im
    have h2 := continuous_bendRight.comp Complex.continuous_im
    refine Complex.equivRealProdCLM.toHomeomorph.comp_continuous_iff.1 ?_
    exact Continuous.prodMk (by fun_prop) Complex.continuous_im

/-- The coordinates across and along the strip as coordinates of the plane. -/
def stripMap (e : ℤˣ) : ℂ ≃ₜ ℂ where
  toFun z := ⟨across e z, along e z⟩
  invFun z := point e z.re z.im
  left_inv z := point_across_along e z
  right_inv _ := Complex.ext (across_point e _ _) (along_point e _ _)
  continuous_toFun := Complex.equivRealProdCLM.toHomeomorph.comp_continuous_iff.1
    (Continuous.prodMk (Complex.continuous_re.add (continuous_const.mul Complex.continuous_im))
      (Complex.continuous_re.neg.add (continuous_const.mul Complex.continuous_im)))
  continuous_invFun := Complex.equivRealProdCLM.toHomeomorph.comp_continuous_iff.1
    (Continuous.prodMk ((Complex.continuous_re.sub Complex.continuous_im).div_const 2)
      (continuous_const.mul ((Complex.continuous_re.add Complex.continuous_im).div_const 2)))

variable (e : ℤˣ) {n : ℕ}

/-- Half the width of the rectangle of the level `j`. -/
def boxWidth (n j : ℕ) : ℝ :=
  5 + (j : ℝ) / (n + 1)

theorem boxWidth_mem_Ico {j : ℕ} (hj : j < n) : boxWidth n j ∈ Ico (5 : ℝ) 6 := by
  have h : (j : ℝ) / (n + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast hj.trans (Nat.lt_succ_self n)
  exact ⟨le_add_of_nonneg_right (by positivity), by simp only [boxWidth]; linarith⟩

/-- Coordinates in which the disc of a short upper arc is a rectangle. -/
def discMap : UpperRole n → (ℂ ≃ₜ ℂ)
  | .north => bendMap
  | .mid _ => stripMap e
  | _ => Homeomorph.refl ℂ

/-- The sides of that rectangle: left, right, bottom and top.  The stub before the crossing on the
under strand has no disc. -/
def discSides : UpperRole n → ℝ × ℝ × ℝ × ℝ
  | .west => (-(12 / 5), 12 / 5, -(12 / 5), 12 / 5)
  | .east => (-(7 / 10), 11 / 5, -(2 / 5), 7 / 20)
  | .south => (1, 0, 1, 0)
  | .north => (-1, 1, -(9 / 20), 11 / 5)
  | .mid j => (-boxWidth n j, boxWidth n j, -(20 + (j : ℝ)), level j + 2)

/-- A closed rectangle with given sides. -/
def rectangle (q : ℝ × ℝ × ℝ × ℝ) : Set ℂ :=
  Icc q.1 q.2.1 ×ℂ Icc q.2.2.1 q.2.2.2

/-- An open rectangle with given sides. -/
def openRectangle (q : ℝ × ℝ × ℝ × ℝ) : Set ℂ :=
  Ioo q.1 q.2.1 ×ℂ Ioo q.2.2.1 q.2.2.2

/-- The disc of a short upper arc. -/
def upperDisc (r : UpperRole n) : Set ℂ :=
  discMap e r ⁻¹' rectangle (discSides r)

/-- Its inside. -/
def upperInside (r : UpperRole n) : Set ℂ :=
  discMap e r ⁻¹' openRectangle (discSides r)

/-- Its boundary. -/
def upperRim (r : UpperRole n) : Set ℂ :=
  upperDisc e r \ upperInside e r

/-- The sides of the disc of the short lower arc before the crossing. -/
def gapSides : ℝ × ℝ × ℝ × ℝ :=
  (-(6 / 5), 83 / 10, -(6 / 5), 7 / 10)

/-- The disc of the short lower arc before the crossing. -/
def gapDisc : Set ℂ :=
  rectangle gapSides

/-- The boundary of that disc. -/
def gapRim : Set ℂ :=
  gapDisc \ openRectangle gapSides

theorem discSides_lt {r : UpperRole n} (hr : r ≠ .south) :
    (discSides r).1 < (discSides r).2.1 ∧ (discSides r).2.2.1 < (discSides r).2.2.2 := by
  cases r with
  | south => exact absurd rfl hr
  | mid j =>
    have := (boxWidth_mem_Ico j.2).1
    constructor <;> simp only [discSides, level] <;> linarith
  | _ => simp only [discSides]; norm_num

/-- The preimage of a rectangle in coordinates of the plane is a closed disc, its inside and its
boundary those of the disc. -/
theorem exists_closedBall_homeomorph (φ : ℂ ≃ₜ ℂ) {q : ℝ × ℝ × ℝ × ℝ} (h₁ : q.1 < q.2.1)
    (h₂ : q.2.2.1 < q.2.2.2) : ∃ f : ℂ ≃ₜ ℂ, f '' closedBall 0 1 = φ ⁻¹' rectangle q ∧
      f '' ball 0 1 = φ ⁻¹' openRectangle q ∧
      f '' sphere 0 1 = (φ ⁻¹' rectangle q) \ (φ ⁻¹' openRectangle q) := by
  have hint : interior (rectangle q) = openRectangle q := by
    rw [rectangle, openRectangle, Complex.interior_reProdIm, interior_Icc, interior_Icc]
  have hclosed : IsClosed (rectangle q) := isClosed_Icc.reProdIm isClosed_Icc
  have hconv : Convex ℝ (rectangle q) :=
    ((convex_Icc q.1 q.2.1).linear_preimage Complex.reLm).inter
      ((convex_Icc q.2.2.1 q.2.2.2).linear_preimage Complex.imLm)
  obtain ⟨h, hi, hc, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv
    (by
      rw [hint]
      exact ⟨⟨(q.1 + q.2.1) / 2, (q.2.2.1 + q.2.2.2) / 2⟩,
        ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    ((Metric.isBounded_Icc q.1 q.2.1).reProdIm (Metric.isBounded_Icc q.2.2.1 q.2.2.2))
  rw [hint] at hi
  rw [hclosed.closure_eq] at hc
  rw [hclosed.frontier_eq, hint] at hf
  have key : ∀ s : Set ℂ, h.symm.trans φ.symm '' (h '' s) = φ ⁻¹' s := fun s => by
    rw [← φ.image_symm, ← image_comp]
    exact image_congr fun z _ => congrArg φ.symm (h.symm_apply_apply z)
  exact ⟨h.symm.trans φ.symm, by rw [← hc, key], by rw [← hi, key],
    by rw [← hf, key, preimage_sdiff]⟩

end FloerAnalysis.BDC.StripModel
