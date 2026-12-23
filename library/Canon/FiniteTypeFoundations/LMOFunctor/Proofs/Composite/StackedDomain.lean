/-
The tubes of two cubes stacked on each other, and what is outside them.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Composite.HalfFilling

/-!
# The domain of a stack

The tubes of two cubes with a common number of components on the seam give, after halving the
heights, tubes in one cube: a seam component of the upper cube and the one of the lower cube over
the same points run around one circle.  What is outside the circles of the stack is, above and
below the seam, the half domain of the respective cube.

## Main results

* `FiniteTypeFoundations.IsStackedTubes.image_upperHalf`,
  `FiniteTypeFoundations.IsStackedTubes.image_lowerHalf`.
-/

open Set Metric
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {g k f l m n : ℕ}

/-- The inverse of `upperHalf`. -/
def upperInv (q : Space) : Space :=
  !₂[q 0, q 1, 2 * q 2 - 1]

/-- The inverse of `lowerHalf`. -/
def lowerInv (q : Space) : Space :=
  !₂[q 0, q 1, 2 * q 2 + 1]

theorem upperHalf_upperInv (q : Space) : upperHalf (upperInv q) = q := by
  ext i; fin_cases i <;> simp [upperHalf, upperInv]

theorem lowerHalf_lowerInv (q : Space) : lowerHalf (lowerInv q) = q := by
  ext i; fin_cases i <;> simp [lowerHalf, lowerInv]

theorem upperInv_upperHalf (q : Space) : upperInv (upperHalf q) = q :=
  upperHalf_injective (upperHalf_upperInv _)

theorem lowerInv_lowerHalf (q : Space) : lowerInv (lowerHalf q) = q :=
  lowerHalf_injective (lowerHalf_lowerInv _)

theorem continuous_upperInv : Continuous upperInv := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem continuous_lowerInv : Continuous lowerInv := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem upperHalf_mem_cube_iff {q : Space} :
    q ∈ standardCube ↔ upperHalf q ∈ standardCube ∧ 0 ≤ upperHalf q 2 := by
  simp only [standardCube, mem_ofPred_eq, abs_le, show upperHalf q 0 = q 0 from rfl,
    show upperHalf q 1 = q 1 from rfl, show upperHalf q 2 = (q 2 + 1) / 2 from rfl]
  grind

theorem lowerHalf_mem_cube_iff {q : Space} :
    q ∈ standardCube ↔ lowerHalf q ∈ standardCube ∧ lowerHalf q 2 ≤ 0 := by
  simp only [standardCube, mem_ofPred_eq, abs_le, show lowerHalf q 0 = q 0 from rfl,
    show lowerHalf q 1 = q 1 from rfl, show lowerHalf q 2 = (q 2 - 1) / 2 from rfl]
  grind

/-- A point of a tube of an arc is in the half domain, unless it is inside a seam tube. -/
theorem AreTubesOf.mem_halfDomain {S : FramedTangleB (g + f) l}
    {K : ArcIndex g f → ℝ × ℂ → Space} {J : Fin l → ℝ × ℂ → Space} (hT : AreTubesOf S K J)
    {top : Bool} (a : ArcIndex g f) (p : TubeDomain)
    (h : ArcIndex.isTop a ≠ top ∨ 1 ≤ ‖(p.2 : ℂ)‖) :
    K a ((p.1 : ℝ), (p.2 : ℂ)) ∈ halfDomain K J top := by
  refine ⟨hT.mem_cubeExterior a p, ?_⟩
  rintro a' ha' ⟨⟨s, v⟩, ⟨hs, hv⟩, e⟩
  have e' := hT.2.2.2.2.2.1 (x₁ := (a', s, v)) (x₂ := (a, (p.1 : ℝ), (p.2 : ℂ)))
    ⟨hs, (show ‖v‖ < 1 from hv).le.trans one_le_two⟩
    ⟨p.1.2, mem_closedBall_zero_iff.1 p.2.2⟩ e
  obtain ⟨rfl, e2⟩ := Prod.mk.inj e'
  obtain ⟨-, rfl⟩ := Prod.mk.inj e2
  exact h.elim (fun h => h ha') (not_le.2 hv)

/-- A point of the rim of a tube of the link is in the half domain. -/
theorem AreTubesOf.circle_mem_halfDomain {S : FramedTangleB (g + f) l}
    {K : ArcIndex g f → ℝ × ℂ → Space} {J : Fin l → ℝ × ℂ → Space} (hT : AreTubesOf S K J)
    {top : Bool} (i : Fin l) (t : ℝ) (ζ : Circle) : J i (t, ζ) ∈ halfDomain K J top := by
  refine ⟨hT.circle_mem_cubeExterior i t (Circle.norm_coe ζ), ?_⟩
  rintro a - ⟨⟨s, v⟩, ⟨hs, hv⟩, e⟩
  exact hT.2.2.2.2.2.2.2 a i s v t ζ hs ((show ‖v‖ < 1 from hv).le.trans one_le_two)
    ((Circle.norm_coe ζ).trans_le one_le_two) e

namespace IsStackedTubes

variable {KA : ArcIndex g k → ℝ × ℂ → Space} {JA : Fin l → ℝ × ℂ → Space}
  {KB : ArcIndex k f → ℝ × ℂ → Space} {JB : Fin m → ℝ × ℂ → Space}
  {e : Fin k ⊕ (Fin l ⊕ Fin m) ≃ Fin n} {K : ArcIndex g f → ℝ × ℂ → Space}
  {J : Fin n → ℝ × ℂ → Space} {SA : FramedTangleB (g + k) l} {SB : FramedTangleB (k + f) m}

theorem apply_fract (h : IsStackedTubes KA JA KB JB e K J) (i : Fin n) (t : ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ 2) : J i (Int.fract t, w) = J i (t, w) := by
  have hp : Function.Periodic (fun s => J i (s, w)) 1 := fun s => h.periodic i s w hw
  have h' := hp.sub_int_mul_eq (x := t) ⌊t⌋
  rw [mul_one] at h'
  exact h'

/-- Above the seam the outside of the circles is the half domain of the upper cube. -/
theorem image_upperHalf (h : IsStackedTubes KA JA KB JB e K J) (hB : AreTubesOf SB KB JB) :
    upperHalf '' halfDomain KA JA false = cubeExterior J ∩ {q | 0 ≤ q 2} := by
  refine Subset.antisymm ?_ fun q ⟨hq, hz⟩ => ⟨upperInv q, ⟨⟨?_, fun hy => ?_⟩, ?_⟩,
    upperHalf_upperInv q⟩
  · rintro _ ⟨y, ⟨⟨hy, hyJ⟩, hyK⟩, rfl⟩
    refine ⟨⟨(upperHalf_mem_cube_iff.1 hy).1, fun hJ => ?_⟩, (upperHalf_mem_cube_iff.1 hy).2⟩
    obtain ⟨i, ⟨t, w⟩, hw, ew⟩ := mem_iUnion.1 hJ
    have hw1 : ‖w‖ < 1 := hw
    have hw2 := hw1.le.trans one_le_two
    rw [← h.apply_fract i t hw2] at ew
    obtain ⟨i, rfl⟩ := e.surjective i
    rcases i with j | i | i
    · rcases le_or_gt (Int.fract t) (1 / 2) with ht | ht
      · rw [h.upper_seam j _ w ⟨Int.fract_nonneg t, ht⟩ hw2] at ew
        exact hyK (.inr j) rfl ⟨(2 * Int.fract t, w),
          ⟨⟨by linarith [Int.fract_nonneg t], by linarith⟩, hw1⟩, upperHalf_injective ew⟩
      · rw [h.lower_seam j _ w ⟨ht.le, (Int.fract_lt_one t).le⟩ hw2] at ew
        have := (hB.2.2.2.1 (.inl j) (2 * Int.fract t - 1)
          ⟨by linarith, by linarith [Int.fract_lt_one t]⟩ w hw2).2.2
        have hz := (upperHalf_mem_cube_iff.1 hy).2
        rw [← ew] at hz
        simp [lowerHalf] at hz
        linarith [(abs_lt.1 this).2]
    · rw [h.upper_circle i _ w hw2] at ew
      exact hyJ (mem_iUnion.2 ⟨i, (Int.fract t, w), hw1, upperHalf_injective ew⟩)
    · rw [h.lower_circle i _ w hw2] at ew
      have := (hB.2.2.2.2.1 i (Int.fract t) w hw2).1.2.2
      have hz := (upperHalf_mem_cube_iff.1 hy).2
      rw [← ew] at hz
      simp [lowerHalf] at hz
      linarith [(abs_lt.1 this).2]
  · exact upperHalf_mem_cube_iff.2 (by rw [upperHalf_upperInv]; exact ⟨hq.1, hz⟩)
  · obtain ⟨i, ⟨t, w⟩, hw, ew⟩ := mem_iUnion.1 hy
    refine hq.2 (mem_iUnion.2 ⟨e (.inr (.inl i)), (t, w), hw, ?_⟩)
    rw [h.upper_circle i t w ((show ‖w‖ < 1 from hw).le.trans one_le_two), ew, upperHalf_upperInv]
  · rintro (a | j) ha ⟨⟨t, w⟩, ⟨ht, hw⟩, ew⟩
    · cases ha
    refine hq.2 (mem_iUnion.2 ⟨e (.inl j), (t / 2, w), hw, ?_⟩)
    rw [h.upper_seam j (t / 2) w ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ((show ‖w‖ < 1 from hw).le.trans one_le_two), show 2 * (t / 2) = t by ring, ew,
      upperHalf_upperInv]

/-- Below the seam the outside of the circles is the half domain of the lower cube. -/
theorem image_lowerHalf (h : IsStackedTubes KA JA KB JB e K J) (hA : AreTubesOf SA KA JA) :
    lowerHalf '' halfDomain KB JB true = cubeExterior J ∩ {q | q 2 ≤ 0} := by
  refine Subset.antisymm ?_ fun q ⟨hq, hz⟩ => ⟨lowerInv q, ⟨⟨?_, fun hy => ?_⟩, ?_⟩,
    lowerHalf_lowerInv q⟩
  · rintro _ ⟨y, ⟨⟨hy, hyJ⟩, hyK⟩, rfl⟩
    refine ⟨⟨(lowerHalf_mem_cube_iff.1 hy).1, fun hJ => ?_⟩, (lowerHalf_mem_cube_iff.1 hy).2⟩
    obtain ⟨i, ⟨t, w⟩, hw, ew⟩ := mem_iUnion.1 hJ
    have hw1 : ‖w‖ < 1 := hw
    have hw2 := hw1.le.trans one_le_two
    rw [← h.apply_fract i t hw2] at ew
    obtain ⟨i, rfl⟩ := e.surjective i
    rcases i with j | i | i
    · rcases (Int.fract_nonneg t).lt_or_eq with h0 | h0
      · rcases le_or_gt (1 / 2) (Int.fract t) with ht | ht
        · rw [h.lower_seam j _ w ⟨ht, (Int.fract_lt_one t).le⟩ hw2] at ew
          exact hyK (.inl j) rfl ⟨(2 * Int.fract t - 1, w),
            ⟨⟨by linarith, by linarith [Int.fract_lt_one t]⟩, hw1⟩, lowerHalf_injective ew⟩
        · rw [h.upper_seam j _ w ⟨h0.le, ht.le⟩ hw2] at ew
          have := (hA.2.2.2.1 (.inr j) (2 * Int.fract t) ⟨by linarith, by linarith⟩ w hw2).2.2
          have hz := (lowerHalf_mem_cube_iff.1 hy).2
          rw [← ew] at hz
          simp [upperHalf] at hz
          linarith [(abs_lt.1 this).1]
      · rw [← h0, ← h.periodic _ 0 w hw2, zero_add,
          h.lower_seam j 1 w ⟨by norm_num, le_rfl⟩ hw2] at ew
        exact hyK (.inl j) rfl ⟨(2 * 1 - 1, w), ⟨by norm_num, hw1⟩, lowerHalf_injective ew⟩
    · rw [h.upper_circle i _ w hw2] at ew
      have := (hA.2.2.2.2.1 i (Int.fract t) w hw2).1.2.2
      have hz := (lowerHalf_mem_cube_iff.1 hy).2
      rw [← ew] at hz
      simp [upperHalf] at hz
      linarith [(abs_lt.1 this).1]
    · rw [h.lower_circle i _ w hw2] at ew
      exact hyJ (mem_iUnion.2 ⟨i, (Int.fract t, w), hw1, lowerHalf_injective ew⟩)
  · exact lowerHalf_mem_cube_iff.2 (by rw [lowerHalf_lowerInv]; exact ⟨hq.1, hz⟩)
  · obtain ⟨i, ⟨t, w⟩, hw, ew⟩ := mem_iUnion.1 hy
    refine hq.2 (mem_iUnion.2 ⟨e (.inr (.inr i)), (t, w), hw, ?_⟩)
    rw [h.lower_circle i t w ((show ‖w‖ < 1 from hw).le.trans one_le_two), ew, lowerHalf_lowerInv]
  · rintro (j | a) ha ⟨⟨t, w⟩, ⟨ht, hw⟩, ew⟩
    · refine hq.2 (mem_iUnion.2 ⟨e (.inl j), ((t + 1) / 2, w), hw, ?_⟩)
      rw [h.lower_seam j ((t + 1) / 2) w ⟨by linarith [ht.1], by linarith [ht.2]⟩
        ((show ‖w‖ < 1 from hw).le.trans one_le_two), show 2 * ((t + 1) / 2) - 1 = t by ring, ew,
        lowerHalf_lowerInv]
    · cases ha

/-- The circles of a stack are inside the open cube. -/
theorem mem_openCube (h : IsStackedTubes KA JA KB JB e K J) (hA : AreTubesOf SA KA JA)
    (hB : AreTubesOf SB KB JB) (i : Fin n) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    J i (t, w) ∈ openCube := by
  have up : ∀ q : Space, |q 0| < 1 → |q 1| < 1 → -1 ≤ q 2 → q 2 < 1 → upperHalf q ∈ openCube :=
    fun q c0 c1 c2 c3 => ⟨c0, c1, show |(q 2 + 1) / 2| < 1 by rw [abs_lt]; constructor <;> linarith⟩
  have lo : ∀ q : Space, |q 0| < 1 → |q 1| < 1 → -1 < q 2 → q 2 ≤ 1 → lowerHalf q ∈ openCube :=
    fun q c0 c1 c2 c3 => ⟨c0, c1, show |(q 2 - 1) / 2| < 1 by rw [abs_lt]; constructor <;> linarith⟩
  have up' : ∀ q : Space, q ∈ openCube → upperHalf q ∈ openCube := fun q ⟨c0, c1, c2⟩ =>
    up q c0 c1 (abs_lt.1 c2).1.le (abs_lt.1 c2).2
  have lo' : ∀ q : Space, q ∈ openCube → lowerHalf q ∈ openCube := fun q ⟨c0, c1, c2⟩ =>
    lo q c0 c1 (abs_lt.1 c2).1 (abs_lt.1 c2).2.le
  have endA : ∀ (j : Fin k) b, upperHalf (endPoint (Sum.inr j : ArcIndex g k) b w : Space) ∈
      openCube := fun j b => by
    obtain ⟨c0, c1, -⟩ := endPoint_stretched (Sum.inr j : ArcIndex g k) b hw
    refine up _ c0 c1 ?_ ?_ <;> rw [endPoint, facePoint_apply_two] <;>
      norm_num [faceHeight, ArcIndex.isTop]
  have endB : ∀ (j : Fin k) b, lowerHalf (endPoint (Sum.inl j : ArcIndex k f) b w : Space) ∈
      openCube := fun j b => by
    obtain ⟨c0, c1, -⟩ := endPoint_stretched (Sum.inl j : ArcIndex k f) b hw
    refine lo _ c0 c1 ?_ ?_ <;> rw [endPoint, facePoint_apply_two] <;>
      norm_num [faceHeight, ArcIndex.isTop]
  obtain ⟨i, rfl⟩ := e.surjective i
  rw [← h.apply_fract _ t hw]
  rcases i with j | i | i
  · rcases le_total (Int.fract t) (1 / 2) with ht | ht
    · rw [h.upper_seam j _ w ⟨Int.fract_nonneg t, ht⟩ hw]
      rcases (Int.fract_nonneg t).lt_or_eq with h0 | h0
      · rcases ht.lt_or_eq with h1 | h1
        · exact up' _ (hA.2.2.2.1 _ _ ⟨by linarith, by linarith⟩ w hw)
        · rw [show 2 * Int.fract t = 1 by linarith, (hA.2.2.1 _ w hw).2]
          exact endA j true
      · rw [← h0, mul_zero, (hA.2.2.1 _ w hw).1]
        exact endA j false
    · rw [h.lower_seam j _ w ⟨ht, (Int.fract_lt_one t).le⟩ hw]
      rcases ht.lt_or_eq with h1 | h1
      · exact lo' _ (hB.2.2.2.1 _ _ ⟨by linarith, by linarith [Int.fract_lt_one t]⟩ w hw)
      · rw [← h1, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, (hB.2.2.1 _ w hw).1]
        exact endB j false
  · rw [h.upper_circle i _ w hw]
    exact up' _ (hA.2.2.2.2.1 i _ w hw).1
  · rw [h.lower_circle i _ w hw]
    exact lo' _ (hB.2.2.2.2.1 i _ w hw).1

end IsStackedTubes

end FiniteTypeFoundations

end
