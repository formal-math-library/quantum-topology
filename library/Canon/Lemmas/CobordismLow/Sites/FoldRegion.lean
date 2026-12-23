import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Homotopy.Contractible

/-!
# Preimages of boxes under fold models

The model of a fold is `(X, Y) ↦ (X, m X + Y ^ 2)`.  The points over a box form a contractible
space as soon as the parts of the interval of `X` where `m` is below the upper end and where it is
above the lower end are intervals with a common point: no condition on derivatives is needed, so
this covers Morse folds and births.  The points move to the common point horizontally, their
distance from the fold being scaled so that they stay over the box.

## Main definitions

* `CobordismLow.Sites.foldRegion`: the preimage of a box.

## Main results

* `CobordismLow.Sites.contractibleSpace_foldRegion`: it is contractible.
* `CobordismLow.Sites.contractibleSpace_reflectedFoldRegion`: the same with `m X - Y ^ 2`.
* `CobordismLow.Sites.contractibleSpace_foldRegion_of_criticalValues`: so it is when all critical
  values of `m` are inside, by `ordConnected_setOf_lt` and `ordConnected_setOf_gt`.
-/

open Set Filter Topology

namespace CobordismLow.Sites

/-- The points over a box for the fold model with critical values `m`. -/
def foldRegion (m : ℝ → ℝ) (J : Set ℝ) (b₀ b₁ : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ J ∧ m z.1 + z.2 ^ 2 ∈ Ioo b₀ b₁}

variable {m : ℝ → ℝ} {J : Set ℝ} {b₀ b₁ x₀ : ℝ}

/-- The first coordinate moved towards a point. -/
private def moveX (x₀ : ℝ) (s : ℝ) (X : ℝ) : ℝ := (1 - s) * X + s * x₀

/-- The square of the distance from the fold along the movement. -/
private noncomputable def moveSq (m : ℝ → ℝ) (b₀ b₁ x₀ : ℝ) (s : ℝ) (z : ℝ × ℝ) : ℝ :=
  max 0 (b₀ - m (moveX x₀ s z.1)) +
    (1 - s) * ((m z.1 + z.2 ^ 2 - max b₀ (m z.1)) / (b₁ - max b₀ (m z.1))) *
      (b₁ - max b₀ (m (moveX x₀ s z.1)))

/-- The movement of a point of the region. -/
private noncomputable def move (m : ℝ → ℝ) (b₀ b₁ x₀ : ℝ) (s : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (moveX x₀ s z.1, z.2 / |z.2| * Real.sqrt (moveSq m b₀ b₁ x₀ s z))

private theorem moveX_mem_segment {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (X : ℝ) :
    moveX x₀ s X ∈ segment ℝ X x₀ :=
  ⟨1 - s, s, sub_nonneg.2 hs.2, hs.1, by ring, by simp [moveX, smul_eq_mul]⟩

section

variable (hA : OrdConnected {X | X ∈ J ∧ m X < b₁})
  (hB : OrdConnected {X | X ∈ J ∧ b₀ < m X}) (hx : x₀ ∈ J ∧ b₀ < m x₀ ∧ m x₀ < b₁)

include hA hx in
private theorem lt_of_mem {z : ℝ × ℝ} (hz : z ∈ foldRegion m J b₀ b₁) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : moveX x₀ s z.1 ∈ J ∧ m (moveX x₀ s z.1) < b₁ :=
  hA.convex.segment_subset ⟨hz.1, (le_add_of_nonneg_right (sq_nonneg z.2)).trans_lt hz.2.2⟩
    ⟨hx.1, hx.2.2⟩ (moveX_mem_segment hs z.1)

include hB hx in
private theorem gt_of_mem {z : ℝ × ℝ} (hz : z ∈ foldRegion m J b₀ b₁) (h : b₀ < m z.1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : b₀ < m (moveX x₀ s z.1) :=
  (hB.convex.segment_subset ⟨hz.1, h⟩ ⟨hx.1, hx.2.1⟩ (moveX_mem_segment hs z.1)).2

include hA hx in
private theorem moveSq_nonneg {z : ℝ × ℝ} (hz : z ∈ foldRegion m J b₀ b₁) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ moveSq m b₀ b₁ x₀ s z := by
  have h₁ : max b₀ (m z.1) < b₁ := max_lt (hz.2.1.trans hz.2.2)
    ((le_add_of_nonneg_right (sq_nonneg z.2)).trans_lt hz.2.2)
  have h₂ : max b₀ (m (moveX x₀ s z.1)) < b₁ :=
    max_lt (hz.2.1.trans hz.2.2) (lt_of_mem hA hx hz hs).2
  refine add_nonneg (le_max_left _ _) (mul_nonneg (mul_nonneg (sub_nonneg.2 hs.2)
    (div_nonneg (sub_nonneg.2 (max_le hz.2.1.le (le_add_of_nonneg_right (sq_nonneg z.2))))
      (sub_nonneg.2 h₁.le))) (sub_nonneg.2 h₂.le))

include hA hB hx in
private theorem move_mem {z : ℝ × ℝ} (hz : z ∈ foldRegion m J b₀ b₁) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : move m b₀ b₁ x₀ s z ∈ foldRegion m J b₀ b₁ := by
  refine ⟨(lt_of_mem hA hx hz hs).1, ?_⟩
  change m (moveX x₀ s z.1) + (z.2 / |z.2| * Real.sqrt (moveSq m b₀ b₁ x₀ s z)) ^ 2 ∈ Ioo b₀ b₁
  have hb : b₀ < b₁ := hz.2.1.trans hz.2.2
  have hlt := (lt_of_mem hA hx hz hs).2
  rcases eq_or_ne z.2 0 with h | h
  · have hm : b₀ < m z.1 := by simpa [h] using hz.2.1
    simpa [h] using And.intro (gt_of_mem hB hx hz hm hs) hlt
  · rw [mul_pow, Real.sq_sqrt (moveSq_nonneg hA hx hz hs), div_pow, sq_abs,
      div_self (pow_ne_zero 2 h), one_mul]
    set M := m (moveX x₀ s z.1)
    have hL : M + max 0 (b₀ - M) = max b₀ M := by
      rcases le_total b₀ M with h' | h' <;> simp [h']
    have h₁ : max b₀ (m z.1) < m z.1 + z.2 ^ 2 :=
      max_lt hz.2.1 (lt_add_of_pos_right _ (sq_pos_of_ne_zero h))
    have hθ₀ : 0 < (m z.1 + z.2 ^ 2 - max b₀ (m z.1)) / (b₁ - max b₀ (m z.1)) :=
      div_pos (sub_pos.2 h₁) (sub_pos.2 (h₁.trans hz.2.2))
    have hθ₁ : (m z.1 + z.2 ^ 2 - max b₀ (m z.1)) / (b₁ - max b₀ (m z.1)) < 1 := by
      rw [div_lt_one (sub_pos.2 (h₁.trans hz.2.2))]
      linarith [hz.2.2]
    set θ := (m z.1 + z.2 ^ 2 - max b₀ (m z.1)) / (b₁ - max b₀ (m z.1))
    rw [moveSq, ← add_assoc, hL]
    have hsθ : (1 - s) * θ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left hθ₀.le (by linarith [hs.1])) hθ₁
    have hgap : 0 < b₁ - max b₀ M := sub_pos.2 (max_lt hb hlt)
    refine ⟨?_, ?_⟩
    · rcases hs.2.eq_or_lt with rfl | hs'
      · have : moveX x₀ 1 z.1 = x₀ := by simp [moveX]
        simp [M, this, hx.2.1]
      · exact (le_max_left _ _).trans_lt
          (lt_add_of_pos_right _ (mul_pos (mul_pos (sub_pos.2 hs') hθ₀) hgap))
    · have := mul_lt_mul_of_pos_right hsθ hgap
      linarith

include hA hB hx in
private theorem continuous_move (hm : ContinuousOn m J) :
    Continuous fun p : unitInterval × foldRegion m J b₀ b₁ ↦ move m b₀ b₁ x₀ p.1 p.2 := by
  have hX : Continuous fun p : unitInterval × foldRegion m J b₀ b₁ ↦ moveX x₀ p.1 p.2.1.1 := by
    simp only [moveX]
    fun_prop
  have hm₁ : Continuous fun p : unitInterval × foldRegion m J b₀ b₁ ↦ m p.2.1.1 :=
    hm.comp_continuous (by fun_prop) fun p ↦ p.2.2.1
  have hm₂ : Continuous fun p : unitInterval × foldRegion m J b₀ b₁ ↦ m (moveX x₀ p.1 p.2.1.1) :=
    hm.comp_continuous hX fun p ↦ (lt_of_mem hA hx p.2.2 p.1.2).1
  have hne : ∀ p : unitInterval × foldRegion m J b₀ b₁, b₁ - max b₀ (m p.2.1.1) ≠ 0 := fun p ↦
    (sub_pos.2 (max_lt (p.2.2.2.1.trans p.2.2.2.2)
      ((le_add_of_nonneg_right (sq_nonneg p.2.1.2)).trans_lt p.2.2.2.2))).ne'
  have hsq : Continuous fun p : unitInterval × foldRegion m J b₀ b₁ ↦
      moveSq m b₀ b₁ x₀ p.1 p.2 := by
    have hY : Continuous fun p : unitInterval × foldRegion m J b₀ b₁ ↦ p.2.1.2 ^ 2 := by fun_prop
    have hs : Continuous fun p : unitInterval × foldRegion m J b₀ b₁ ↦ 1 - (p.1 : ℝ) := by fun_prop
    exact (continuous_const.max (continuous_const.sub hm₂)).add
      ((hs.mul (((hm₁.add hY).sub (continuous_const.max hm₁)).div
        (continuous_const.sub (continuous_const.max hm₁)) hne)).mul
          (continuous_const.sub (continuous_const.max hm₂)))
  refine hX.prodMk (continuous_iff_continuousAt.2 fun p ↦ ?_)
  by_cases hp : p.2.1.2 = 0
  · have hm₀ : b₀ < m p.2.1.1 := by simpa [hp] using p.2.2.2.1
    have e : (fun q : unitInterval × foldRegion m J b₀ b₁ ↦
        q.2.1.2 * Real.sqrt ((1 - (q.1 : ℝ)) * (b₁ - m (moveX x₀ q.1 q.2.1.1)) /
          (b₁ - max b₀ (m q.2.1.1)))) =ᶠ[𝓝 p]
        fun q ↦ q.2.1.2 / |q.2.1.2| * Real.sqrt (moveSq m b₀ b₁ x₀ q.1 q.2.1) := by
      filter_upwards [hm₁.continuousAt.eventually (eventually_gt_nhds hm₀)] with q hq
      have hM := gt_of_mem hB hx q.2.2 hq q.1.2
      rw [moveSq, max_eq_left (sub_nonpos.2 hM.le), zero_add, max_eq_right hq.le,
        max_eq_right hM.le, add_sub_cancel_left]
      rcases eq_or_ne q.2.1.2 0 with h | h
      · simp [h]
      rw [show (1 - (q.1 : ℝ)) * (q.2.1.2 ^ 2 / (b₁ - m q.2.1.1)) *
          (b₁ - m (moveX x₀ q.1 q.2.1.1)) = |q.2.1.2| ^ 2 *
          ((1 - (q.1 : ℝ)) * (b₁ - m (moveX x₀ q.1 q.2.1.1)) / (b₁ - m q.2.1.1)) by
        rw [sq_abs]; ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _), ← mul_assoc,
        div_mul_cancel₀ _ (abs_ne_zero.2 h)]
    refine ContinuousAt.congr (Continuous.continuousAt ?_) e
    exact (by fun_prop : Continuous fun q : unitInterval × foldRegion m J b₀ b₁ ↦ q.2.1.2).mul
      (Continuous.sqrt (((by fun_prop : Continuous fun q : unitInterval × foldRegion m J b₀ b₁ ↦
        1 - (q.1 : ℝ)).mul (continuous_const.sub hm₂)).div
          (continuous_const.sub (continuous_const.max hm₁)) hne))
  · have hY : Continuous fun q : unitInterval × foldRegion m J b₀ b₁ ↦ q.2.1.2 := by fun_prop
    exact (hY.continuousAt.div hY.abs.continuousAt (abs_ne_zero.2 hp)).mul
      hsq.sqrt.continuousAt

include hA hB hx in
/-- The preimage of a box under a fold model is contractible when the parts of the interval below
the upper end and above the lower end are intervals with a common point. -/
theorem contractibleSpace_foldRegion (hm : ContinuousOn m J) :
    ContractibleSpace (foldRegion m J b₀ b₁) := by
  refine (contractible_iff_id_nullhomotopic _).2
    ⟨⟨(x₀, 0), hx.1, by simpa using hx.2⟩, ⟨?_⟩⟩
  refine
    { toFun := fun p ↦ ⟨move m b₀ b₁ x₀ p.1 p.2, move_mem hA hB hx p.2.2 p.1.2⟩
      continuous_toFun := (continuous_move hA hB hx hm).subtype_mk _
      map_zero_left := fun z ↦ Subtype.ext ?_
      map_one_left := fun z ↦ Subtype.ext ?_ }
  · obtain ⟨⟨X, Y⟩, hz⟩ := z
    have hgap : b₁ - max b₀ (m X) ≠ 0 := (sub_pos.2 (max_lt (hz.2.1.trans hz.2.2)
      ((le_add_of_nonneg_right (sq_nonneg Y)).trans_lt hz.2.2))).ne'
    have hX : moveX x₀ 0 X = X := by simp [moveX]
    have hsq : moveSq m b₀ b₁ x₀ 0 (X, Y) = Y ^ 2 := by
      simp only [moveSq, hX, sub_zero, one_mul, div_mul_cancel₀ _ hgap]
      rcases le_total b₀ (m X) with h | h <;> simp [h]
    refine Prod.ext (by simpa [move] using hX) ?_
    change Y / |Y| * Real.sqrt (moveSq m b₀ b₁ x₀ 0 (X, Y)) = Y
    rw [hsq, Real.sqrt_sq_eq_abs]
    rcases eq_or_ne Y 0 with rfl | hY
    · simp
    · exact div_mul_cancel₀ _ (abs_ne_zero.2 hY)
  · simp [move, moveSq, moveX, hx.2.1.le]

end

/-- The preimage of a box under a fold model opening downwards is contractible under the same
conditions. -/
theorem contractibleSpace_reflectedFoldRegion (hm : ContinuousOn m J)
    (hA : OrdConnected {X | X ∈ J ∧ m X < b₁}) (hB : OrdConnected {X | X ∈ J ∧ b₀ < m X})
    (hx : x₀ ∈ J ∧ b₀ < m x₀ ∧ m x₀ < b₁) :
    ContractibleSpace {z : ℝ × ℝ | z.1 ∈ J ∧ m z.1 - z.2 ^ 2 ∈ Ioo b₀ b₁} := by
  have := contractibleSpace_foldRegion (m := fun X ↦ -m X) (b₀ := -b₁) (b₁ := -b₀) (x₀ := x₀)
    (by simpa only [neg_lt_neg_iff] using hB) (by simpa only [neg_lt_neg_iff] using hA)
    ⟨hx.1, neg_lt_neg hx.2.2, neg_lt_neg hx.2.1⟩ hm.neg
  have e : {z : ℝ × ℝ | z.1 ∈ J ∧ m z.1 - z.2 ^ 2 ∈ Ioo b₀ b₁} =
      foldRegion (fun X ↦ -m X) J (-b₁) (-b₀) := by
    ext z
    simp only [foldRegion, mem_ofPred_eq, mem_Ioo, neg_add_eq_sub]
    constructor <;> rintro ⟨h, h₁, h₂⟩ <;> exact ⟨h, by linarith, by linarith⟩
  rw [e]
  exact this

/-- The part of an interval where a continuous function is below a bound is an interval
when its critical values are below the bound. -/
theorem ordConnected_setOf_lt (hJc : OrdConnected J) (hm : ContinuousOn m J)
    (hcrit : ∀ z ∈ J, deriv m z = 0 → m z < b₁) : OrdConnected {X | X ∈ J ∧ m X < b₁} := by
  refine ⟨fun X hX Y hY w hw ↦ ⟨hJc.out hX.1 hY.1 hw, ?_⟩⟩
  have hsub : Icc X Y ⊆ J := hJc.out hX.1 hY.1
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨w, hw⟩ (hm.mono hsub)
  refine (hmax hw).trans_lt ?_
  rcases hz.1.eq_or_lt with rfl | h₁
  · exact hX.2
  rcases hz.2.eq_or_lt with rfl | h₂
  · exact hY.2
  exact hcrit z (hsub hz) (hmax.isLocalMax (Icc_mem_nhds h₁ h₂)).deriv_eq_zero

/-- The part of an interval where a continuous function is above a bound is an interval
when its critical values are above the bound. -/
theorem ordConnected_setOf_gt (hJc : OrdConnected J) (hm : ContinuousOn m J)
    (hcrit : ∀ z ∈ J, deriv m z = 0 → b₀ < m z) : OrdConnected {X | X ∈ J ∧ b₀ < m X} := by
  have h := ordConnected_setOf_lt (m := fun X ↦ -m X) (b₁ := -b₀) hJc hm.neg fun z hz h ↦
    neg_lt_neg (hcrit z hz (by simpa [deriv.fun_neg] using h))
  simpa only [neg_lt_neg_iff] using h

/-- The preimage of a box under a fold model with all critical values inside is contractible as
soon as some value of the model on the fold is inside. -/
theorem contractibleSpace_foldRegion_of_criticalValues (hJc : OrdConnected J)
    (hm : ContinuousOn m J) (hcrit : ∀ z ∈ J, deriv m z = 0 → m z ∈ Ioo b₀ b₁)
    (hx : x₀ ∈ J ∧ b₀ < m x₀ ∧ m x₀ < b₁) :
    ContractibleSpace (foldRegion m J b₀ b₁) :=
  contractibleSpace_foldRegion (ordConnected_setOf_lt hJc hm fun z hz h ↦ (hcrit z hz h).2)
    (ordConnected_setOf_gt hJc hm fun z hz h ↦ (hcrit z hz h).1) hx hm

end CobordismLow.Sites
