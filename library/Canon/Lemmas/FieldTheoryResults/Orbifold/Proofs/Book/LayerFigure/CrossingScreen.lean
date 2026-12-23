/-
The screens of a crossing in a layer and the linear maps between them.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.GermMotion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LegShape

/-!
# The screens of a crossing in a layer

In a tetrahedron of a layer the coupon has to be seen upright, and the outside as the staggered
layer.  The linear maps between the two screens keep the depth and the orientation; on the way
the direction of a strand leg passes the horizontal once where the two screens disagree, the
other legs stay above or below, and the framings stay towards the viewer.

## Main definitions

* `FieldTheoryResults.Orbifold.poleChart`, `couponChart`: depth and screen at a pole and at the coupon.
* `FieldTheoryResults.Orbifold.twistMap`: the maps from the first to the second.
* `FieldTheoryResults.Orbifold.legPath`: the screen directions of a leg along them.

## Main results

* `FieldTheoryResults.Orbifold.twistMap_det_pos`: orientation.
* `FieldTheoryResults.Orbifold.legPath_eq`, `legEnd_cases`, `legPath_beyond`: the directions of the legs.
* `FieldTheoryResults.Orbifold.framePath_ne_zero`: the framings.
-/

open Set RibbonGraphB DefectTQFT.DualModel

noncomputable section

namespace FieldTheoryResults.Orbifold

/-! ### The charts -/

/-- **The screen at a pole**: across the difference of the weights of the two outer corners, up
the weight of the new one less a quarter, staggered by `K` for the slots and gaps. -/
def poleScreen (above i : Bool) (K : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  ((outward above * (p.1 + p.2.1) - p.2.2) / 2,
    (p.1 + p.2.1 + outward above * (p.2.2 - (p.1 - p.2.1))) / 4 -
      outward i * K * ((outward above * (p.1 + p.2.1) - p.2.2) / 2))

/-- The depth and the screen at a pole. -/
def poleChart (above i : Bool) (K : ℝ) : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.1 - p.2.1, poleScreen above i K p)
      invFun := fun q =>
        ((outward above * (2 * q.2.1) + 4 * (q.2.2 + outward i * K * q.2.1) +
            outward above * q.1 + 2 * q.1) / 4,
          (outward above * (2 * q.2.1) + 4 * (q.2.2 + outward i * K * q.2.1) +
            outward above * q.1 - 2 * q.1) / 4,
          (outward above * (4 * (q.2.2 + outward i * K * q.2.1)) + q.1 - 2 * q.2.1) / 2)
      map_add' := fun p q => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [poleScreen] <;> ring
      map_smul' := fun c p => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [poleScreen] <;> ring
      left_inv := fun p => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> cases above <;>
          simp [poleScreen, outward] <;> ring
      right_inv := fun q => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> cases above <;>
          simp [poleScreen, outward] <;> ring_nf }

theorem poleChart_apply (above i : Bool) (K : ℝ) (p : ℝ × ℝ × ℝ) :
    poleChart above i K p = (p.1 - p.2.1, poleScreen above i K p) :=
  rfl

/-- The depth and the upright screen of a coupon. -/
def couponChart (i : Bool) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (p.1 - p.2.1, outward i * (p.1 + p.2.1), outward i * p.2.2)
      map_add' := fun p q => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
      map_smul' := fun c p => by refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring }

theorem couponChart_apply (i : Bool) (p : ℝ × ℝ × ℝ) :
    couponChart i p = (p.1 - p.2.1, outward i * (p.1 + p.2.1), outward i * p.2.2) :=
  rfl

/-- **The maps from the upright coupon to the pole.** -/
def twistMap (above i : Bool) (K τ : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  ((poleChart above i K).symm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).comp
    ((1 - τ) • couponChart i + τ • (poleChart above i K : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ))

theorem poleChart_twistMap (above i : Bool) (K τ : ℝ) (p : ℝ × ℝ × ℝ) :
    poleChart above i K (twistMap above i K τ p) =
      (1 - τ) • couponChart i p + τ • poleChart above i K p := by
  simp [twistMap]

theorem twistMap_one (above i : Bool) (K : ℝ) :
    twistMap above i K 1 = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun p => (poleChart above i K).injective ?_
  simp [poleChart_twistMap]

/-- **The maps keep the orientation.** -/
theorem twistMap_det_pos (above i : Bool) {K : ℝ} (hK : 1 ≤ K) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    0 < (twistMap above i K τ).det := by
  set Φ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := (1 - τ) • couponChart i +
    τ • (poleChart above i K : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) with hΦ
  have e : (poleChart above i K : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).det *
      (twistMap above i K τ).det = Φ.det := by
    simp only [ContinuousLinearMap.det]
    rw [← LinearMap.det_comp]
    congr 1
    refine LinearMap.ext fun p => ?_
    simp [hΦ, poleChart_twistMap]
  have h₁ : (poleChart above i K : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).det = 1 / 2 := by
    rw [clm_det_eq_det3]
    cases above <;> cases i <;>
      simp [poleChart_apply, poleScreen, det3, outward] <;> ring_nf
  have h₂ : 0 < Φ.det := by
    obtain ⟨h₀, h₁⟩ := hτ
    rw [hΦ, clm_det_eq_det3]
    have hq : 0 ≤ (1 - τ) * τ * (K - 1) :=
      mul_nonneg (mul_nonneg (by linarith) h₀) (by linarith)
    cases above <;> cases i <;>
      simp [poleChart_apply, couponChart_apply, poleScreen, det3, outward] <;>
      nlinarith [sq_nonneg (1 - τ - τ / 2), sq_nonneg (1 - τ + τ / 2), sq_nonneg (1 - τ),
        sq_nonneg τ]
  rw [h₁] at e
  linarith

/-! ### The directions of the legs -/

/-- The direction of a leg beyond a quarter. -/
def rayDir (j : Fin 4) : ℝ × ℝ × ℝ :=
  if isUpper j then (side j, 0, 1) else (0, side j, -1)

/-- The corner of the screen to which a leg runs at the coupon. -/
def twistCorner (i : Bool) (j : Fin 4) : Bool × Bool :=
  (i == isUpper j, i == isRight j)

theorem twistCorner_injective (i : Bool) : Function.Injective (twistCorner i) := by
  cases i <;> decide

/-- Whether a leg is a strand of the layer: its far direction is straight up or down. -/
def isStrand (above i : Bool) (j : Fin 4) : Bool :=
  (twistCorner i j).1 == (above == (twistCorner i j).2)

/-- Whether a leg has to turn: a strand where pole and coupon disagree. -/
def isBent (above i : Bool) (j : Fin 4) : Bool :=
  (above != i) && isStrand above i j

/-- The screen direction of a leg along the maps. -/
def legPath (above i : Bool) (K : ℝ) (j : Fin 4) (τ : ℝ) : ℝ × ℝ :=
  (1 - τ) • (outward i * side j, outward i * outward (isUpper j)) +
    τ • poleScreen above i K (rayDir j)

/-- The far direction of a leg, outwards and in the direction of its corner. -/
def legEnd (above i : Bool) (K : ℝ) (j : Fin 4) : ℝ × ℝ :=
  (outward (twistCorner i j).2 * (poleScreen above i K (rayDir j)).1,
    outward (twistCorner i j).1 * (poleScreen above i K (rayDir j)).2)

theorem outward_beq (p q : Bool) : outward (p == q) = outward p * outward q := by
  cases p <;> cases q <;> simp [outward]

/-- The directions in the signs of the corner. -/
theorem legPath_eq (above i : Bool) (K : ℝ) (j : Fin 4) (τ : ℝ) :
    outward (twistCorner i j).2 * (legPath above i K j τ).1 =
        (1 - τ) + τ * (legEnd above i K j).1 ∧
      outward (twistCorner i j).1 * (legPath above i K j τ).2 =
        (1 - τ) + τ * (legEnd above i K j).2 := by
  have hi : outward i * outward i = 1 := by cases i <;> simp [outward]
  simp only [legPath, legEnd, twistCorner, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, outward_beq, side_eq_outward]
  constructor
  · cases i <;> cases isRight j <;> simp [outward] <;> ring
  · cases i <;> cases isUpper j <;> simp [outward] <;> ring

/-- **The far directions**: an outer leg keeps its height and has crossed over where pole and
coupon disagree, a strand is straight, on the other side of the horizontal where they disagree. -/
theorem legEnd_cases (above i : Bool) {K : ℝ} (hK : 1 ≤ K) (j : Fin 4) :
    (isStrand above i j = false →
      (legEnd above i K j).1 = outward (above == i) ∧ 3 / 4 ≤ (legEnd above i K j).2) ∧
    (isStrand above i j = true → (legEnd above i K j).1 = 0 ∧
      ((above = i → 1 / 4 ≤ (legEnd above i K j).2) ∧
        (above ≠ i → -(3 / 4) ≤ (legEnd above i K j).2 ∧
          (legEnd above i K j).2 ≤ -(1 / 4)))) := by
  cases above <;> cases i <;> fin_cases j <;>
    simp [isStrand, twistCorner, legEnd, poleScreen, rayDir, isUpper, isRight, side, outward] <;>
    norm_num <;> linarith

/-- A leg beside a strand: an outer one keeps one sign of its corner, a strand neither. -/
theorem twistCorner_of_strand : ∀ (above i : Bool) (j j' : Fin 4), isStrand above i j = true →
    j' ≠ j → (isStrand above i j' = false →
      (twistCorner i j').1 = (twistCorner i j).1 ∧ (twistCorner i j').2 = !(twistCorner i j).2 ∨
      (twistCorner i j').1 = !(twistCorner i j).1 ∧ (twistCorner i j').2 = (twistCorner i j).2) ∧
    (isStrand above i j' = true → (twistCorner i j').1 = (!(twistCorner i j).1) ∧
      (twistCorner i j').2 = !(twistCorner i j).2) := by
  decide

/-- **A bent leg is the farther one**: at one place along the maps, where it is at one height with
another leg, it is farther out on its side. -/
theorem legPath_beyond {above i : Bool} {K : ℝ} (hK : 1 ≤ K) {j j' : Fin 4}
    (hb : isBent above i j = true) (hne : j' ≠ j) {τ a : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Ioo (0 : ℝ) 1)
    (e : a * (legPath above i K j τ).2 = (1 - a) * (legPath above i K j' τ).2) :
    (1 - a) * (outward (twistCorner i j).2 * (legPath above i K j' τ).1) <
      a * (outward (twistCorner i j).2 * (legPath above i K j τ).1) := by
  simp only [isBent, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
  obtain ⟨hai, hs⟩ := hb
  obtain ⟨hx, hy⟩ := legPath_eq above i K j τ
  obtain ⟨hx', hy'⟩ := legPath_eq above i K j' τ
  obtain ⟨hX, -, hY⟩ := (legEnd_cases above i hK j).2 hs
  obtain ⟨hY₀, hY₁⟩ := hY hai
  obtain ⟨ha₀, ha₁⟩ := ha
  obtain ⟨hτ₀, hτ₁⟩ := hτ
  have hoff : (above == i) = false := by simpa using hai
  have hcorner : ∀ x : Bool, outward x * outward x = 1 := fun x => by cases x <;> simp [outward]
  set Xe := (legEnd above i K j).1
  set Ye := (legEnd above i K j).2
  set x' := outward (twistCorner i j').2 * (legPath above i K j' τ).1
  set y' := outward (twistCorner i j').1 * (legPath above i K j' τ).2
  rw [hx, hX, mul_zero, add_zero]
  cases hs' : isStrand above i j'
  · obtain ⟨hX', hY'⟩ := (legEnd_cases above i hK j').1 hs'
    rw [hX', hoff] at hx'
    simp only [outward, Bool.false_eq_true, if_false] at hx'
    have hy₀ : 0 < y' := by
      rw [hy']
      nlinarith [mul_le_mul_of_nonneg_left hY' hτ₀]
    have hc := (twistCorner_of_strand above i j j' hs hne).1 hs'
    rcases hc with ⟨ht, hr⟩ | ⟨ht, hr⟩
    · have hr' : outward (twistCorner i j).2 * (legPath above i K j' τ).1 = -x' := by
        simp only [x', hr]
        cases (twistCorner i j).2 <;> simp [outward]
      have hY0 : a * ((1 - τ) + τ * Ye) = (1 - a) * y' := by
        rw [← hy]
        simp only [y', ht]
        linear_combination outward (twistCorner i j).1 * e
      have hpos : 0 < (1 - τ) + τ * Ye := by
        by_contra h
        nlinarith [mul_pos (sub_pos.2 ha₁) hy₀]
      rw [hr', hx']
      have hkey : (2 * τ - 1) * ((1 - τ) + τ * Ye) < (1 - τ) * y' := by
        rw [hy'] at hy₀ ⊢
        nlinarith [mul_le_mul_of_nonneg_left hY₁ hτ₀, mul_le_mul_of_nonneg_left hY' hτ₀]
      by_contra h
      nlinarith [mul_lt_mul_of_pos_left hkey ha₀]
    · have hr' : outward (twistCorner i j).2 * (legPath above i K j' τ).1 = x' := by
        simp only [x', hr]
      have hY0 : a * ((1 - τ) + τ * Ye) = -((1 - a) * y') := by
        rw [← hy]
        simp only [y', ht]
        cases (twistCorner i j).1 <;> simp [outward] <;> linear_combination e
      have hneg : (1 - τ) + τ * Ye < 0 := by
        by_contra h
        nlinarith [mul_pos (sub_pos.2 ha₁) hy₀]
      rw [hr', hx']
      have hτh : 1 / 2 < τ := by
        by_contra h
        nlinarith [mul_le_mul_of_nonneg_left hY₀ hτ₀]
      nlinarith
  · obtain ⟨hX', -, hY'⟩ := (legEnd_cases above i hK j').2 hs'
    obtain ⟨hY'₀, hY'₁⟩ := hY' hai
    have hc := (twistCorner_of_strand above i j j' hs hne).2 hs'
    rw [hX', mul_zero, add_zero] at hx'
    have hr' : outward (twistCorner i j).2 * (legPath above i K j' τ).1 = -(1 - τ) := by
      rw [← hx']
      simp only [x', hc.2]
      cases (twistCorner i j).2 <;> simp [outward]
    have hY0 : a * ((1 - τ) + τ * Ye) = -((1 - a) * y') := by
      rw [← hy]
      simp only [y', hc.1]
      cases (twistCorner i j).1 <;> simp [outward] <;> linear_combination e
    rw [hr']
    rcases hτ₁.eq_or_lt with h | h
    · subst h
      rw [hy'] at hY0
      nlinarith
    · nlinarith

/-! ### The framings -/

/-- Half the difference of the first and the last vertex of the face of a leg. -/
def faceFraming (j : Fin 4) : ℝ × ℝ × ℝ :=
  (1 / 2 : ℝ) • (vertex (firstVertex j) - vertex (lastVertex j))

/-- **No framing points away from the viewer along the maps**: a combination of the framing and
the direction of its leg with depth not positive is not seen as a point. -/
theorem framePath_ne_zero (above i : Bool) {K : ℝ} (hK : 1 ≤ K) (j : Fin 4) {τ ρ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    (poleChart above i K (twistMap above i K τ
      (ρ • faceFraming j - (side j * outward (isUpper j)) • rayDir j))).2 ≠ 0 := by
  obtain ⟨hτ₀, hτ₁⟩ := hτ
  obtain ⟨hρ₀, hρ₁⟩ := hρ
  rw [poleChart_twistMap]
  intro h
  simp only [Prod.snd_add, Prod.smul_snd, Prod.ext_iff, Prod.fst_zero,
    Prod.snd_zero] at h
  obtain ⟨h₁, h₂⟩ := h
  have hq : 0 ≤ (1 - τ) * (K - 1) := mul_nonneg (by linarith) (by linarith)
  cases above <;> cases i <;> fin_cases j <;>
    simp [couponChart_apply, poleChart_apply, poleScreen, rayDir, faceFraming, vertex,
      firstVertex, lastVertex, isUpper, side, outward] at h₁ h₂ <;>
    nlinarith [mul_nonneg hq hρ₀, mul_nonneg (sub_nonneg.2 hτ₁) hρ₀, mul_nonneg hτ₀ hρ₀,
      mul_nonneg hτ₀ (sub_nonneg.2 hρ₁)]

end FieldTheoryResults.Orbifold

end
