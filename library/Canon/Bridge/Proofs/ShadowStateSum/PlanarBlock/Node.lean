/-
The pattern of the plane at a used finger of a planar block.
-/
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.Strips

/-!
# The pattern at a finger

Seen along the verticals the deepened cone and the tubes of the used slots of a finger span, over
each point of the plane, one interval round their common middle.  The points where the cone spans
at least as much as the tubes form the node of the finger; it is the same seen from above and
from below.  The coordinates are relative to the finger.

## Main definitions

* `Canon.CraneYetter.slotHeight`: what the tubes of some slots span over a point;
* `Canon.CraneYetter.nodeEnd`: the two ends of the interval;
* `Canon.CraneYetter.nodePatch`: the node in the plane;
* `Canon.CraneYetter.usedNodeCoord`: the coordinates in the cone of the points over the node.

## Main results

* `Canon.CraneYetter.slotHeight_le_capLow`: above the bottom the cone covers the tubes;
* `Canon.CraneYetter.capHigh_eq_capLow`: the node is the same from both sides.
-/

open Set Real Topology

noncomputable section

namespace Canon.CraneYetter

/-- Half the interval spanned by the tubes of the slots `S` at a point, let off above the bottom. -/
def slotHeight (S : Finset (Fin 4)) (x y : ℝ) : ℝ :=
  ∑ m ∈ S, tubeRadius * √(1 - ((x - (strandPlace m).1) / tubeRadius) ^ 2) *
    unitClamp (1000 * (383 / 16 + 1 / 1000 - y))

/-- The ends of the interval of a finger with the used slots `S`. -/
def nodeEnd (S : Finset (Fin 4)) (up : Bool) (x y : ℝ) : ℝ :=
  if up then capCentre x y + max (slotHeight S x y) (capHigh x y)
  else capCentre x y - max (slotHeight S x y) (capLow x y)

/-- The node of a finger with the used slots `S`, in the plane. -/
def nodePatch (S : Finset (Fin 4)) : Set (ℝ × ℝ) :=
  closure {p | 0 < capLow p.1 p.2} ∩ {p | slotHeight S p.1 p.2 ≤ capLow p.1 p.2}

/-- The coordinates in the cone of the point over a point of the node on one side. -/
def usedNodeCoord (S : Finset (Fin 4)) (up : Bool) (p : ℝ × ℝ) : ℂ × ℝ :=
  (⟨40 / 3 * p.1, 40 / 3 * nodeEnd S up p.1 p.2⟩, 16 * (max (383 / 16) p.2 - 24))

theorem slot_term_eq_zero {m : Fin 4} {x : ℝ} (h : tubeRadius ≤ |x - (strandPlace m).1|) :
    √(1 - ((x - (strandPlace m).1) / tubeRadius) ^ 2) = 0 := by
  refine sqrt_eq_zero'.2 (sub_nonpos.2 ?_)
  rw [← sq_abs, abs_div, abs_of_pos (by norm_num [tubeRadius] : (0 : ℝ) < tubeRadius)]
  exact one_le_pow₀ ((one_le_div (by norm_num [tubeRadius])).2 h)

/-- The columns of two slots are apart. -/
theorem slot_unique {m m' : Fin 4} {x : ℝ} (h : |x - (strandPlace m).1| ≤ tubeRadius)
    (h' : |x - (strandPlace m').1| ≤ tubeRadius) : m = m' := by
  have hd : |(strandPlace m).1 - (strandPlace m').1| ≤ 2 * tubeRadius :=
    (abs_sub_le _ x _).trans (by rw [abs_sub_comm] ; linarith)
  by_contra hne
  rw [tubeRadius] at hd
  obtain ⟨a, b⟩ := abs_le.1 hd
  fin_cases m <;> fin_cases m' <;> simp [strandPlace] at a b hne <;> linarith

theorem slotHeight_nonneg (S : Finset (Fin 4)) (x y : ℝ) : 0 ≤ slotHeight S x y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (by norm_num [tubeRadius]) (sqrt_nonneg _)) (unitClamp_mem _).1

/-- In the column of one of the slots only that slot counts. -/
theorem slotHeight_of_mem {S : Finset (Fin 4)} {m : Fin 4} (hm : m ∈ S) {x : ℝ}
    (h : |x - (strandPlace m).1| ≤ tubeRadius) (y : ℝ) :
    slotHeight S x y = tubeRadius * √(1 - ((x - (strandPlace m).1) / tubeRadius) ^ 2) *
      unitClamp (1000 * (383 / 16 + 1 / 1000 - y)) := by
  refine Finset.sum_eq_single m (fun b _ hb => ?_) fun hn => absurd hm hn
  rw [slot_term_eq_zero (le_of_not_ge fun hb' => hb (slot_unique hb' h)), mul_zero, zero_mul]

/-- Off the columns of the slots the tubes span nothing. -/
theorem slotHeight_eq_zero {S : Finset (Fin 4)} {x : ℝ}
    (h : ∀ m ∈ S, tubeRadius ≤ |x - (strandPlace m).1|) (y : ℝ) : slotHeight S x y = 0 :=
  Finset.sum_eq_zero fun m hm => by rw [slot_term_eq_zero (h m hm), mul_zero, zero_mul]

/-- Either the tubes span nothing or one column has the point. -/
theorem slotHeight_cases (S : Finset (Fin 4)) (x y : ℝ) : slotHeight S x y = 0 ∨
    ∃ m ∈ S, |x - (strandPlace m).1| < tubeRadius := by
  by_cases h : ∃ m ∈ S, |x - (strandPlace m).1| < tubeRadius
  · exact .inr h
  · exact .inl (slotHeight_eq_zero (fun m hm => not_lt.1 fun h' => h ⟨m, hm, h'⟩) y)

theorem slotHeight_le (S : Finset (Fin 4)) (x y : ℝ) : slotHeight S x y ≤ tubeRadius := by
  rcases slotHeight_cases S x y with h | ⟨m, hm, h⟩
  · rw [h]; norm_num [tubeRadius]
  · rw [slotHeight_of_mem hm h.le, mul_assoc]
    refine mul_le_of_le_one_right (by norm_num [tubeRadius]) ?_
    have hq := sq_nonneg ((x - (strandPlace m).1) / tubeRadius)
    exact mul_le_one₀ ((sqrt_le_left zero_le_one).2 (by linarith)) (unitClamp_mem _).1
      (unitClamp_mem _).2

@[fun_prop]
theorem continuous_slotHeight (S : Finset (Fin 4)) :
    Continuous fun p : ℝ × ℝ => slotHeight S p.1 p.2 :=
  continuous_finsetSum _ fun _ _ => (continuous_const.mul (Real.continuous_sqrt.comp
    (continuous_const.sub (((continuous_fst.sub continuous_const).div_const _).pow 2)))).mul
      (continuous_unitClamp.comp (continuous_const.mul (continuous_const.sub continuous_snd)))

/-- In the column of a slot the line keeps clear of the rim by more than twice a radius. -/
theorem column_bounds (m : Fin 4) {x : ℝ} (h : |x - (strandPlace m).1| ≤ tubeRadius) :
    |x| ≤ 24 / 1000 ∧ 1 / 100 ≤ capHalf x + capMiddle x := by
  have hx : |x| ≤ 24 / 1000 := by
    rw [tubeRadius, abs_le] at h
    rw [abs_le]
    fin_cases m <;> simp [strandPlace] at h <;> constructor <;> linarith [h.1, h.2]
  refine ⟨hx, ?_⟩
  rw [capMiddle_strand m h]
  have key : 1 / 100 - (strandPlace m).2 ≤ capHalf x := by
    refine le_sqrt_of_sq_le ?_
    rw [tubeRadius, abs_le] at h
    fin_cases m <;> simp [strandPlace] at h ⊢ <;> nlinarith [h.1, h.2]
  linarith

/-- Above the bottom the cone covers the tubes. -/
theorem slotHeight_le_capLow (S : Finset (Fin 4)) (x : ℝ) {y : ℝ} (hy : 383 / 16 ≤ y) :
    slotHeight S x y ≤ capLow x y := by
  rcases slotHeight_cases S x y with h | ⟨m, hm, h⟩
  · rw [h]; exact capLow_nonneg x y
  obtain ⟨hx, hwf⟩ := column_bounds m h.le
  rcases le_total (383 / 16 + 1 / 1000) y with hhi | hlo
  · rw [slotHeight_of_mem hm h.le,
      show unitClamp (1000 * (383 / 16 + 1 / 1000 - y)) = 0 by
        simp only [unitClamp]; rw [min_eq_right (by linarith), max_eq_left (by linarith)],
      mul_zero]
    exact capLow_nonneg x y
  refine (slotHeight_le S x y).trans ?_
  have hx' : |x| < 3 / 80 := by linarith
  have hw := capHalf_pos hx'
  have hsq : x ^ 2 ≤ (24 / 1000) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [capLow, capShare]
  split_ifs with hy'
  · rw [show y = 383 / 16 from le_antisymm hy' hy, sub_self, zero_div, sub_zero,
      max_eq_right zero_le_one, mul_one, tubeRadius]
    linarith
  · have hR : coneRadiusAt y = 3 / 80 - 6 / 5 * (y - 383 / 16) := max_eq_right (by linarith)
    have hs : 1 / 50 ≤ √(coneRadiusAt y ^ 2 - x ^ 2) := by
      refine le_sqrt_of_sq_le ?_
      rw [hR]
      nlinarith
    rw [mul_div_assoc', le_div_iff₀ hw, tubeRadius]
    calc 1 / 250 * capHalf x ≤ 1 / 250 * (3 / 80) := by gcongr; exact capHalf_le x
      _ ≤ 1 / 100 * (1 / 50) := by norm_num
      _ ≤ _ := by gcongr

/-- Where the cone spans no more than the tubes below the line, it spans as much above. -/
theorem capHigh_eq_capLow (S : Finset (Fin 4)) {x y : ℝ}
    (h : capLow x y ≤ slotHeight S x y) : capHigh x y = capLow x y := by
  rcases eq_or_ne (capMiddle x) 0 with hf | hf
  · simp [capHigh, hf]
  have hx : |x| < 3 / 80 := not_le.1 fun hx => hf (capMiddle_eq_zero hx)
  have hw := capHalf_pos hx
  have hwf : 0 < capHalf x + capMiddle x := by linarith [neg_capMiddle_lt hx]
  rcases slotHeight_cases S x y with h0 | ⟨m, hm, hm'⟩
  · rw [h0] at h
    have hs : capShare x y = 0 := by
      have h1 : capLow x y = 0 := h.antisymm (capLow_nonneg x y)
      exact (mul_eq_zero.1 h1).resolve_left hwf.ne'
    simp [capHigh, capLow, hs]
  obtain ⟨hx', hwf'⟩ := column_bounds m hm'.le
  by_cases hy : y ≤ 383 / 16
  · have hs : capShare x y ≤ 1 / 2 := by
      by_contra hs
      have := slotHeight_le S x y
      have : 1 / 100 * (1 / 2) ≤ capLow x y := by
        rw [capLow]; gcongr; exact (not_le.1 hs).le
      simp only [tubeRadius] at *
      linarith
    rw [capHigh, if_pos hy, max_eq_left (by linarith)]
    simp
  · rw [not_le] at hy
    have he := h.antisymm (slotHeight_le_capLow S x hy.le)
    have hle := slotHeight_le S x y
    by_cases hz : capShare x y = 0
    · simp [capHigh, capLow, hz]
    exfalso
    rcases le_total (383 / 16 + 1 / 1000) y with hhi | hlo
    · rw [slotHeight_of_mem hm hm'.le,
        show unitClamp (1000 * (383 / 16 + 1 / 1000 - y)) = 0 by
          simp only [unitClamp]; rw [min_eq_right (by linarith), max_eq_left (by linarith)],
        mul_zero] at he
      exact hz ((mul_eq_zero.1 he).resolve_left hwf.ne')
    · have hsq : x ^ 2 ≤ (24 / 1000) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx' 2
      have hR : coneRadiusAt y = 3 / 80 - 6 / 5 * (y - 383 / 16) := max_eq_right (by linarith)
      have hs : 1 / 50 ≤ √(coneRadiusAt y ^ 2 - x ^ 2) := by
        refine le_sqrt_of_sq_le ?_
        rw [hR]
        nlinarith
      have hlow : 1 / 190 < capLow x y := by
        rw [capLow, capShare, if_neg (not_le.2 hy), mul_div_assoc', lt_div_iff₀ hw]
        calc 1 / 190 * capHalf x ≤ 1 / 190 * (3 / 80) := by gcongr; exact capHalf_le x
          _ < 1 / 100 * (1 / 50) := by norm_num
          _ ≤ _ := by gcongr
      simp only [tubeRadius] at hle
      linarith

end Canon.CraneYetter

end
