/-
Boxes round the vertices of the lifted core.
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.Lift

/-!
# Boxes at the vertices

Near the vertex `i` the lifted core lies in a plane: the vertical plane through the line of the
vertices up to the last mark, and the plane of slope `tilt` through this line from there on.  In
coordinates adapted to this plane it consists of straight segments from the vertex.

## Main definitions

* `SkeinStructure.GraphBasis.boxCoord`, `ofBoxCoord`: the coordinates at the vertex `i`.
* `SkeinStructure.GraphBasis.boxSize`, `boxHeight`: the half sides of the coupons.

## Main results

* `SkeinStructure.GraphBasis.boxCoord_railPoint`, `boxCoord_vaultPoint`: the segments.
* `SkeinStructure.GraphBasis.liftedCore_window_iff`: near a vertex the lifted core consists of
  segments from it.
-/

open Set

noncomputable section

namespace SkeinStructure.GraphBasis

variable (G n : ℕ)

/-- The half length of a coupon along the line of the vertices. -/
def boxSize : ℝ := min (gap n / 100) (sheetHeight G / 100)

/-- The half height of a coupon. -/
def boxHeight : ℝ := boxSize G n * slope G / 4

/-- A coupon has positive length. -/
theorem boxSize_pos : 0 < boxSize G n :=
  lt_min (div_pos (gap_pos n) (by norm_num)) (div_pos (sheetHeight_pos G) (by norm_num))

/-- A coupon has positive height. -/
theorem boxHeight_pos : 0 < boxHeight G n :=
  div_pos (mul_pos (boxSize_pos G n) (slope_pos G)) (by norm_num)

/-- The coupons are short. -/
theorem boxSize_le : boxSize G n ≤ 1 / 800 :=
  (min_le_left _ _).trans (by linarith [gap_le n])

/-- A coupon is short against the gaps of the vertices. -/
theorem boxSize_le_gap : boxSize G n ≤ gap n / 100 := min_le_left _ _

/-- A coupon is short against the half height of the handlebody. -/
theorem boxSize_le_sheetHeight : boxSize G n ≤ sheetHeight G / 100 := min_le_right _ _

/-- A coupon is low against its length. -/
theorem boxHeight_le : boxHeight G n ≤ boxSize G n / 16 := by
  have := mul_le_mul_of_nonneg_left (slope_le G) (boxSize_pos G n).le
  simp only [boxHeight]
  linarith

/-- The coordinates at the vertex `i`: the abscissa, the height in the plane of the vertex and
the distance from this plane. -/
def boxCoord (i : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if i ≤ n then (p.1 - node n i, p.2.2, p.2.1 + 3 / 2)
  else (p.1 - node n i, p.2.1 + 3 / 2, p.2.2 - tilt G * (p.2.1 + 3 / 2))

/-- The point with the given coordinates at the vertex `i`. -/
def ofBoxCoord (i : ℕ) (d : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if i ≤ n then (node n i + d.1, -(3 / 2) + d.2.2, d.2.1)
  else (node n i + d.1, -(3 / 2) + d.2.1, d.2.2 + tilt G * d.2.1)

/-- The point with the coordinates of a point is that point. -/
theorem ofBoxCoord_boxCoord (i : ℕ) (p : ℝ × ℝ × ℝ) :
    ofBoxCoord G n i (boxCoord G n i p) = p := by
  unfold ofBoxCoord boxCoord
  split_ifs <;> simp

/-- The coordinates of the point with given coordinates are these. -/
theorem boxCoord_ofBoxCoord (i : ℕ) (d : ℝ × ℝ × ℝ) :
    boxCoord G n i (ofBoxCoord G n i d) = d := by
  unfold ofBoxCoord boxCoord
  split_ifs <;> simp

/-- The first coordinate is the abscissa counted from the vertex. -/
theorem fst_boxCoord (i : ℕ) (p : ℝ × ℝ × ℝ) : (boxCoord G n i p).1 = p.1 - node n i := by
  unfold boxCoord; split_ifs <;> rfl

/-- The coordinates at a vertex are continuous. -/
theorem continuous_boxCoord (i : ℕ) : Continuous (boxCoord G n i) := by
  unfold boxCoord; split_ifs <;> fun_prop

/-- The point depends continuously on its coordinates. -/
theorem continuous_ofBoxCoord (i : ℕ) : Continuous (ofBoxCoord G n i) := by
  unfold ofBoxCoord; split_ifs <;> fun_prop

/-- The windows of two vertices are disjoint. -/
theorem eq_of_abs_node_sub_lt {i l : ℕ} (h : |node n i - node n l| < gap n) : i = l := by
  have key : ∀ a b : ℕ, a < b → gap n ≤ node n b - node n a := fun a b hab =>
    (node_succ_sub_mem n a).1.trans
      (sub_le_sub_right ((strictMono_node n).monotone hab) _)
  rw [abs_lt] at h
  rcases lt_trichotomy i l with hl | rfl | hl
  · linarith [key i l hl]
  · rfl
  · linarith [key l i hl]

/-- The windows round the vertices are disjoint. -/
theorem eq_of_mem_windows {i l : ℕ} {a : ℝ} (hi : |a - node n i| ≤ 2 * boxSize G n)
    (hl : |a - node n l| ≤ 2 * boxSize G n) : i = l := by
  refine eq_of_abs_node_sub_lt n ?_
  have := boxSize_le_gap G n
  have := gap_pos n
  rw [abs_le] at hi hl
  rw [abs_lt]
  constructor <;> linarith

/-- In the window of a vertex the share of the plane of the holes is constant. -/
theorem blend_of_mem_window {i : ℕ} {a : ℝ} (ha : |a - node n i| ≤ 2 * boxSize G n) :
    blend a = if i ≤ n then 0 else 1 := by
  have := boxSize_le G n
  rw [abs_le] at ha
  split_ifs with h
  · refine blend_of_le ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [node_zero] at ha; linarith
    · have := node_mark_mem n ⟨i - 1, by omega⟩
      simp only [show i - 1 + 1 = i by omega] at this
      linarith [this.2]
  · refine blend_of_ge ?_
    have := (strictMono_node n).monotone (show n + 1 ≤ i by omega)
    rw [node_right] at this
    linarith

/-- An arch at its end `i` is a segment in the plane of the vertex. -/
theorem boxCoord_railPoint {i : ℕ} {a : ℝ} (ha : |a - node n i| ≤ 2 * boxSize G n) {r : ℝ}
    (hr : r = |a - node n i|) :
    boxCoord G n i (railPoint G a r) = (a - node n i, slope G * |a - node n i|, 0) := by
  have hb := blend_of_mem_window G n ha
  subst hr
  unfold boxCoord railPoint
  split_ifs with h
  · rw [hb, if_pos h]; simp
  · rw [hb, if_neg h]; simp

/-- In the window of a vertex the arches are straight. -/
theorem rise_of_mem_window {i : ℕ} (hi : i ≤ lastNode G n) {a : ℝ}
    (ha : |a - node n i| ≤ 2 * boxSize G n)
    (hI : a ∈ Icc (node n 0) (node n (lastNode G n))) : rise G n a = |a - node n i| := by
  have := boxSize_le_gap G n
  have hg := gap_pos n
  rw [abs_le] at ha
  rcases le_total (node n i) a with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    rcases hi.eq_or_lt with rfl | hi'
    · rw [le_antisymm hI.2 h, rise_node G n _ le_rfl, sub_self]
    · rw [rise_eq G n hi' ⟨h, by linarith [(node_succ_sub_mem n i).1]⟩,
        arch_near_left n (by linarith)]
  · rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub]
    obtain rfl | ⟨l, rfl⟩ : i = 0 ∨ ∃ l, i = l + 1 :=
      (Nat.eq_zero_or_pos i).imp id fun h => ⟨i - 1, by omega⟩
    · rw [le_antisymm h hI.1, rise_node G n 0 hi, sub_self]
    · rw [rise_eq G n (show l < lastNode G n by omega)
        ⟨by linarith [(node_succ_sub_mem n l).1], h⟩, arch_near_right n (by linarith)]

/-- The two ends of a dome are the only vertices in its span. -/
theorem eq_or_eq_of_mem_dome {i j : ℕ} {a : ℝ} (ha : |a - node n i| ≤ 2 * boxSize G n)
    (hj : |a - centre j| ≤ 7 / 5) : i = n + 2 + 2 * j ∨ i = n + 3 + 2 * j := by
  have := boxSize_le_gap G n
  have := gap_pos n
  rw [abs_le] at ha hj
  have h1 := node_holeLeft n j
  have h2 := node_holeRight n j
  by_contra h
  rcases lt_or_ge i (n + 2 + 2 * j) with hi | hi
  · linarith [(node_succ_sub_mem n i).1,
      (strictMono_node n).monotone (show i + 1 ≤ n + 2 + 2 * j by omega)]
  · have := (node_succ_sub_mem n (n + 3 + 2 * j)).1
    linarith [(strictMono_node n).monotone (show n + 3 + 2 * j + 1 ≤ i by omega)]

/-- Near a foot of a dome the distance from the foot is that to the rim of the hole. -/
theorem abs_sub_node_of_dome {i j : ℕ} (hi : i = n + 2 + 2 * j ∨ i = n + 3 + 2 * j) {a : ℝ}
    (ha : |a - node n i| ≤ 2 * boxSize G n) (hj : |a - centre j| ≤ 7 / 5) :
    |a - node n i| = 7 / 5 - |a - centre j| := by
  have := boxSize_le G n
  rw [abs_le] at ha hj
  rcases hi with rfl | rfl
  · rw [node_holeLeft] at ha ⊢
    rw [abs_of_nonneg (by linarith [hj.1]), abs_of_neg (show a - centre j < 0 by linarith [ha.2])]
    ring
  · rw [node_holeRight] at ha ⊢
    rw [abs_of_nonpos (by linarith [hj.2]), abs_of_pos (show 0 < a - centre j by linarith [ha.1])]
    ring

/-- A dome at one of its ends is a segment in the plane of the vertex. -/
theorem boxCoord_vaultPoint {i j : ℕ} {a : ℝ} (ha : |a - node n i| ≤ 2 * boxSize G n)
    (hj : |a - centre j| ≤ 7 / 5) :
    boxCoord G n i (vaultPoint G j a) = (a - node n i, 25 * |a - node n i|, 0) := by
  have hi := eq_or_eq_of_mem_dome G n ha hj
  have he := abs_sub_node_of_dome G n hi ha hj
  have := boxSize_le G n
  have hd : dome j a = 25 * |a - node n i| := by
    rw [dome_near (by linarith), he]
  have hn : ¬ i ≤ n := by omega
  simp [boxCoord, vaultPoint, vault, hn, hd]

/-- A segment to a mark at its foot is vertical. -/
theorem boxCoord_post (m : Fin n) (z : ℝ) :
    boxCoord G n ((m : ℕ) + 1) (node n ((m : ℕ) + 1), -(3 / 2), z) = (0, z, 0) := by
  rw [boxCoord, if_pos (by omega)]
  simp

/-- The segments of the lifted core at the vertex `i`: the ends of arches, of domes and of the
segments to the marks. -/
def IsRay (i : ℕ) (d : ℝ × ℝ × ℝ) : Prop :=
  d.2.2 = 0 ∧
    ((d.2.1 = slope G * |d.1| ∧ (i = 0 → 0 ≤ d.1) ∧ (i = lastNode G n → d.1 ≤ 0)) ∨
      (∃ j < G, (i = n + 2 + 2 * j ∧ 0 ≤ d.1 ∨ i = n + 3 + 2 * j ∧ d.1 ≤ 0) ∧
        d.2.1 = 25 * |d.1|) ∨
      ∃ m : Fin n, i = (m : ℕ) + 1 ∧ d.1 = 0 ∧ d.2.1 ∈ Icc 0 (sheetHeight G))

/-- A segment to a mark, as a point of space. -/
theorem post_mem_liftedCore (m : Fin n) {z : ℝ} (hz : z ∈ Icc 0 (sheetHeight G)) :
    (node n ((m : ℕ) + 1), -(3 / 2), z) ∈ liftedCore G n :=
  Or.inr ⟨⟨m, rfl⟩, hz⟩

/-- The arches lie on the lifted core. -/
theorem railPoint_mem_liftedCore {a : ℝ} (ha : a ∈ Icc (node n 0) (node n (lastNode G n))) :
    railPoint G a (rise G n a) ∈ liftedCore G n := by
  rw [railPoint_rise]
  exact Or.inl ⟨rail_mem_core G n ⟨node_zero n ▸ ha.1, ha.2⟩, rfl⟩

/-- The domes lie on the lifted core. -/
theorem vaultPoint_mem_liftedCore {j : ℕ} (hj : j < G) {a : ℝ} (ha : |a - centre j| ≤ 7 / 5) :
    vaultPoint G j a ∈ liftedCore G n := by
  rw [vaultPoint_eq G n ha]
  exact Or.inl ⟨Or.inr ⟨j, hj, ha, rfl⟩, rfl⟩

/-- The kinds of points of the lifted core. -/
theorem liftedCore_cases {p : ℝ × ℝ × ℝ} (hp : p ∈ liftedCore G n) :
    (p.1 ∈ Icc (node n 0) (node n (lastNode G n)) ∧ p = railPoint G p.1 (rise G n p.1)) ∨
      (∃ j < G, |p.1 - centre j| ≤ 7 / 5 ∧ p = vaultPoint G j p.1) ∨
      ∃ m : Fin n, ∃ z ∈ Icc 0 (sheetHeight G), p = (node n ((m : ℕ) + 1), -(3 / 2), z) := by
  rcases hp with ⟨⟨ha, hy⟩ | ⟨j, hj, hja, hy⟩, hz⟩ | ⟨⟨m, hm⟩, hz⟩
  · refine Or.inl ⟨node_zero n ▸ ha, ?_⟩
    rw [railPoint_rise]
    exact Prod.ext rfl (Prod.ext hy (hz.trans (congrArg (fun y => height G n (p.1, y)) hy)))
  · refine Or.inr (Or.inl ⟨j, hj, hja, ?_⟩)
    rw [vaultPoint_eq G n hja]
    exact Prod.ext rfl (Prod.ext hy (hz.trans (congrArg (fun y => height G n (p.1, y)) hy)))
  · exact Or.inr (Or.inr ⟨m, p.2.2, hz,
      Prod.ext (congrArg Prod.fst hm).symm (Prod.ext (congrArg Prod.snd hm).symm rfl)⟩)

/-- **Near a vertex the lifted core consists of the segments from it.** -/
theorem liftedCore_window_iff {i : ℕ} (hi : i ≤ lastNode G n) {p : ℝ × ℝ × ℝ}
    (hp : |p.1 - node n i| ≤ 2 * boxSize G n) :
    p ∈ liftedCore G n ↔ IsRay G n i (boxCoord G n i p) := by
  have hg := boxSize_le_gap G n
  have := gap_pos n
  constructor
  · intro h
    rcases liftedCore_cases G n h with ⟨ha, he⟩ | ⟨j, hj, hja, he⟩ | ⟨m, z, hz, he⟩
    · rw [he, boxCoord_railPoint G n hp (rise_of_mem_window G n hi hp ha)]
      exact ⟨rfl, Or.inl ⟨rfl, fun e => by subst e; linarith [ha.1],
        fun e => by subst e; linarith [ha.2]⟩⟩
    · rw [he, boxCoord_vaultPoint G n hp hja]
      refine ⟨rfl, Or.inr (Or.inl ⟨j, hj, ?_, rfl⟩)⟩
      rw [abs_le] at hja
      refine (eq_or_eq_of_mem_dome G n hp (abs_le.2 hja)).imp (fun e => ⟨e, ?_⟩)
        (fun e => ⟨e, ?_⟩) <;> subst e
      · rw [node_holeLeft]; linarith [hja.1]
      · rw [node_holeRight]; linarith [hja.2]
    · obtain rfl : i = (m : ℕ) + 1 := eq_of_mem_windows G n hp (a := p.1)
        (by rw [he]; simp [(boxSize_pos G n).le])
      rw [he, boxCoord_post]
      exact ⟨rfl, Or.inr (Or.inr ⟨m, rfl, rfl, hz⟩)⟩
  · rintro ⟨h3, h⟩
    have hd : (boxCoord G n i p).1 = p.1 - node n i := fst_boxCoord G n i p
    rw [← ofBoxCoord_boxCoord G n i p]
    set d := boxCoord G n i p with hdd
    have back : ∀ q, q.1 = p.1 → boxCoord G n i q = d → ofBoxCoord G n i d = q := fun q _ e => by
      rw [← e, ofBoxCoord_boxCoord]
    rcases h with ⟨h2, h0, hl⟩ | ⟨j, hj, hside, h2⟩ | ⟨m, rfl, h1, h2⟩
    · have ha : p.1 ∈ Icc (node n 0) (node n (lastNode G n)) := by
        rw [abs_le] at hp
        constructor
        · rcases Nat.eq_zero_or_pos i with rfl | hi0
          · linarith [h0 rfl]
          · have := (node_succ_sub_mem n 0).1
            linarith [(strictMono_node n).monotone (show 0 + 1 ≤ i from hi0)]
        · rcases hi.eq_or_lt with rfl | hil
          · linarith [hl rfl]
          · have := (node_succ_sub_mem n i).1
            linarith [(strictMono_node n).monotone (show i + 1 ≤ lastNode G n from hil)]
      rw [back (railPoint G p.1 (rise G n p.1)) rfl]
      · exact railPoint_mem_liftedCore G n ha
      rw [boxCoord_railPoint G n hp (rise_of_mem_window G n hi hp ha)]
      exact Prod.ext hd.symm (Prod.ext ((hd ▸ h2).symm) h3.symm)
    · have hja : |p.1 - centre j| ≤ 7 / 5 := by
        have := boxSize_le G n
        rw [abs_le] at hp ⊢
        rcases hside with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
        · rw [node_holeLeft] at hp hd
          constructor <;> linarith [hp.1, hp.2]
        · rw [node_holeRight] at hp hd
          constructor <;> linarith [hp.1, hp.2]
      rw [back (vaultPoint G j p.1) rfl]
      · exact vaultPoint_mem_liftedCore G n hj hja
      rw [boxCoord_vaultPoint G n hp hja]
      exact Prod.ext hd.symm (Prod.ext ((hd ▸ h2).symm) h3.symm)
    · rw [show d = (0, d.2.1, 0) from Prod.ext h1 (Prod.ext rfl h3), ← boxCoord_post G n m d.2.1,
        ofBoxCoord_boxCoord]
      exact post_mem_liftedCore G n m h2

end SkeinStructure.GraphBasis

end
