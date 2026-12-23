/-
The ribbons of curves near the polygons of the two cores of the pair.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PairStrands
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The ribbons of the two cores

Both cores carry the constant field `pairCoreField`.  A curve within `1/10000` of their polygons
keeps, with its pushes up to twice the field, clear of the thin sheet, so in the region that is
placed and at the least value of the outer slab.  The strips swept by edges without a common
vertex are apart in one of five directions; if moreover the velocity over two intervals in a row
is positive on a vector normal to the field, the ribbons are embedded.

## Main definitions and results

* `FarFloer.HaydenSundberg.pairCoreField`;
* `FarFloer.HaydenSundberg.slabFun_eq_half_of_near_core`,
  `FarFloer.HaydenSundberg.coreRibbon_slabFun`, `FarFloer.HaydenSundberg.coreRibbon_mem_region`;
* `FarFloer.HaydenSundberg.coreRibbon_injective`.
-/

open Set Knot Knot.PolygonChain
open scoped InnerProductSpace

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The field of both cores, half the offset between their parallels. -/
def pairCoreField : E3 :=
  point ((200000 : ℕ) : ℝ)⁻¹ (13, 30, 17)

/-- A linear form with integer coefficients on integer points. -/
private def intDot (w P : Point) : ℤ :=
  w.1 * P.1 + w.2.1 * P.2.1 + w.2.2 * P.2.2

/-- The sum of the sizes of the coefficients. -/
private def size (w : Point) : ℤ :=
  |w.1| + |w.2.1| + |w.2.2|

/-- The same form on space. -/
private def realDot (w : Point) (p : E3) : ℝ :=
  w.1 * p 0 + w.2.1 * p 1 + w.2.2 * p 2

/-- Near a segment between integer points a form is bounded as at its ends. -/
private theorem dot_bound {A B : Point} {p q : E3} {r : ℝ}
    (hq : q ∈ segment ℝ (point ((200000 : ℕ) : ℝ)⁻¹ A) (point ((200000 : ℕ) : ℝ)⁻¹ B))
    (hp : ‖p - q‖ ≤ r) (w : Point) :
    ((min (intDot w A) (intDot w B) : ℤ) : ℝ) - 200000 * r * size w ≤ 200000 * realDot w p ∧
      200000 * realDot w p ≤ ((max (intDot w A) (intDot w B) : ℤ) : ℝ) + 200000 * r * size w := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hq
  set q := α • point ((200000 : ℕ) : ℝ)⁻¹ A + β • point ((200000 : ℕ) : ℝ)⁻¹ B
  have hn : ∀ (c : ℤ) (n : Fin 3), |(c : ℝ) * (p n - q n)| ≤ |(c : ℝ)| * r := fun c n => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (p - q) n).trans hp) (abs_nonneg _)
  obtain ⟨a₀, b₀⟩ := abs_le.1 (hn w.1 0)
  obtain ⟨a₁, b₁⟩ := abs_le.1 (hn w.2.1 1)
  obtain ⟨a₂, b₂⟩ := abs_le.1 (hn w.2.2 2)
  have e : 200000 * realDot w q = α * (intDot w A : ℝ) + β * (intDot w B : ℝ) := by
    simp [realDot, intDot, q]
    ring
  have m₁ := mul_le_mul_of_nonneg_left
    ((Int.cast_le (R := ℝ)).2 (min_le_left (intDot w A) (intDot w B))) hα
  have m₂ := mul_le_mul_of_nonneg_left
    ((Int.cast_le (R := ℝ)).2 (min_le_right (intDot w A) (intDot w B))) hβ
  have n₁ := mul_le_mul_of_nonneg_left
    ((Int.cast_le (R := ℝ)).2 (le_max_left (intDot w A) (intDot w B))) hα
  have n₂ := mul_le_mul_of_nonneg_left
    ((Int.cast_le (R := ℝ)).2 (le_max_right (intDot w A) (intDot w B))) hβ
  have c₁ := congrArg (· * ((min (intDot w A) (intDot w B) : ℤ) : ℝ)) hab
  have c₂ := congrArg (· * ((max (intDot w A) (intDot w B) : ℤ) : ℝ)) hab
  simp only [realDot, size, Int.cast_add, Int.cast_abs] at e ⊢
  constructor <;> linarith

/-- Both ends have the form at most `m`. -/
private def Below (A B w : Point) (m : ℤ) : Prop :=
  intDot w A ≤ m * 200000 ∧ intDot w B ≤ m * 200000

/-- Both ends have the form at least `m`. -/
private def Above (A B w : Point) (m : ℤ) : Prop :=
  m * 200000 ≤ intDot w A ∧ m * 200000 ≤ intDot w B

private instance (A B w : Point) (m : ℤ) : Decidable (Below A B w m) := by
  unfold Below
  infer_instance

private instance (A B w : Point) (m : ℤ) : Decidable (Above A B w m) := by
  unfold Above
  infer_instance

/-- An edge, in units of `1/200000`, that is clear of the thin sheet in each of the four windows:
out in `y`, or out in `x`, or where the part of the window it can meet lies in the hole. -/
private def SlabClear (A B : Point) : Prop :=
  (Above A B (0, 0, 2) (-3) ∧ Below A B (0, 0, 2) 3) ∧
    (Below A B (0, 1, 0) 796 ∨ Above A B (0, 1, 0) 814 ∨ Below A B (1, 0, 0) 147 ∨
      Above A B (1, 0, 0) 353 ∨ (Above A B (1, 0, 0) 193 ∧ Below A B (1, 0, 0) 307) ∨
      (Above A B (0, 1, 0) 810 ∧ Above A B (1, 0, 0) 160) ∨
      (Above A B (0, 1, 0) 810 ∧ Below A B (1, -4, 0) (-3140))) ∧
    (Below A B (0, 1, 0) 2996 ∨ Above A B (0, 1, 0) 3014 ∨ Below A B (1, 0, 0) 547 ∨
      Above A B (1, 0, 0) 753 ∨ (Above A B (1, 0, 0) 593 ∧ Below A B (1, 0, 0) 707)) ∧
    (Below A B (0, 1, 0) 3243 ∨ Above A B (0, 1, 0) 3257 ∨ Below A B (1, 0, 0) 331 ∨
      Above A B (1, 0, 0) 473 ∨ ((Above A B (1, 0, 0) 382 ∧ Below A B (1, 0, 0) 420) ∧
        Above A B (0, 0, 10) (-1) ∧ Below A B (0, 0, 10) 1)) ∧
    (Below A B (0, 1, 0) 3543 ∨ Above A B (0, 1, 0) 3557 ∨ Below A B (1, 0, 0) (-53) ∨
      Above A B (1, 0, 0) 553 ∨ ((Above A B (1, 0, 0) 110 ∧ Below A B (1, 0, 0) 390) ∧
        Above A B (0, 0, 10) (-1) ∧ Below A B (0, 0, 10) 1))

private instance (A B : Point) : Decidable (SlabClear A B) := by
  unfold SlabClear
  infer_instance

/-- In the middle of a window of the sheet a point is off the sheet or inside the hole. -/
private theorem window {i : Fin 4} {c h A D a b : ℝ} {p : E3}
    (hcen : pairSheet.centre i = (c, 0)) (hax : pairSheet.axes i = (a, b)) (hh : 0 < h)
    (hX : pairX (p 1) = A + D * rise (c - h) (c + h) (p 1))
    (hx : |p 0 - (A + D / 2)| + 2 ≤ 3/10 * |D|) (ha : 2/5 * h ≤ a) (ha' : 0 < a) (hb : 0 < b)
    (hz : |p 2| ≤ 7/5 * b) :
    2 ≤ pairSheet.across p ^ 2 ∨ pairSheet.holeQ i (sheetPlane p) ≤ 3 := by
  refine or_iff_not_imp_left.2 fun hnot => ?_
  have hu : pairSheet.across p = p 0 - pairX (p 1) := by simp [SheetData.across, pairSheet]
  rw [hu, hX] at hnot
  have hd : |p 0 - (A + D * rise (c - h) (c + h) (p 1))| < 2 := by
    by_contra hge
    exact hnot (by nlinarith [sq_abs (p 0 - (A + D * rise (c - h) (c + h) (p 1)))])
  obtain ⟨d₁, d₂⟩ := abs_lt.1 hd
  have hab : c - h < c + h := by linarith
  have hmid : |D| * |rise (c - h) (c + h) (p 1) - 1/2| < |D| * (3/10) := by
    rw [← abs_mul]
    obtain ⟨x₁, x₂⟩ := abs_le.1 (show |p 0 - (A + D / 2)| ≤ 3/10 * |D| - 2 by linarith)
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨r₁, r₂⟩ := abs_lt.1 (lt_of_mul_lt_mul_left hmid (abs_nonneg _))
  have hy : |p 1 - c| ≤ 2/5 * h := abs_le.2 ⟨by
    by_contra hlt
    linarith [(rise_le_of_le (t := p 1) hab).1 (by linarith)], by
    by_contra hlt
    linarith [(le_rise_of_le (t := p 1) hab).1 (by linarith)]⟩
  simp only [SheetData.holeQ, hcen, hax, sheetPlane_apply, sub_zero]
  have key : ∀ {u v k : ℝ}, 0 < v → 0 ≤ k → |u| ≤ k * v → (u / v) ^ 2 ≤ k ^ 2 :=
    fun {u v k} hv hk hu => by
      rw [← sq_abs, abs_div, abs_of_pos hv]
      exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hv.le) ((div_le_iff₀ hv).2 hu) 2
  linarith [key (k := 1) ha' zero_le_one (by linarith), key (k := 7/5) hb (by norm_num) hz]

/-- **Near a clear edge the outer slab has its least value.** -/
private theorem SlabClear.slabFun_eq {A B : Point} (hc : SlabClear A B) {p : E3}
    (hp : ∃ q ∈ segment ℝ (point ((200000 : ℕ) : ℝ)⁻¹ A) (point ((200000 : ℕ) : ℝ)⁻¹ B),
      ‖p - q‖ ≤ 1/1000) : pairSheet.slabFun p = 1/2 := by
  obtain ⟨hz₀, c₀, c₁, c₂, c₃⟩ := hc
  obtain ⟨q, hq, hd⟩ := hp
  have below : ∀ {w : Point} {m : ℤ}, Below A B w m → realDot w p ≤ m + size w / 1000 :=
    fun {w m} h => by
      have := (dot_bound hq hd w).2
      have hm := (Int.cast_le (R := ℝ)).2 (max_le h.1 h.2)
      push_cast at hm this
      linarith
  have above : ∀ {w : Point} {m : ℤ}, Above A B w m → (m : ℝ) - size w / 1000 ≤ realDot w p :=
    fun {w m} h => by
      have := (dot_bound hq hd w).1
      have hm := (Int.cast_le (R := ℝ)).2 (le_min h.1 h.2)
      push_cast at hm this
      linarith
  have z₁ := above hz₀.1
  have z₂ := below hz₀.2
  norm_num [realDot, size] at z₁ z₂
  refine pairSheet_isGood.slabFun_eq_half_of ?_
  have hu : pairSheet.across p = p 0 - pairX (p 1) := by simp [SheetData.across, pairSheet]
  have far : ∀ {d : ℝ}, 3/2 ≤ |d| → 2 ≤ d ^ 2 := fun {d} h => by nlinarith [sq_abs d]
  have inHole : ∀ {i : Fin 4}, 2 ≤ pairSheet.across p ^ 2 ∨
      pairSheet.holeQ i (sheetPlane p) ≤ 3 → _ :=
    fun {i} h => h.imp id fun h => (Or.inr ⟨i, h⟩ :
      2 ≤ pairSheet.outerQ (sheetPlane p) ∨ ∃ i, pairSheet.holeQ i (sheetPlane p) ≤ 3)
  by_cases w₀ : |p 1 - 805| < 8
  · rw [abs_lt] at w₀
    have hX := pairX_low (y := p 1) (by linarith)
    have hr := rise_mem 801 809 (p 1)
    rcases c₀ with h | h | h | h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · have := below h
      norm_num [realDot, size] at this
      linarith
    · have := above h
      norm_num [realDot, size] at this
      linarith
    · have := below h
      norm_num [realDot, size] at this
      exact Or.inl (far (le_abs.2 (Or.inr (by rw [hu, hX]; linarith))))
    · have := above h
      norm_num [realDot, size] at this
      exact Or.inl (far (le_abs.2 (Or.inl (by rw [hu, hX]; linarith))))
    · have l := above h
      have u := below h'
      norm_num [realDot, size] at l u
      exact inHole (window (i := 0) (c := 805) (h := 4) (A := 350) (D := -200) rfl rfl
        (by norm_num) (by rw [hX]; norm_num; ring)
        (by norm_num; rw [← le_sub_iff_add_le, abs_le]; constructor <;> linarith) (by norm_num)
        (by norm_num) (by norm_num) (abs_le.2 ⟨by linarith, by linarith⟩))
    all_goals refine Or.inl (far ?_); rw [hu, hX, rise_eq_one (by norm_num) ?_]
    · refine le_abs.2 (Or.inl ?_)
      have := above h'
      norm_num [realDot, size] at this
      linarith
    · have := above h
      norm_num [realDot, size] at this
      linarith
    · refine le_abs.2 (Or.inr ?_)
      have := below h'
      norm_num [realDot, size] at this
      linarith
    · have := above h
      norm_num [realDot, size] at this
      linarith
  by_cases w₁ : |p 1 - 3005| < 8
  · rw [abs_lt] at w₁
    have hX := pairX_middle (y := p 1) (by linarith) (by linarith)
    have hr := rise_mem 3001 3009 (p 1)
    rcases c₁ with h | h | h | h | ⟨h, h'⟩
    · have := below h
      norm_num [realDot, size] at this
      linarith
    · have := above h
      norm_num [realDot, size] at this
      linarith
    · have := below h
      norm_num [realDot, size] at this
      exact Or.inl (far (le_abs.2 (Or.inr (by rw [hu, hX]; linarith))))
    · have := above h
      norm_num [realDot, size] at this
      exact Or.inl (far (le_abs.2 (Or.inl (by rw [hu, hX]; linarith))))
    · have l := above h
      have u := below h'
      norm_num [realDot, size] at l u
      exact inHole (window (i := 1) (c := 3005) (h := 4) (A := 550) (D := 200) rfl rfl
        (by norm_num) (by rw [hX]; norm_num)
        (by norm_num; rw [← le_sub_iff_add_le, abs_le]; constructor <;> linarith) (by norm_num)
        (by norm_num) (by norm_num) (abs_le.2 ⟨by linarith, by linarith⟩))
  by_cases w₂ : |p 1 - 3250| < 6
  · rw [abs_lt] at w₂
    have hX := pairX_band (y := p 1) (by linarith) (by linarith)
    have hr := rise_mem 3245 3255 (p 1)
    rcases c₂ with h | h | h | h | ⟨⟨h, h'⟩, g, g'⟩
    · have := below h
      norm_num [realDot, size] at this
      linarith
    · have := above h
      norm_num [realDot, size] at this
      linarith
    · have := below h
      norm_num [realDot, size] at this
      exact Or.inl (far (le_abs.2 (Or.inr (by rw [hu, hX]; linarith))))
    · have := above h
      norm_num [realDot, size] at this
      exact Or.inl (far (le_abs.2 (Or.inl (by rw [hu, hX]; linarith))))
    · have l := above h
      have u := below h'
      have l' := above g
      have u' := below g'
      norm_num [realDot, size] at l u l' u'
      exact inHole (window (i := 3) (c := 3250) (h := 5) (A := 333) (D := 137) rfl rfl
        (by norm_num) (by rw [hX]; norm_num)
        (by norm_num; rw [← le_sub_iff_add_le, abs_le]; constructor <;> linarith) (by norm_num)
        (by norm_num) (by norm_num) (abs_le.2 ⟨by linarith, by linarith⟩))
  by_cases w₃ : |p 1 - 3550| < 6
  · rw [abs_lt] at w₃
    have hX := pairX_arch (y := p 1) (by linarith)
    have hr := rise_mem 3545 3555 (p 1)
    rcases c₃ with h | h | h | h | ⟨⟨h, h'⟩, g, g'⟩
    · have := below h
      norm_num [realDot, size] at this
      linarith
    · have := above h
      norm_num [realDot, size] at this
      linarith
    · have := below h
      norm_num [realDot, size] at this
      exact Or.inl (far (le_abs.2 (Or.inr (by rw [hu, hX]; linarith))))
    · have := above h
      norm_num [realDot, size] at this
      exact Or.inl (far (le_abs.2 (Or.inl (by rw [hu, hX]; linarith))))
    · have l := above h
      have u := below h'
      have l' := above g
      have u' := below g'
      norm_num [realDot, size] at l u l' u'
      exact inHole (window (i := 2) (c := 3550) (h := 5) (A := -50) (D := 600) rfl rfl
        (by norm_num) (by rw [hX]; norm_num)
        (by norm_num; rw [← le_sub_iff_add_le, abs_le]; constructor <;> linarith) (by norm_num)
        (by norm_num) (by norm_num) (abs_le.2 ⟨by linarith, by linarith⟩))
  refine Or.inr (Or.inl (le_trans (by norm_num) (four_le_outerQ_of_far ?_ (not_lt.1 w₀)
    (not_lt.1 w₁) (not_lt.1 w₃) (not_lt.1 w₂))))
  rw [sheetPlane_apply]
  linarith

set_option maxRecDepth 100000 in
/-- All edges of the two cores are clear. -/
private theorem slabClear_pairCorePolygons : ∀ (i : Fin 2) (k : Fin (pairCorePolygons i).length),
    SlabClear ((pairCorePolygons i).getD k (0, 0, 0))
      ((pairCorePolygons i).getD (((k : ℕ) + 1) % (pairCorePolygons i).length) (0, 0, 0)) := by
  decide +kernel

/-- **Within `1/1000` of an edge of the cores the outer slab has its least value.** -/
theorem slabFun_eq_half_of_near_core {i : Fin 2} (k : Fin (pairCorePolygons i).length) {p : E3}
    (hp : ∃ q ∈ segment ℝ
      (point ((200000 : ℕ) : ℝ)⁻¹ ((pairCorePolygons i).getD k (0, 0, 0)))
      (point ((200000 : ℕ) : ℝ)⁻¹
        ((pairCorePolygons i).getD (((k : ℕ) + 1) % (pairCorePolygons i).length) (0, 0, 0))),
      ‖p - q‖ ≤ 1/1000) : pairSheet.slabFun p = 1/2 :=
  (slabClear_pairCorePolygons i k).slabFun_eq hp

/-- The sum of the sizes of the coefficients, with the offsets of the curves and of the strips. -/
private def margin (w : Point) : ℤ :=
  2 * |intDot w (13, 30, 17)| + 40 * size w

/-- The five directions in which strips are separated. -/
private def stripDirections : List Point :=
  [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, -3, 0), (1, 3, 0)]

/-- Two edges whose strips are apart in one of five directions. -/
private def Separated (A B C D : Point) : Prop :=
  ∃ w ∈ stripDirections,
    (max (intDot w A) (intDot w B) + margin w < min (intDot w C) (intDot w D)) ∨
      max (intDot w C) (intDot w D) + margin w < min (intDot w A) (intDot w B)

/-- The range of a form over an edge, widened above by the margin, as natural numbers. -/
private def formRange (A B w : Point) : ℕ × ℕ :=
  ((min (intDot w A) (intDot w B) + 10000000000).toNat,
    (max (intDot w A) (intDot w B) + margin w + 10000000000).toNat)

/-- Two lists of ranges are disjoint in one place. -/
private def rangesApartB : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | a :: R, b :: S => Nat.blt a.2 b.1 || Nat.blt b.2 a.1 || rangesApartB R S
  | _, _ => false

/-- The first ranges hold the second ones. -/
private def rangesHoldB : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | a :: R, b :: S => Nat.ble a.1 b.1 && Nat.ble b.2 a.2 && rangesHoldB R S
  | [], [] => true
  | _, _ => false

/-- The least ranges that hold the listed ones. -/
private def joinRanges : List (List (ℕ × ℕ)) → List (ℕ × ℕ)
  | [] => []
  | [R] => R
  | R :: l => List.zipWith (fun a b => (min a.1 b.1, max a.2 b.2)) R (joinRanges l)

/-- The end of the edge `k` of a core. -/
private def edgeTip (i : Fin 2) (k : ℕ) : Point :=
  (pairCorePolygons i).getD ((k + 1) % (pairCorePolygons i).length) (0, 0, 0)

/-- The ranges of the five forms over the strip of the edge `k`. -/
private def stripRanges (i : Fin 2) (k : ℕ) : List (ℕ × ℕ) :=
  stripDirections.map (formRange ((pairCorePolygons i).getD k (0, 0, 0)) (edgeTip i k))

/-- Four edges in a row, with ranges that hold those of their strips. -/
private def stripBlock (i : Fin 2) (q : ℕ) : List (ℕ × ℕ) × List (ℕ × List (ℕ × ℕ)) :=
  let E := ((List.range' (4 * q) 4).filter fun k => Nat.blt k (pairCorePolygons i).length).map
    fun k => (k, stripRanges i k)
  (joinRanges (E.map Prod.snd), E)

/-- All blocks of a core. -/
private def stripBlocks (i : Fin 2) : List (List (ℕ × ℕ) × List (ℕ × List (ℕ × ℕ))) :=
  (List.range ((pairCorePolygons i).length / 4 + 1)).map (stripBlock i)

/-- The same edge or the next one. -/
private def adjacentB (i j : Fin 2) (k l : ℕ) : Bool :=
  Nat.beq i j && (Nat.beq k l || Nat.beq ((k + 1) % (pairCorePolygons i).length) l ||
    Nat.beq ((l + 1) % (pairCorePolygons i).length) k)

/-- Blocks are compared before their edges. -/
private def stripsApartB : Bool :=
  (List.finRange 2).all fun i => (stripBlocks i).all fun A =>
    A.2.all (fun a => rangesHoldB A.1 a.2) && (List.finRange 2).all fun j =>
      (stripBlocks j).all fun B => rangesApartB A.1 B.1 || A.2.all fun a =>
        rangesApartB a.2 B.1 || B.2.all fun b => adjacentB i j a.1 b.1 || rangesApartB a.2 b.2

set_option maxRecDepth 100000 in
private theorem stripsApartB_eq_true : stripsApartB = true := by
  decide +kernel

private theorem rangesApartB_of_hold : ∀ {U V R S : List (ℕ × ℕ)}, rangesHoldB U R = true →
    rangesHoldB V S = true → rangesApartB U V = true → rangesApartB R S = true
  | [], _, _, _, _, _, h => by simp [rangesApartB] at h
  | _ :: _, [], _, _, _, _, h => by simp [rangesApartB] at h
  | _ :: _, _ :: _, [], _, h, _, _ => by simp [rangesHoldB] at h
  | _ :: _, _ :: _, _ :: _, [], _, h, _ => by simp [rangesHoldB] at h
  | u :: U, v :: V, r :: R, s :: S, h₁, h₂, h => by
    simp only [rangesHoldB, rangesApartB, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq,
      Nat.blt_eq] at h₁ h₂ h ⊢
    rcases h with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (rangesApartB_of_hold h₁.2 h₂.2 h)

private theorem rangesHoldB_self : ∀ R : List (ℕ × ℕ), rangesHoldB R R = true
  | [] => rfl
  | _ :: R => by simp [rangesHoldB, rangesHoldB_self R]

private theorem exists_form_of_rangesApartB {A B C D : Point} : ∀ {ws : List Point},
    rangesApartB (ws.map (formRange A B)) (ws.map (formRange C D)) = true →
    ∃ w ∈ ws, (max (intDot w A) (intDot w B) + margin w < min (intDot w C) (intDot w D)) ∨
      max (intDot w C) (intDot w D) + margin w < min (intDot w A) (intDot w B)
  | [], h => by simp [rangesApartB] at h
  | w :: ws, h => by
    simp only [List.map_cons, rangesApartB, formRange, Bool.or_eq_true, Nat.blt_eq] at h
    rcases h with h | h
    · exact ⟨w, List.mem_cons_self, h.imp (by omega) (by omega)⟩
    · obtain ⟨v, hv, h⟩ := exists_form_of_rangesApartB h
      exact ⟨v, List.mem_cons_of_mem _ hv, h⟩

/-- Edges of the cores without a common vertex have strips apart. -/
private theorem separated_pairCorePolygons (i j : Fin 2)
    (k : Fin (pairCorePolygons i).length) (l : Fin (pairCorePolygons j).length) :
    (i = j ∧ ((k : ℕ) = l ∨ ((k : ℕ) + 1) % (pairCorePolygons i).length = l ∨
      ((l : ℕ) + 1) % (pairCorePolygons i).length = k)) ∨
    Separated ((pairCorePolygons i).getD k (0, 0, 0))
      ((pairCorePolygons i).getD (((k : ℕ) + 1) % (pairCorePolygons i).length) (0, 0, 0))
      ((pairCorePolygons j).getD l (0, 0, 0))
      ((pairCorePolygons j).getD (((l : ℕ) + 1) % (pairCorePolygons j).length) (0, 0, 0)) := by
  have hall := stripsApartB_eq_true
  simp only [stripsApartB, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, List.mem_finRange,
    true_implies] at hall
  have hmem : ∀ (i : Fin 2) (k : Fin (pairCorePolygons i).length), ∃ A ∈ stripBlocks i,
      ((k : ℕ), stripRanges i k) ∈ A.2 := fun i k => by
    refine ⟨_, List.mem_map_of_mem (List.mem_range.2
      (show (k : ℕ) / 4 < (pairCorePolygons i).length / 4 + 1 from
        Nat.lt_succ_of_le (Nat.div_le_div_right k.2.le))), ?_⟩
    refine List.mem_map.2 ⟨k, List.mem_filter.2 ⟨List.mem_range'_1.2 ?_, ?_⟩, rfl⟩
    · omega
    · simp
  obtain ⟨A, hA, ha⟩ := hmem i k
  obtain ⟨B, hB, hb⟩ := hmem j l
  have hAk := (hall i A hA).1 _ ha
  have hBl := (hall j B hB).1 _ hb
  refine (?_ : _ ∨ rangesApartB (stripRanges i k) (stripRanges j l) = true).imp id
    exists_form_of_rangesApartB
  rcases (hall i A hA).2 j B hB with h | h
  · exact Or.inr (rangesApartB_of_hold hAk hBl h)
  rcases h _ ha with h | h
  · exact Or.inr (rangesApartB_of_hold (rangesHoldB_self _) hBl h)
  refine (h _ hb).imp (fun h => ?_) id
  simp only [adjacentB, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  exact ⟨Fin.val_injective h.1, or_assoc.1 h.2⟩

variable {K : Fin 2 → ℝ → E3} (hKp : ∀ i, Function.Periodic (K i) (2 * Real.pi))
  {e : Fin 2 → ℕ → ℝ} (he : ∀ i, StrictMono (e i))
  (hper : ∀ i k, e i (k + (pairCorePolygons i).length) = e i k + 2 * Real.pi)
  (hnear : ∀ i k, ∀ t ∈ Icc (e i k) (e i (k + 1)), ∃ x ∈ segment ℝ
    (point ((200000 : ℕ) : ℝ)⁻¹
      ((pairCorePolygons i).getD (k % (pairCorePolygons i).length) (0, 0, 0)))
    (point ((200000 : ℕ) : ℝ)⁻¹
      ((pairCorePolygons i).getD ((k + 1) % (pairCorePolygons i).length) (0, 0, 0))),
    ‖K i t - x‖ ≤ 1/10000)

include hKp hper in
/-- Every time is, up to periods, in the interval of one edge. -/
private theorem exists_edge (i : Fin 2) (t : ℝ) : ∃ (k : ℕ) (z : ℤ) (τ : ℝ),
    k < (pairCorePolygons i).length ∧ τ ∈ Icc (e i k) (e i (k + 1)) ∧
      t = τ + z * (2 * Real.pi) ∧ K i τ = K i t := by
  have hT : (0 : ℝ) < 2 * Real.pi := by positivity
  have cover : ∀ n, ∀ τ ∈ Ico (e i 0) (e i n), ∃ k < n, τ ∈ Icc (e i k) (e i (k + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro τ hτ
      rcases lt_or_ge τ (e i n) with h | h
      · obtain ⟨k, hk, hk'⟩ := ih τ ⟨hτ.1, h⟩
        exact ⟨k, Nat.lt_succ_of_lt hk, hk'⟩
      · exact ⟨n, Nat.lt_succ_self n, h, hτ.2.le⟩
  set z := toIcoDiv hT (e i 0) t
  have hz : t - z • (2 * Real.pi) ∈ Ico (e i 0) (e i 0 + 2 * Real.pi) :=
    sub_toIcoDiv_zsmul_mem_Ico hT _ _
  rw [zsmul_eq_mul, ← hper i 0, zero_add] at hz
  obtain ⟨k, hk, hk'⟩ := cover _ _ hz
  exact ⟨k, z, _, hk, hk', (sub_add_cancel t _).symm, (hKp i).sub_int_mul_eq z⟩

include hKp hper hnear in
/-- **Near the cores the outer slab has its least value.** -/
theorem coreRibbon_slabFun (i : Fin 2) (t : ℝ) {s : ℝ} (hs : |s| ≤ 2) :
    pairSheet.slabFun (K i t + s • pairCoreField) = 1/2 := by
  obtain ⟨k, z, τ, hk, hτ, -, hKτ⟩ := exists_edge hKp hper i t
  obtain ⟨x, hx, hd⟩ := hnear i k τ hτ
  rw [Nat.mod_eq_of_lt hk] at hx
  refine (slabClear_pairCorePolygons i ⟨k, hk⟩).slabFun_eq ⟨x, hx, ?_⟩
  have hν : ‖pairCoreField‖ ≤ 1/4000 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
    simp [pairCoreField, Fin.sum_univ_three]
    norm_num
  rw [← hKτ, add_sub_right_comm]
  have := mul_le_mul hs hν (norm_nonneg _) zero_le_two
  have := norm_add_le (K i τ - x) (s • pairCoreField)
  rw [norm_smul, Real.norm_eq_abs] at this
  linarith

include hKp hper hnear in
/-- **The ribbons lie in the region that is placed.** -/
theorem coreRibbon_mem_region (i : Fin 2) (t : ℝ) {s : ℝ} (hs : |s| ≤ 2) :
    K i t + s • pairCoreField ∈ pairSheet.modelRegion :=
  pairSheet_isGood.mem_modelRegion_of_slabFun_lt (by
    rw [coreRibbon_slabFun hKp hper hnear i t hs]
    norm_num)

include hKp he hper hnear in
/-- **The ribbons of the cores are embedded.** -/
theorem coreRibbon_injective (hK : ∀ i, Differentiable ℝ (K i))
    (hturn : ∀ i k, ∃ w : E3, ⟪pairCoreField, w⟫_ℝ = 0 ∧
      ∀ t ∈ Icc (e i k) (e i (k + 2)), 0 < ⟪deriv (K i) t, w⟫_ℝ)
    (i j : Fin 2) (t s t' s' : ℝ) (hs : |s| ≤ 1) (hs' : |s'| ≤ 1)
    (h : K i t + s • pairCoreField = K j t' + s' • pairCoreField) :
    i = j ∧ s = s' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
  obtain ⟨k, z, τ, hk, hτ, rfl, hKτ⟩ := exists_edge hKp hper i t
  obtain ⟨l, z', τ', hl, hτ', rfl, hKτ'⟩ := exists_edge hKp hper j t'
  rw [← hKτ, ← hKτ'] at h
  have hν0 : pairCoreField ≠ 0 := fun h0 => by
    simpa [pairCoreField] using congrArg (fun p : E3 => p 0) h0
  rcases separated_pairCorePolygons i j ⟨k, hk⟩ ⟨l, hl⟩ with ⟨rfl, hadj⟩ | hsep
  · have key : ∀ m (u u' : ℝ) (v v' : ℤ), u ∈ Icc (e i m) (e i (m + 2)) →
        u' ∈ Icc (e i m) (e i (m + 2)) → K i u + s • pairCoreField = K i u' + s' • pairCoreField →
        τ = u + v * (2 * Real.pi) → τ' = u' + v' * (2 * Real.pi) →
        s = s' ∧ ∃ k : ℤ, τ + z * (2 * Real.pi) - (τ' + z' * (2 * Real.pi)) =
          k * (2 * Real.pi) := by
      intro m u u' v v' hu hu' he' hv hv'
      obtain ⟨w, hw, hpos⟩ := hturn i m
      have hmono : StrictMonoOn (fun x => ⟪K i x, w⟫_ℝ) (Icc (e i m) (e i (m + 2))) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
          ((hK i).continuous.inner continuous_const).continuousOn fun x hx => ?_
        rw [interior_Icc] at hx
        rw [deriv_inner_apply ℝ (hK i x) (differentiableAt_const w), deriv_const,
          inner_zero_right, zero_add]
        exact hpos x (Ioo_subset_Icc_self hx)
      have hin : ⟪K i u, w⟫_ℝ = ⟪K i u', w⟫_ℝ := by
        simpa [inner_add_left, real_inner_smul_left, hw] using congrArg (⟪·, w⟫_ℝ) he'
      obtain rfl := hmono.injOn hu hu' hin
      exact ⟨smul_left_injective ℝ hν0 (add_left_cancel he'), v + z - v' - z',
        by subst hv hv'; push_cast; ring⟩
    refine ⟨rfl, ?_⟩
    have two : ∀ m, Icc (e i m) (e i (m + 1)) ⊆ Icc (e i m) (e i (m + 2)) ∧
        Icc (e i (m + 1)) (e i (m + 2)) ⊆ Icc (e i m) (e i (m + 2)) := fun m =>
      ⟨Icc_subset_Icc le_rfl ((he i).monotone (by omega)),
        Icc_subset_Icc ((he i).monotone (by omega)) le_rfl⟩
    -- the interval after the last one is the first a period later
    have next : ∀ {a b : ℕ}, a < (pairCorePolygons i).length →
        (a + 1) % (pairCorePolygons i).length = b → ∀ u ∈ Icc (e i b) (e i (b + 1)),
        ∃ v : ℤ, u - v * (2 * Real.pi) ∈ Icc (e i (a + 1)) (e i (a + 2)) := by
      intro a b ha hab u hu
      rcases (Nat.succ_le_of_lt ha).lt_or_eq with h' | h'
      · refine ⟨0, ?_⟩
        rw [Nat.mod_eq_of_lt h'] at hab
        subst hab
        simpa using hu
      · refine ⟨-1, ?_⟩
        rw [show a + 1 = (pairCorePolygons i).length from h', Nat.mod_self] at hab
        subst hab
        rw [show a + 1 = 0 + (pairCorePolygons i).length by omega,
          show a + 2 = 1 + (pairCorePolygons i).length by omega, hper, hper]
        constructor <;> push_cast <;> linarith [hu.1, hu.2]
    rcases hadj with h' | h' | h'
    · obtain rfl : k = l := h'
      exact key k τ τ' 0 0 ((two k).1 hτ) ((two k).1 hτ') h (by simp) (by simp)
    · obtain ⟨v, hv⟩ := next hk h' τ' hτ'
      exact key k τ _ 0 v ((two k).1 hτ) ((two k).2 hv)
        (by rwa [← zsmul_eq_mul, (hKp i).sub_zsmul_eq]) (by simp) (by ring)
    · obtain ⟨v, hv⟩ := next hl h' τ hτ
      exact key l _ τ' v 0 ((two l).2 hv) ((two l).1 hτ')
        (by rwa [← zsmul_eq_mul, (hKp i).sub_zsmul_eq]) (by ring) (by simp)
  · exfalso
    obtain ⟨x, hx, hd⟩ := hnear i k τ hτ
    obtain ⟨x', hx', hd'⟩ := hnear j l τ' hτ'
    rw [Nat.mod_eq_of_lt hk] at hx
    rw [Nat.mod_eq_of_lt hl] at hx'
    obtain ⟨w, -, hw⟩ := hsep
    obtain ⟨l₁, u₁⟩ := dot_bound hx hd w
    obtain ⟨l₂, u₂⟩ := dot_bound hx' hd' w
    have hN : 200000 * realDot w pairCoreField = (intDot w (13, 30, 17) : ℝ) := by
      simp [realDot, intDot, pairCoreField]
      ring
    have hE : realDot w (K i τ) + s * realDot w pairCoreField =
        realDot w (K j τ') + s' * realDot w pairCoreField := by
      have := congrArg (realDot w) h
      simp [realDot] at this ⊢
      linarith
    have hds : |(s' - s) * (intDot w (13, 30, 17) : ℝ)| ≤ 2 * |(intDot w (13, 30, 17) : ℝ)| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)
    obtain ⟨d₁, d₂⟩ := abs_le.1 hds
    have e := congrArg (200000 * ·) hE
    simp only [mul_add, mul_left_comm (200000 : ℝ), hN] at e
    rcases hw with hw | hw
    all_goals
      have := (Int.cast_lt (R := ℝ)).2 hw
      simp only [margin, Int.cast_add, Int.cast_mul, Int.cast_abs, Int.cast_ofNat] at this
      linarith

end FarFloer.HaydenSundberg

end
