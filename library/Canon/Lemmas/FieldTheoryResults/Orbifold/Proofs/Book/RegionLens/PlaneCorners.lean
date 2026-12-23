/-
The corners of a region, in the coordinates of the reference.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PlaneFan
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Region
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Lift
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Static

/-!
# The corners of a region

Moved back by `a - 1`, the regions of `g` slots from the slot `a` have the same corners on the
row, symmetrical about `(g + 1) / 2`, and differ only in their two apexes.  Every triangle is a
polygon edge with the apex of its side; the polygon with either apex is a fan.

## Main definitions

* `FieldTheoryResults.Orbifold.corner`, `apexAt`, `shift`, `refl`: corners, apexes and the two motions.
* `FieldTheoryResults.Orbifold.triPiece`, `triUp`, `triOrder`: the edge, the side and the order of the
  corners of a triangle.

## Main results

* `FieldTheoryResults.Orbifold.regionPoint_eq`: the straight points of a region.
* `FieldTheoryResults.Orbifold.isFan_corner`: the fans.
* `FieldTheoryResults.Orbifold.regionPoint_mem_slit`, `regionPoint_mem_hexagon`: slits and hexagon.
-/

open Set
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Index number rowTable rowStage row slots)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n g a : ℕ}

/-- The corners of the reference region on the row, from left to right. -/
def corner (j : ℕ) : ℂ :=
  (((j + 1) / 2 : ℕ) : ℂ) + (if Even j then (1 / 20 : ℝ) else -(1 / 20)) • slitDir

/-- The motion from the reference to the region from the slot `a`. -/
def shift (a : ℕ) : ℂ :=
  (a : ℂ) - 1

/-- The apex of a side of the region from the slot `a`, moved back to the reference. -/
def apexAt (n a : ℕ) (b : Bool) : ℂ :=
  ⟨mid n - ((a : ℝ) - 1), if b then peak n else -peak n⟩

/-- The half turn about the middle of the reference. -/
def refl (g : ℕ) (p : ℂ) : ℂ :=
  ((g : ℂ) + 1) - p

theorem refl_refl (p : ℂ) : refl g (refl g p) = p :=
  sub_sub_cancel _ _

theorem refl_re (p : ℂ) : (refl g p).re = (g : ℝ) + 1 - p.re := by simp [refl]

theorem refl_im (p : ℂ) : (refl g p).im = -p.im := by simp [refl]

/-- The half turn is affine. -/
theorem refl_comb {α β γ : ℝ} (h : α + β + γ = 1) (x y z : ℂ) :
    refl g (α • x + β • y + γ • z) = α • refl g x + β • refl g y + γ • refl g z := by
  have h' : (α : ℂ) + β + γ = 1 := by exact_mod_cast h
  simp only [refl, Complex.real_smul]
  linear_combination -((g : ℂ) + 1) * h'

theorem corner_two_mul (k : ℕ) : corner (2 * k) = (k : ℂ) + (1 / 20 : ℝ) • slitDir := by
  rw [corner, if_pos (even_two_mul k), show (2 * k + 1) / 2 = k by omega]

theorem corner_two_mul_add_one (k : ℕ) :
    corner (2 * k + 1) = (k : ℂ) + 1 - (1 / 20 : ℝ) • slitDir := by
  rw [corner, if_neg (by simp [parity_simps]), show (2 * k + 1 + 1) / 2 = k + 1 by omega,
    neg_smul, ← sub_eq_add_neg]
  push_cast
  rfl

/-- The half turn reverses the corners. -/
theorem refl_corner {j : ℕ} (hj : j ≤ 2 * g + 1) :
    refl g (corner j) = corner (2 * g + 1 - j) := by
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · rw [show 2 * g + 1 - 2 * k = 2 * (g - k) + 1 by omega, corner_two_mul, corner_two_mul_add_one,
      refl, Nat.cast_sub (by omega : k ≤ g)]
    ring
  · rw [show 2 * g + 1 - (2 * k + 1) = 2 * (g - k) by omega, corner_two_mul,
      corner_two_mul_add_one, refl, Nat.cast_sub (by omega : k ≤ g)]
    ring

theorem corner_bounds {j : ℕ} (hj : j ≤ 2 * g + 1) :
    0 ≤ (corner j).re ∧ (corner j).re ≤ (g : ℝ) + 1 ∧ |(corner j).im| ≤ 1 / 100 := by
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have hk : (k : ℝ) ≤ g := by exact_mod_cast (show k ≤ g by omega)
    have := (k.cast_nonneg : (0 : ℝ) ≤ k)
    simp only [corner_two_mul]
    refine ⟨?_, ?_, ?_⟩ <;> simp [slitDir] <;> norm_num <;> linarith
  · have hk : (k : ℝ) ≤ g := by exact_mod_cast (show k ≤ g by omega)
    have := (k.cast_nonneg : (0 : ℝ) ≤ k)
    simp only [corner_two_mul_add_one]
    refine ⟨?_, ?_, ?_⟩ <;> simp [slitDir] <;> norm_num <;> linarith

theorem corner_next (j : ℕ) :
    |(corner (j + 1)).im - (corner j).im| < (corner (j + 1)).re - (corner j).re := by
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · simp only [corner_two_mul, corner_two_mul_add_one]
    simp [slitDir]
    norm_num
    linarith
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
    simp only [corner_two_mul, corner_two_mul_add_one]
    simp [slitDir]
    norm_num

/-- A point steeply above the row is the apex of a fan. -/
theorem isFan_of_high {T : ℂ} (h : |T.re| + g + 2 ≤ T.im) :
    Fan.IsFan T corner (2 * g + 1) where
  next j _ := corner_next j
  below j hj := by
    obtain ⟨h₁, h₂, h₃⟩ := corner_bounds hj
    rw [abs_le] at h₃
    rw [abs_lt]
    constructor <;> linarith [le_abs_self T.re, neg_abs_le T.re]

/-- The apexes of the regions stand steeply over the row. -/
theorem apexAt_high (ha : 1 ≤ a) (hn : a + g < n) :
    |(apexAt n a true).re| + g + 2 ≤ (apexAt n a true).im ∧
      |(apexAt n a false).re| + g + 2 ≤ -(apexAt n a false).im ∧
      |(refl g (apexAt n a false)).re| + g + 2 ≤ (refl g (apexAt n a false)).im := by
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (a : ℝ) + g + 1 ≤ n := by exact_mod_cast hn
  have h3 : (0 : ℝ) ≤ g := g.cast_nonneg
  have hx : |mid n - ((a : ℝ) - 1)| ≤ n := by
    rw [mid, abs_le]
    constructor <;> linarith
  have hx' : |(g : ℝ) + 1 - (mid n - ((a : ℝ) - 1))| ≤ 2 * n := by
    rw [abs_le] at hx ⊢
    constructor <;> linarith
  simp only [refl_re, refl_im]
  simp only [apexAt, peak, if_true, Bool.false_eq_true, if_false]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem isFan_corner (ha : 1 ≤ a) (hn : a + g < n) :
    Fan.IsFan (apexAt n a true) corner (2 * g + 1) :=
  isFan_of_high (apexAt_high ha hn).1

/-- In the reference the apexes are exchanged by the half turn. -/
theorem refl_apexAt_ref (b : Bool) : refl g (apexAt (g + 2) 1 b) = apexAt (g + 2) 1 (!b) := by
  apply Complex.ext <;> cases b <;> simp [refl, apexAt, mid] <;> ring

/-- The edge of a triangle of a region. -/
def triPiece : RegionIndex g → ℕ
  | .inl (k, _) => 2 * k + 1
  | .inr (k, _) => 2 * k

/-- The side of a triangle of a region. -/
def triUp : RegionIndex g → Bool
  | .inl (_, b) => b
  | .inr (_, b) => b

/-- The places of the apex and the left and the right corner in a triangle of a region. -/
def triOrder : RegionIndex g → Fin 3 → Fin 3
  | .inl (_, false) => ![0, 1, 2]
  | .inl (_, true) => ![2, 0, 1]
  | .inr (_, false) => ![0, 2, 1]
  | .inr (_, true) => ![2, 1, 0]

theorem triPiece_lt (x : RegionIndex g) : triPiece x < 2 * g + 1 := by
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> simp only [triPiece] <;> omega

theorem sum_triOrder (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3)) :
    q (triOrder x 0) + q (triOrder x 1) + q (triOrder x 2) = 1 := by
  have h := sum_simplex q
  rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> cases b <;> simp [triOrder] <;> linarith

/-- The corners of the page of a triangle of a region. -/
def triVertex (h : a + g ≤ n) (x : RegionIndex g) (l : Fin 3) : Vertex n :=
  (rowTable n (regionTri h x)).1 (triOrder x l)

theorem gapLeft_region (h : a + g ≤ n) (ha : 1 ≤ a) (k : Fin (g + 1)) :
    Stages.gapLeft (n := n) ⟨a + k, by omega⟩ = .rightEnd ⟨a + k - 1, by omega⟩ := by
  rw [show (⟨a + k.val, by omega⟩ : Fin (n + 1)) = ⟨a + k.val - 1 + 1, by omega⟩ from
    Fin.ext (by simp only; omega), Stages.gapLeft_succ]

theorem position_triVertex (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n) (x : RegionIndex g) :
    position (slots n) (triVertex h x 0) = shift a + apexAt n a (triUp x) ∧
      position (slots n) (triVertex h x 1) = shift a + corner (triPiece x) ∧
      position (slots n) (triVertex h x 2) = shift a + corner (triPiece x + 1) := by
  have hA : ∀ b, shift a + apexAt n a b = ⟨mid n, if b then peak n else -peak n⟩ := fun b => by
    apply Complex.ext <;> simp [shift, apexAt]
  rcases x with ⟨k, b⟩ | ⟨k, b⟩
  · have e : regionTri h (.inl (k, b)) = number n (.inl (⟨a + k, by omega⟩, b)) := rfl
    simp only [triVertex, e, Stages.rowTable_number, triPiece, triUp,
      show 2 * k.val + 1 + 1 = 2 * (k.val + 1) by ring, corner_two_mul,
      corner_two_mul_add_one, hA]
    cases b <;> simp [triOrder, row, Stages.rowClockwise, Stages.turnover, position, slots,
      shift, Equiv.swap_apply_def] <;> refine ⟨?_, ?_⟩ <;> ring
  · have e : regionTri h (.inr (k, b)) = number n (.inr (.inl (⟨a + k, by omega⟩, b))) := rfl
    have hl : position (slots n) (Stages.gapLeft (n := n) ⟨a + k, by omega⟩) =
        shift a + ((k : ℕ) + (1 / 20 : ℝ) • slitDir) := by
      rw [gapLeft_region h ha]
      simp [position, slots, shift, Nat.cast_sub (show 1 ≤ a + k.val by omega)]
      ring
    have hr : position (slots n) (Stages.gapRight (n := n) ⟨a + k, by omega⟩) =
        shift a + ((k : ℕ) + 1 - (1 / 20 : ℝ) • slitDir) := by
      rw [Stages.gapRight_of_lt (by omega)]
      simp [position, slots, shift]
      ring
    simp only [triVertex, e, Stages.rowTable_number, triPiece, triUp, corner_two_mul,
      corner_two_mul_add_one, hA]
    cases b <;> simp [triOrder, row, Stages.rowClockwise, Stages.turnover,
      Equiv.swap_apply_def, hl, hr] <;> simp [position]

/-- **The straight points of a region.** -/
theorem regionPoint_eq (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n) (x : RegionIndex g)
    (q : stdSimplex ℝ (Fin 3)) :
    regionPoint h x q = shift a + (q (triOrder x 0) • apexAt n a (triUp x) +
      q (triOrder x 1) • corner (triPiece x) + q (triOrder x 2) • corner (triPiece x + 1)) := by
  obtain ⟨h0, h1, h2⟩ := position_triVertex h ha hn x
  have key : regionPoint h x q = q (triOrder x 0) • position (slots n) (triVertex h x 0) +
      q (triOrder x 1) • position (slots n) (triVertex h x 1) +
      q (triOrder x 2) • position (slots n) (triVertex h x 2) := by
    rcases x with ⟨k, b⟩ | ⟨k, b⟩ <;> cases b <;>
      simp [regionPoint, Model.point, triVertex, triOrder, Fin.sum_univ_three] <;> abel
  have hs : (q (triOrder x 0) : ℂ) + q (triOrder x 1) + q (triOrder x 2) = 1 := by
    exact_mod_cast sum_triOrder x q
  rw [key, h0, h1, h2]
  simp only [Complex.real_smul]
  linear_combination shift a * hs

/-- A straight point of a region, as a point of the row. -/
theorem exists_rowPoint_eq (h : a + g ≤ n) (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3)) :
    ∃ q' : stdSimplex ℝ (Fin 3),
      Model.point (position (slots n)) (rowStage n) (regionTri h x) q' = regionPoint h x q ∧
      ∀ w, weight (rowStage n) (regionTri h x) q' w =
        weight (fun i => (rowTable n i).1) (regionTri h x) q w := by
  set c := Stages.turnover (rowTable n (regionTri h x)).2
  refine ⟨⟨fun l => q (c l), fun l => q.2.1 _, ?_⟩, ?_, fun w => ?_⟩
  · exact (Equiv.sum_comp c fun l => (q : Fin 3 → ℝ) l).trans q.2.2
  all_goals rw [← funext (Stages.anticlockwise_rowTable n)]
  · exact Equiv.sum_comp c fun l =>
      (q l : ℝ) • position (slots n) ((rowTable n (regionTri h x)).1 l)
  · exact Equiv.sum_comp c fun l => if (rowTable n (regionTri h x)).1 l = w then q l else 0

/-- The straight points lie in the hexagon. -/
theorem regionPoint_mem_hexagon (h : a + g ≤ n) (x : RegionIndex g)
    (q : stdSimplex ℝ (Fin 3)) : regionPoint h x q ∈ hexagon n := by
  obtain ⟨q', hq', -⟩ := exists_rowPoint_eq h x q
  exact hq' ▸ (Stages.triangulates_rowStage n).isPositive.point_mem _ _

/-- **A straight point on a slit** has no weight at the apex and lies at a corner or on a slit
between its corners. -/
theorem regionPoint_mem_slit (h : a + g ≤ n) (ha : 1 ≤ a) (hn : a + g < n) {x : RegionIndex g}
    {q : stdSimplex ℝ (Fin 3)} {k : Fin n}
    (hk : regionPoint h x q ∈
      segment ℝ (position (slots n) (.leftEnd k)) (position (slots n) (.rightEnd k))) :
    q (triOrder x 0) = 0 ∧
      (q (triOrder x 1) = 0 ∨ q (triOrder x 2) = 0 ∨ Odd (triPiece x)) := by
  obtain ⟨s, t, hs, ht, hst, e⟩ := hk
  obtain ⟨q', hq', hw⟩ := exists_rowPoint_eq h x q
  let qk : stdSimplex ℝ (Fin 3) := ⟨![s, t, 0], fun l => by fin_cases l <;> simp [hs, ht],
    by simp [Fin.sum_univ_three, hst]⟩
  have qk_apply : ∀ l, qk l = ![s, t, 0] l := fun _ => rfl
  have ek : Model.point (position (slots n)) (rowStage n) (number n (.inl (k, true))) qk =
      regionPoint h x q := by
    simp [Model.point, Fin.sum_univ_three, rowStage, row, qk_apply, ← e]
  have key := (Stages.triangulates_rowStage n).isPositive.weight_eq (hq'.trans ek.symm)
  have hzero : ∀ l, triVertex h x l ≠ .leftEnd k → triVertex h x l ≠ .rightEnd k →
      q (triOrder x l) = 0 := fun l hl hr => by
    have h0 := congrFun key (triVertex h x l)
    rw [hw] at h0
    have hz : weight (rowStage n) (number n (.inl (k, true))) qk (triVertex h x l) = 0 := by
      simp [weight, Fin.sum_univ_three, rowStage, row, qk_apply, Ne.symm hl, Ne.symm hr]
      by_cases htop : Vertex.top = triVertex h x l <;> simp [htop]
    rw [hz] at h0
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by
      split
      · exact q.2.1 j
      · exact le_rfl).1 h0 (triOrder x l) (Finset.mem_univ _)
    simpa [triVertex] using this
  refine ⟨hzero 0 ?_ ?_, ?_⟩
  rotate_left 2
  · by_contra hne
    push Not at hne
    obtain ⟨h1, h2, hodd⟩ := hne
    rcases x with ⟨j, b⟩ | ⟨j, b⟩
    · exact hodd (by simp [triPiece])
    -- the corners of a gap belong to two slits
    have e1 : triVertex h (.inr (j, b)) 1 = .rightEnd ⟨a + j - 1, by omega⟩ := by
      have e : regionTri h (.inr (j, b)) = number n (.inr (.inl (⟨a + j, by omega⟩, b))) := rfl
      simp only [triVertex, e, Stages.rowTable_number]
      cases b <;> simp [triOrder, row, Stages.rowClockwise, Stages.turnover, gapLeft_region h ha]
    have e2 : triVertex h (.inr (j, b)) 2 = .leftEnd ⟨a + j, by omega⟩ := by
      have e : regionTri h (.inr (j, b)) = number n (.inr (.inl (⟨a + j, by omega⟩, b))) := rfl
      simp only [triVertex, e, Stages.rowTable_number]
      cases b <;> simp [triOrder, row, Stages.rowClockwise, Stages.turnover,
        Equiv.swap_apply_def, Stages.gapRight_of_lt (show a + j.val < n by omega)]
    by_cases hjk : k.val = a + j
    · exact h1 (hzero 1 (by simp [e1]) (by
        rw [e1]
        simp [Fin.ext_iff]
        omega))
    · exact h2 (hzero 2 (by
        rw [e2]
        simp [Fin.ext_iff]
        omega) (by simp [e2]))
  all_goals
    intro e0
    have := congrArg (fun w => (position (slots n) w).im) e0
    simp only [(position_triVertex h ha hn x).1] at this
    have hp := one_lt_peak n
    simp [apexAt, shift, position, slots, slitDir] at this
    split_ifs at this <;> linarith

end FieldTheoryResults.Orbifold

end
