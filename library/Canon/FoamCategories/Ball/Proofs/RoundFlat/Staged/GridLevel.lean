/-
The level shown by a cobordism retimed over a grid.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Staged.Schedule
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Shift
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Branch

/-!
# Levels over a grid

The level over a place at a time is the staircase of a grid, lessened by the tent of each of
finitely many marked points as far as a weight of the distance to the point's place is short of
one.  It is near the time, it is the time itself near a marked point, and its differential in
space is that of the weights times the tents.

## Main definitions

* `FloerLinks.EventValues.gridLevel`.
-/

noncomputable section

open Set Canon Canon.LinkCobordism
open scoped Manifold ContDiff Topology

namespace FloerLinks.EventValues

open FoamCat FlatMap GlFoam

variable {N : ℕ} {P : Finset SpaceTime} {idx : SpaceTime → ℕ} {w : ℝ → ℝ}

/-- The level shown over the place `x` at the time `τ`. -/
def gridLevel (N : ℕ) (P : Finset SpaceTime) (idx : SpaceTime → ℕ) (w : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) : ℝ :=
  stair N τ - ∑ p ∈ P, (1 - w (distSq (planeProj p.1) x)) * tent N (idx p) τ

theorem distSq_nonneg (c : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ distSq c x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem contDiff_distSq (c : ℝ × ℝ) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => distSq c x := by
  unfold distSq
  fun_prop

theorem contDiff_gridLevel (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ fun z : SpaceTime => gridLevel N P idx w z.1 z.2 :=
  (contDiff_stair.comp contDiff_snd).sub (ContDiff.sum fun _ _ =>
    (contDiff_const.sub (hw.comp ((contDiff_distSq _).comp contDiff_fst))).mul
      ((contDiff_tent _).comp contDiff_snd))

/-- The level is near the time. -/
theorem abs_gridLevel_sub_le (hN : 0 < N) (hw : ∀ a, w a ∈ Icc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 3)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    |gridLevel N P idx w x τ - τ| ≤ (P.card + 1) / N := by
  rw [gridLevel, sub_right_comm, add_div]
  refine (abs_sub _ _).trans ?_
  rw [add_comm (P.card / N : ℝ)]
  refine add_le_add (abs_stair_sub_le hN hτ) ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  rw [← mul_one_div, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul P _ _ fun p _ => ?_
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)).trans (abs_tent_le _ _)
  all_goals linarith [(hw (distSq (planeProj p.1) x)).1, (hw (distSq (planeProj p.1) x)).2]

/-- A tent of a marked point stands near its time. -/
theorem tent_eq_zero_of_far (hN : 0 < N) {p : SpaceTime} (hidx : p.2 * N = idx p + 2 / 3) {τ : ℝ}
    (hτ : 3 / N ≤ |τ - p.2|) : tent N (idx p) τ = 0 := by
  refine tent_of_notMem ?_
  rw [show τ * N - idx p = (τ - p.2) * N + 2 / 3 by linear_combination hidx]
  rw [div_le_iff₀ (Nat.cast_pos.2 hN : (0 : ℝ) < N)] at hτ
  rcases le_or_gt 0 (τ - p.2) with h | h
  · exact .inr (by rw [abs_of_nonneg h] at hτ; linarith)
  · exact .inl (by rw [abs_of_neg h] at hτ; linarith)

/-- Where the weight of a marked point is one and no other tent stands, a time whose way towards
its level comes close to the time of that point is its own level. -/
theorem gridLevel_eq_self (hN : 0 < N) {p : SpaceTime} (hidx : p.2 * N = idx p + 2 / 3)
    {x : EuclideanSpace ℝ (Fin 3)} (hw : w (distSq (planeProj p.1) x) = 1) {τ : ℝ}
    (hrest : ∀ q ∈ P, q ≠ p → tent N (idx q) τ = 0) (hτ : τ ∈ Icc (0 : ℝ) 1) {l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1)
    (hnear : |τ + l * (gridLevel N P idx w x τ - τ) - p.2| < 1 / (16 * N)) :
    gridLevel N P idx w x τ = τ := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hlev : gridLevel N P idx w x τ = stair N τ := by
    rw [gridLevel, Finset.sum_eq_zero, sub_zero]
    intro q hq
    rcases eq_or_ne q p with rfl | hqp
    · rw [hw, sub_self, zero_mul]
    · rw [hrest q hq hqp, mul_zero]
  rw [hlev] at hnear ⊢
  obtain ⟨j, hj, hu⟩ := exists_cell hN hτ
  set u := τ * N - j with hudef
  have hs := gridStep_mem u
  have hst := stair_of_cell hj hu
  have hv : (τ + l * (stair N τ - τ)) * N - j = u + l * (gridStep u - u) := by
    rw [hst, ← hudef]
    field_simp
    rw [hudef]
    ring
  have h : |u + l * (gridStep u - u) + ((j : ℝ) - idx p - 2 / 3)| < 1 / 16 := by
    rw [← hv, show (τ + l * (stair N τ - τ)) * N - j + ((j : ℝ) - idx p - 2 / 3) =
      (τ + l * (stair N τ - τ) - p.2) * N by linear_combination hidx, abs_mul, Nat.abs_cast]
    calc _ < 1 / (16 * N : ℝ) * N := mul_lt_mul_of_pos_right hnear hN'
      _ = 1 / 16 := by field_simp
  rw [abs_lt] at h
  have hb : u + l * (gridStep u - u) ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hl.1, hl.2, hu.1, hs.1], by nlinarith [hl.1, hl.2, hu.2, hs.2]⟩
  obtain rfl : j = idx p := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · linarith [(by exact_mod_cast h' : (j : ℝ) + 1 ≤ idx p), hb.2, h.1]
    · linarith [(by exact_mod_cast h' : (idx p : ℝ) + 1 ≤ j), hb.1, h.2]
  have hu3 : 3 / 8 ≤ u := le_of_not_gt fun h' => by
    nlinarith [gridStep_le_self hu.1 (by linarith : u ≤ 3 / 4), hl.1]
  have hu4 : u ≤ 3 / 4 := le_of_not_gt fun h' => by
    nlinarith [self_le_gridStep hu3 hu.2, hl.1]
  rw [hst, gridStep_eq hu3 hu4, hudef]
  field_simp
  ring

/-- The differential of the level in space. -/
theorem hasFDerivAt_gridLevel (hw : ContDiff ℝ ∞ w) (x : EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    HasFDerivAt (fun y => gridLevel N P idx w y τ)
      (∑ p ∈ P, tent N (idx p) τ • fderiv ℝ (fun y => w (distSq (planeProj p.1) y)) x) x := by
  refine ((HasFDerivAt.fun_sum fun p _ => ((hasFDerivAt_const (1 : ℝ) x).sub
    ((hw.comp (contDiff_distSq (planeProj p.1))).differentiable (by simp) x).hasFDerivAt).mul_const
      (tent N (idx p) τ)).const_sub (stair N τ)).congr_fderiv ?_
  simp [Finset.sum_neg_distrib, Function.comp_def]

end FloerLinks.EventValues

end
