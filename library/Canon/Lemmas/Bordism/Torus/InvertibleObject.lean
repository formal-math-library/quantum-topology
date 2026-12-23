import Canon.Lemmas.Bordism.Torus.InvertibleClosed

/-!
# Objects when the 2-morphisms are invertible

On the manifold `N` of an object with the two functions `(x, y)`, the functions
`(x, x² - 1/4 - y²)` and `(x, 1/4 - (x - 1)² - y²)` cut out a saddle and a circle times the
object.  The saddle makes the cap followed by the cup invertible, the circle is closed and so the
cup followed by the cap is invertible.  Hence the cup is invertible, so the product of the object
and its reversal has an invertible value, and so has the object.

## Main definitions

* `HigherBord.saddleFun`, `HigherBord.circleFun`, `HigherBord.cupFun`: the second functions of
  the saddle, of the circle and of the cups between the two.

## Main results

* `HigherBord.StructuredSubset.invHor_cell_cup`: the cup is invertible, if the saddle and the
  circle are.
* `HigherBord.StructuredSubset.invObj_cell_of_saddle_of_circle`: objects, from these two.
* `HigherBord.StructuredSubset.invObj_cell_of_invVert`: objects.
-/

noncomputable section

open Bundle Set Function Filter CategoryTheory Simplicial Opposite TensorCat HigherCat
open HigherCat.TwoFold
open scoped ContDiff Topology

namespace HigherBord

/-- The interpolation `(1 - p) (x² - 1/4) + p (1/4 - (x - 1)²) - y²` between the saddle and the
circle. -/
def cupFun (p x y : ℝ) : ℝ := ((1 - p) * (x ^ 2 - 1 / 4) + p * (1 / 4 - (x - 1) ^ 2)) - y ^ 2

/-- The saddle `x² - 1/4 - y²`. -/
abbrev saddleFun : ℝ → ℝ → ℝ := cupFun 0

/-- The circle `1/4 - (x - 1)² - y²`. -/
abbrev circleFun : ℝ → ℝ → ℝ := cupFun 1

/-- The saddle in coordinates. -/
theorem saddleFun_apply (x y : ℝ) : saddleFun x y = x ^ 2 - 1 / 4 - y ^ 2 := by
  simp [saddleFun, cupFun]

/-- The circle in coordinates. -/
theorem circleFun_apply (x y : ℝ) : circleFun x y = 1 / 4 - (x - 1) ^ 2 - y ^ 2 := by
  simp [circleFun, cupFun]

/-- The interpolation is smooth. -/
theorem contDiff_planeMap_cupFun : ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ =>
    planeMap (fun x _ => x) (cupFun z.2) z.1 := by
  have h0 : ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ => z.1 0 :=
    (contDiff_apply ℝ ℝ (0 : Fin (1 + 1))).comp contDiff_fst
  have h1 : ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ => z.1 1 :=
    (contDiff_apply ℝ ℝ (1 : Fin (1 + 1))).comp contDiff_fst
  refine contDiff_pi.2 (Fin.forall_fin_two.2 ⟨h0, ?_⟩)
  show ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ => cupFun z.2 (z.1 0) (z.1 1)
  exact (((contDiff_const.sub contDiff_snd).mul ((h0.pow 2).sub contDiff_const)).add
    (contDiff_snd.mul (contDiff_const.sub ((h0.sub contDiff_const).pow 2)))).sub (h1.pow 2)

/-- Each of the functions is smooth. -/
theorem contDiff_planeMap_cupFun_apply (p : ℝ) :
    ContDiff ℝ ∞ (planeMap (fun x _ => x) (cupFun p)) :=
  contDiff_planeMap_cupFun.comp (contDiff_id.prodMk contDiff_const)

/-- The partial derivatives of the interpolation. -/
theorem deriv_cupFun (p x y : ℝ) :
    deriv (fun x' => cupFun p x' y) x = (1 - p) * (2 * x) + p * (-(2 * (x - 1))) ∧
      deriv (cupFun p x) y = -(2 * y) := by
  have h1 : HasDerivAt (fun x' : ℝ => x' ^ 2 - 1 / 4) (2 * x) x :=
    (((hasDerivAt_id x).fun_pow 2).sub_const _).congr_deriv (by simp)
  have h2 : HasDerivAt (fun x' : ℝ => 1 / 4 - (x' - 1) ^ 2) (-(2 * (x - 1))) x :=
    ((((hasDerivAt_id x).sub_const 1).fun_pow 2).const_sub _).congr_deriv (by simp)
  exact ⟨(((h1.const_mul (1 - p)).add (h2.const_mul p)).sub_const _).deriv,
    show deriv (fun y' : ℝ => ((1 - p) * (x ^ 2 - 1 / 4) + p * (1 / 4 - (x - 1) ^ 2)) - y' ^ 2) y
      = _ by simp⟩

namespace Cuts

/-- Three increasing numbers as a monotone family. -/
theorem monotone_three {a b c : ℝ} (h : a ≤ b) (h' : b ≤ c) :
    Monotone (![a, b, c] : Fin 3 → ℝ) :=
  Fin.monotone_iff_le_succ.2 (Fin.forall_fin_two.2 ⟨h, h'⟩)

/-- The interval round `0` in the second direction. -/
def middle : IntSimplex 0 0 := IntSimplex.const 0 0 (-1 / 16) (1 / 16) (by norm_num)

/-- The whole saddle at the lower level. -/
def saddleLow : Cuts 0 0 :=
  mk (IntSimplex.const 0 0 (-9 / 8) (9 / 8) (by norm_num))
    (IntSimplex.const 0 0 (-9 / 16) (-7 / 16) (by norm_num))

/-- The saddle as a 2-morphism. -/
def saddleSlab : Cuts 1 1 :=
  mk (IntSimplex.constPair 0 (-9 / 8) (-7 / 8) (7 / 8) (9 / 8) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (IntSimplex.constPair 0 (-9 / 16) (-7 / 16) (-1 / 16) (1 / 16) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))

/-- The top of the saddle cut in the middle. -/
def saddleTop : Cuts 2 0 :=
  mk (IntSimplex.ofEnds ![-9 / 8, -1 / 8, 7 / 8] ![-7 / 8, 1 / 8, 9 / 8]
    (by intro j; fin_cases j <;> norm_num) (monotone_three (by norm_num) (by norm_num))
    (monotone_three (by norm_num) (by norm_num))) middle

/-- The circle cut in the middle. -/
def circleCuts : Cuts 2 0 :=
  mk (IntSimplex.ofEnds ![-1 / 8, 7 / 8, 15 / 8] ![1 / 8, 9 / 8, 17 / 8]
    (by intro j; fin_cases j <;> norm_num) (monotone_three (by norm_num) (by norm_num))
    (monotone_three (by norm_num) (by norm_num))) middle

/-- The cuts of the cup. -/
def cupCuts : Cuts 1 0 :=
  mk (IntSimplex.constPair 0 (-1 / 8) (1 / 8) (7 / 8) (9 / 8) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)) middle

/-- The cuts of the target of the cup. -/
def pairCuts : Cuts 0 0 := mk (IntSimplex.const 0 0 (7 / 8) (9 / 8) (by norm_num)) middle

/-- The intervals in both directions are `[-3, 3]`. -/
def IsSquare (I : Cuts 0 0) : Prop := ∀ i j, I.left i j = -3 ∧ I.right i j = 3

variable {I : Cuts 0 0}

/-- The points of the square lie in its box. -/
theorem IsSquare.inBox (h : I.IsSquare) {x y : ℝ} (h1 : -3 < x) (h2 : x < 3) (h3 : -3 < y)
    (h4 : y < 3) : I.InBox ![x, y] :=
  Fin.forall_fin_two.2 ⟨⟨(h _ _).1.trans_lt h1, h2.trans_eq (h _ _).2.symm⟩,
    ⟨(h _ _).1.trans_lt h3, h4.trans_eq (h _ _).2.symm⟩⟩

/-- All first coordinates of the square lie in the zone. -/
theorem IsSquare.zone (h : I.IsSquare) {x : ℝ} (h1 : -3 < x) (h2 : x < 3) : I.Zone x :=
  ⟨0, (h _ _).1.trans_le h1.le, h2.le.trans_eq (h _ _).2.symm⟩

/-- Cuts fit when over their box the gradient does not vanish near the levels and the second
partial derivative does not vanish near the intervals of the first direction. -/
theorem IsSquare.planeFits {a b : ℕ} (h : I.IsSquare) {J : Cuts a b} (p : ℝ)
    (hbox : ∀ x y, J.InBox ![x, cupFun p x y] → (-3 < x ∧ x < 3) ∧ y ^ 2 < 9)
    (h1 : ∀ x y j, J.InBox ![x, cupFun p x y] → J.left 1 j ≤ cupFun p x y →
      cupFun p x y ≤ J.right 1 j → y = 0 → deriv (fun x' => cupFun p x' y) x ≠ 0)
    (h0 : ∀ x y j, J.InBox ![x, cupFun p x y] → J.left 0 j ≤ x → x ≤ J.right 0 j → y ≠ 0) :
    I.PlaneFits univ univ (fun x _ => x) (cupFun p) J := by
  refine ⟨fun x y _ hb => ?_, fun x y _ hb j hlo hhi => ?_, fun x y _ hb j hlo hhi => ?_⟩
  · obtain ⟨hx, hy⟩ := hbox x y hb
    exact ⟨h.inBox hx.1 hx.2 (by nlinarith) (by nlinarith), mem_univ _⟩
  · obtain ⟨hx, -⟩ := hbox x y hb
    refine Or.inr ⟨h.zone hx.1 hx.2, ?_⟩
    by_cases hy : y = 0
    · exact Or.inl (h1 x y j hb hlo hhi hy)
    · exact Or.inr (by rw [(deriv_cupFun p x y).2]; simpa using hy)
  · obtain ⟨hx, -⟩ := hbox x y hb
    refine ⟨h.zone hx.1 hx.2, ?_⟩
    rw [deriv_id'', (deriv_cupFun p x y).2, deriv_const, zero_mul, sub_zero, one_mul]
    simpa using h0 x y j hb hlo hhi

/-- The lower level of the saddle fits. -/
theorem planeFits_saddleLow (h : I.IsSquare) :
    I.PlaneFits univ univ (fun x _ => x) saddleFun saddleLow := by
  have hin : ∀ x y, saddleLow.InBox ![x, saddleFun x y] → (-9 / 8 < x ∧ x < 9 / 8) ∧
      (-9 / 16 < x ^ 2 - 1 / 4 - y ^ 2 ∧ x ^ 2 - 1 / 4 - y ^ 2 < -7 / 16) := fun x y hb =>
    ⟨hb 0, saddleFun_apply x y ▸ hb 1⟩
  refine h.planeFits 0 (fun x y hb => ?_) (fun x y j hb _ _ hy => ?_) fun x y j hb _ _ hy => ?_ <;>
    obtain ⟨h0, h1⟩ := hin x y hb
  · exact ⟨⟨by linarith, by linarith⟩, by nlinarith⟩
  · subst hy; nlinarith [h1.2]
  · subst hy; nlinarith [h1.2]

/-- The saddle as a 2-morphism fits. -/
theorem planeFits_saddleSlab (h : I.IsSquare) :
    I.PlaneFits univ univ (fun x _ => x) saddleFun saddleSlab := by
  have hin : ∀ x y, saddleSlab.InBox ![x, saddleFun x y] → (-9 / 8 < x ∧ x < 9 / 8) ∧
      (-9 / 16 < x ^ 2 - 1 / 4 - y ^ 2 ∧ x ^ 2 - 1 / 4 - y ^ 2 < 1 / 16) := fun x y hb =>
    ⟨hb 0, saddleFun_apply x y ▸ hb 1⟩
  refine h.planeFits 0 (fun x y hb => ?_) (fun x y j hb hlo hhi hy => ?_)
    fun x y j hb hlo hhi hy => ?_ <;> obtain ⟨h0, h1⟩ := hin x y hb
  · exact ⟨⟨by linarith, by linarith⟩, by nlinarith⟩
  · subst hy
    rw [(deriv_cupFun 0 x 0).1]
    intro hx
    obtain rfl : x = 0 := by linarith
    obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
      rcases j with ⟨_ | _ | j, hj⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
    · have : saddleFun 0 0 ≤ -7 / 16 := hhi
      norm_num [saddleFun_apply] at this
    · have : (-1 / 16 : ℝ) ≤ saddleFun 0 0 := hlo
      norm_num [saddleFun_apply] at this
  · subst hy
    have hx : (7 / 8 : ℝ) ^ 2 ≤ x ^ 2 := by
      obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
        rcases j with ⟨_ | _ | j, hj⟩
        exacts [Or.inl rfl, Or.inr rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
      · have : x ≤ -7 / 8 := hhi
        nlinarith
      · have : (7 / 8 : ℝ) ≤ x := hlo
        nlinarith
    nlinarith [h1.2]

/-- The top of the saddle cut in the middle fits. -/
theorem planeFits_saddleTop (h : I.IsSquare) :
    I.PlaneFits univ univ (fun x _ => x) saddleFun saddleTop := by
  have hin : ∀ x y, saddleTop.InBox ![x, saddleFun x y] → (-9 / 8 < x ∧ x < 9 / 8) ∧
      (-1 / 16 < x ^ 2 - 1 / 4 - y ^ 2 ∧ x ^ 2 - 1 / 4 - y ^ 2 < 1 / 16) := fun x y hb =>
    ⟨hb 0, saddleFun_apply x y ▸ hb 1⟩
  refine h.planeFits 0 (fun x y hb => ?_) (fun x y j hb _ _ hy => ?_)
    fun x y j hb hlo hhi hy => ?_ <;> obtain ⟨h0, h1⟩ := hin x y hb
  · exact ⟨⟨by linarith, by linarith⟩, by nlinarith⟩
  · subst hy
    rw [(deriv_cupFun 0 x 0).1]
    intro hx
    obtain rfl : x = 0 := by linarith
    norm_num at h1
  · subst hy
    obtain rfl | rfl | rfl : j = (0 : Fin 3) ∨ j = (1 : Fin 3) ∨ j = (2 : Fin 3) := by
      rcases j with ⟨_ | _ | _ | j, hj⟩
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
        absurd hj (show ¬ j + 3 < 3 by omega)]
    · have : x ≤ -7 / 8 := hhi
      nlinarith
    · have h2 : -1 / 8 ≤ x := hlo
      have h3 : x ≤ 1 / 8 := hhi
      nlinarith
    · have : (7 / 8 : ℝ) ≤ x := hlo
      nlinarith

/-- The circle cut in the middle fits. -/
theorem planeFits_circleCuts (h : I.IsSquare) :
    I.PlaneFits univ univ (fun x _ => x) circleFun circleCuts := by
  have hin : ∀ x y, circleCuts.InBox ![x, circleFun x y] → (-1 / 8 < x ∧ x < 17 / 8) ∧
      (-1 / 16 < 1 / 4 - (x - 1) ^ 2 - y ^ 2 ∧ 1 / 4 - (x - 1) ^ 2 - y ^ 2 < 1 / 16) :=
    fun x y hb => ⟨hb 0, circleFun_apply x y ▸ hb 1⟩
  refine h.planeFits 1 (fun x y hb => ?_) (fun x y j hb _ _ hy => ?_)
    fun x y j hb hlo hhi hy => ?_ <;> obtain ⟨h0, h1⟩ := hin x y hb
  · exact ⟨⟨by linarith, by linarith⟩, by nlinarith⟩
  · subst hy
    rw [(deriv_cupFun 1 x 0).1]
    intro hx
    obtain rfl : x = 1 := by linarith
    norm_num at h1
  · subst hy
    obtain rfl | rfl | rfl : j = (0 : Fin 3) ∨ j = (1 : Fin 3) ∨ j = (2 : Fin 3) := by
      rcases j with ⟨_ | _ | _ | j, hj⟩
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
        absurd hj (show ¬ j + 3 < 3 by omega)]
    · have : x ≤ 1 / 8 := hhi
      nlinarith
    · have h2 : 7 / 8 ≤ x := hlo
      have h3 : x ≤ 9 / 8 := hhi
      nlinarith
    · have : (15 / 8 : ℝ) ≤ x := hlo
      nlinarith

/-- The cups between the saddle and the circle fit. -/
theorem planeFits_cupCuts (h : I.IsSquare) (p : Icc (0 : ℝ) 1) :
    I.PlaneFits univ univ (fun x _ => x) (cupFun p) cupCuts := by
  obtain ⟨p, hp0, hp1⟩ := p
  have hin : ∀ x y, cupCuts.InBox ![x, cupFun p x y] → (-1 / 8 < x ∧ x < 9 / 8) ∧
      (-1 / 16 < cupFun p x y ∧ cupFun p x y < 1 / 16) := fun x y hb => ⟨hb 0, hb 1⟩
  -- the sum is below the level on the left and above it on the right
  have low : ∀ x, -1 / 8 < x → x ≤ 1 / 8 → cupFun p x 0 < -1 / 16 := fun x h1 h2 => by
    have := mul_le_mul_of_nonneg_left (show x ^ 2 - 1 / 4 ≤ -1 / 8 by nlinarith)
      (sub_nonneg.2 hp1)
    have := mul_le_mul_of_nonneg_left (show 1 / 4 - (x - 1) ^ 2 ≤ -1 / 8 by nlinarith) hp0
    unfold cupFun
    linarith
  have high : ∀ x, 7 / 8 ≤ x → x < 9 / 8 → 1 / 16 < cupFun p x 0 := fun x h1 h2 => by
    have := mul_le_mul_of_nonneg_left (show 1 / 8 ≤ x ^ 2 - 1 / 4 by nlinarith)
      (sub_nonneg.2 hp1)
    have := mul_le_mul_of_nonneg_left (show 1 / 8 ≤ 1 / 4 - (x - 1) ^ 2 by nlinarith) hp0
    unfold cupFun
    linarith
  refine h.planeFits p (fun x y hb => ?_) (fun x y j hb _ _ hy => ?_)
    fun x y j hb hlo hhi hy => ?_ <;> obtain ⟨h0, h1⟩ := hin x y hb
  · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    have := mul_le_mul_of_nonneg_left (show x ^ 2 - 1 / 4 ≤ 3 / 2 by nlinarith)
      (sub_nonneg.2 hp1)
    have := mul_le_mul_of_nonneg_left
      (show 1 / 4 - (x - 1) ^ 2 ≤ 3 / 2 by nlinarith [sq_nonneg (x - 1)]) hp0
    unfold cupFun at h1
    linarith [h1.1]
  · subst hy
    rw [(deriv_cupFun p x 0).1]
    have hx0 : 1 / 8 < x := lt_of_not_ge fun hx => by linarith [low x h0.1 hx]
    have hx1 : x < 7 / 8 := lt_of_not_ge fun hx => by linarith [high x hx h0.2]
    intro hd
    rcases eq_or_lt_of_le hp0 with hp | hp
    · subst hp
      linarith
    · nlinarith [mul_pos hp (show 0 < 1 - x by linarith),
        mul_nonneg (sub_nonneg.2 hp1) (show 0 ≤ x by linarith)]
  · subst hy
    obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
      rcases j with ⟨_ | _ | j, hj⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
    · exact absurd h1.1 (not_lt.2 (low x h0.1 hhi).le)
    · exact absurd h1.2 (not_lt.2 (high x hlo h0.2).le)

/-- The lower point of the target of the cup, moved straight to the level `-1/2`, fits. -/
theorem planeFits_pairCuts_lower (h : I.IsSquare) (p : Icc (0 : ℝ) 1) :
    I.PlaneFits {z | z 1 < 0} {z | z 1 ≤ -1 / 4} (fun x _ => x)
      (fun x y => (1 - p) * circleFun x y + p * (y + 1 / 2)) pairCuts := by
  obtain ⟨p, hp0, hp1⟩ := p
  have hin : ∀ x y, y < 0 → pairCuts.InBox ![x, (1 - p) * circleFun x y + p * (y + 1 / 2)] →
      (7 / 8 < x ∧ x < 9 / 8) ∧ -3 < y ∧ y ≤ -1 / 4 := fun x y hy hb => by
    have h0 : 7 / 8 < x ∧ x < 9 / 8 := hb 0
    have h1 : -1 / 16 < (1 - p) * circleFun x y + p * (y + 1 / 2) ∧
        (1 - p) * circleFun x y + p * (y + 1 / 2) < 1 / 16 := hb 1
    rw [circleFun_apply] at h1
    refine ⟨h0, lt_of_not_ge fun hy' => ?_, not_lt.1 fun hy' => ?_⟩
    · have := mul_le_mul_of_nonneg_left
        (show 1 / 4 - (x - 1) ^ 2 - y ^ 2 ≤ -1 by nlinarith [sq_nonneg (x - 1)])
        (sub_nonneg.2 hp1)
      have := mul_le_mul_of_nonneg_left (show y + 1 / 2 ≤ -1 by linarith) hp0
      linarith [h1.1]
    · have := mul_le_mul_of_nonneg_left
        (show 1 / 8 ≤ 1 / 4 - (x - 1) ^ 2 - y ^ 2 by nlinarith) (sub_nonneg.2 hp1)
      have := mul_le_mul_of_nonneg_left (show 1 / 8 ≤ y + 1 / 2 by linarith) hp0
      linarith [h1.2]
  have hd : ∀ x y, y < 0 →
      deriv (fun y' => (1 - p) * circleFun x y' + p * (y' + 1 / 2)) y ≠ 0 := fun x y hy => by
    have hc : HasDerivAt (circleFun x) (-(2 * y)) y := by
      rw [show circleFun x = fun y' => 1 / 4 - (x - 1) ^ 2 - y' ^ 2 from
        funext (circleFun_apply x)]
      exact (((hasDerivAt_id y).fun_pow 2).const_sub _).congr_deriv (by simp)
    have hD : deriv (fun y' => (1 - p) * circleFun x y' + p * (y' + 1 / 2)) y =
        (1 - p) * -(2 * y) + p * 1 :=
      ((hc.const_mul (1 - p)).add (((hasDerivAt_id y).add_const _).const_mul p)).deriv
    rw [hD]
    intro h0
    rcases eq_or_lt_of_le hp0 with hp | hp
    · subst hp
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hp1) (neg_nonneg.2 hy.le)]
  refine ⟨fun x y hy hb => ?_, fun x y hy hb j _ _ => ?_, fun x y hy hb j _ _ => ?_⟩ <;>
    obtain ⟨h0, hy1, hy2⟩ := hin x y hy hb
  · exact ⟨h.inBox (by linarith) (by linarith) hy1 (by linarith), hy2⟩
  · exact Or.inr ⟨h.zone (by linarith) (by linarith), Or.inr (hd x y hy)⟩
  · refine ⟨h.zone (by linarith) (by linarith), ?_⟩
    rw [deriv_id'', deriv_const, zero_mul, sub_zero, one_mul]
    exact hd x y hy

/-- The upper point of the target of the cup fits. -/
theorem planeFits_pairCuts_upper (h : I.IsSquare) :
    I.PlaneFits {z | 0 < z 1} {z | 1 / 4 ≤ z 1} (fun x _ => x) circleFun pairCuts := by
  have hin : ∀ x y, 0 < y → pairCuts.InBox ![x, circleFun x y] →
      (7 / 8 < x ∧ x < 9 / 8) ∧ y < 3 ∧ 1 / 4 ≤ y := fun x y hy hb => by
    have h0 : 7 / 8 < x ∧ x < 9 / 8 := hb 0
    have h1 : -1 / 16 < circleFun x y ∧ circleFun x y < 1 / 16 := hb 1
    rw [circleFun_apply] at h1
    exact ⟨h0, by nlinarith [sq_nonneg (x - 1)], not_lt.1 fun hy' => by nlinarith⟩
  refine ⟨fun x y hy hb => ?_, fun x y hy hb j _ _ => ?_, fun x y hy hb j _ _ => ?_⟩ <;>
    obtain ⟨h0, hy1, hy2⟩ := hin x y hy hb
  · exact ⟨h.inBox (by linarith) (by linarith) (by linarith) hy1, hy2⟩
  · exact Or.inr ⟨h.zone (by linarith) (by linarith), Or.inr
      (by rw [circleFun, (deriv_cupFun 1 x y).2]; intro hy'; linarith)⟩
  · refine ⟨h.zone (by linarith) (by linarith), ?_⟩
    rw [deriv_id'', circleFun, (deriv_cupFun 1 x y).2, deriv_const, zero_mul, sub_zero, one_mul]
    intro hy'
    linarith

end Cuts

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

namespace StructuredSubset

variable {N : StructuredSubset F E n V} {f : V → Fin (1 + 1) → ℝ} {I : Cuts 0 0}

/-- The composite of the cap and the cup is invertible, if the saddle is. -/
theorem invHor_horFace_saddle (hC : IsSymmetricMonoidalComplete C) (h : N.Fits f I)
    (hf : ContDiff ℝ ∞ f) (hI : I.IsSquare)
    (hsaddle : ∀ hq : N.Fits (planeMap (fun x _ => x) saddleFun ∘ f) Cuts.saddleSlab,
      InvVert C Z (N.cell _ ((contDiff_planeMap_cupFun_apply 0).comp hf) _ hq))
    (ht : N.Fits (planeMap (fun x _ => x) saddleFun ∘ f) Cuts.saddleTop) :
    InvHor C Z ((N.cell _ ((contDiff_planeMap_cupFun_apply 0).comp hf) _ ht).horFace 1) := by
  have hs : ContDiff ℝ ∞ (planeMap (fun x _ => x) saddleFun) := contDiff_planeMap_cupFun_apply 0
  have hfb := h.comp_planeMap hf hs (fun _ _ => mem_univ _) (Cuts.planeFits_saddleLow hI)
  have hfq := h.comp_planeMap hf hs (fun _ _ => mem_univ _) (Cuts.planeFits_saddleSlab hI)
  have e₀ : Cuts.saddleTop.select (SimplexCategory.δ 1) (𝟙 _) =
      Cuts.saddleSlab.select (𝟙 _) (SimplexCategory.δ 0) :=
    Cuts.ext_ends (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, rfl⟩,
      Fin.forall_fin_one.2 rfl⟩) (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, rfl⟩,
        Fin.forall_fin_one.2 rfl⟩)
  have htop := invHor_vertFace_of_invVert hC (hsaddle hfq) 1 0
  rw [Cell.vertFace, Cell.vertFace, N.reindex_cell _ hfq, N.reindex_cell _ hfq] at htop
  rw [Cell.horFace, N.reindex_cell _ ht, N.cell_congr (hf' := hs.comp hf) (ht.select _ _)
    (hfq.select (𝟙 _) (SimplexCategory.δ 0)) rfl e₀]
  refine htop (invHor_cell_of_regular hC N _ _ fun v hv hv' w => ?_)
  have hv'' : Cuts.saddleLow.InBox (planeMap (fun x _ => x) saddleFun (f v)) :=
    Fin.forall_fin_two.2 ⟨hv' 0, hv' 1⟩
  obtain ⟨u, hu, hui⟩ := hfb.2 0 0 v hv hv'' (hv'' 0).1.le (hv'' 0).2.le w
  exact ⟨u, hu, funext fun i => hui i (Fin.zero_le _)⟩

/-- The composite of the cup and the cap is invertible, being closed. -/
theorem invHor_horFace_circle (hC : IsSymmetricMonoidalComplete C)
    (hvert : ∀ q : Cell (PBordStrGamma F E n (1 + 1)) 1 1 1, InvVert C Z q)
    (hf : ContDiff ℝ ∞ f)
    (hc : N.Fits (planeMap (fun x _ => x) circleFun ∘ f) Cuts.circleCuts) :
    InvHor C Z ((N.cell _ ((contDiff_planeMap_cupFun_apply 1).comp hf) _ hc).horFace 1) := by
  rw [Cell.horFace, N.reindex_cell _ hc]
  refine invHor_cell_of_closed hC hvert N _ _ fun v _ hb hz => ?_
  have h1 : -1 / 16 < circleFun (f v 0) (f v 1) := (hb 1).1
  rw [circleFun_apply] at h1
  obtain ⟨j, hlo, hhi⟩ := hz
  obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
    rcases j with ⟨_ | _ | j, hj⟩
    exacts [Or.inl rfl, Or.inr rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
  · have : f v 0 ≤ 1 / 8 := hhi
    nlinarith
  · have : (15 / 8 : ℝ) ≤ f v 0 := hlo
    nlinarith

/-- **The cup is invertible** when the saddle and the circle are. -/
theorem invHor_cell_cup (hC : IsSymmetricMonoidalComplete C) (h : N.Fits f I)
    (hf : ContDiff ℝ ∞ f) (hI : I.IsSquare)
    (hsaddle : ∀ hq : N.Fits (planeMap (fun x _ => x) saddleFun ∘ f) Cuts.saddleSlab,
      InvVert C Z (N.cell _ ((contDiff_planeMap_cupFun_apply 0).comp hf) _ hq))
    (hcircle : ∀ hc : N.Fits (planeMap (fun x _ => x) circleFun ∘ f) Cuts.circleCuts,
      InvHor C Z ((N.cell _ ((contDiff_planeMap_cupFun_apply 1).comp hf) _ hc).horFace 1))
    (hK : N.Fits (planeMap (fun x _ => x) circleFun ∘ f) Cuts.cupCuts) :
    InvHor C Z (N.cell _ ((contDiff_planeMap_cupFun_apply 1).comp hf) _ hK) := by
  have hs : ContDiff ℝ ∞ (planeMap (fun x _ => x) saddleFun ∘ f) :=
    (contDiff_planeMap_cupFun_apply 0).comp hf
  have hc : ContDiff ℝ ∞ (planeMap (fun x _ => x) circleFun ∘ f) :=
    (contDiff_planeMap_cupFun_apply 1).comp hf
  have hft := h.comp_planeMap hf (contDiff_planeMap_cupFun_apply 0) (fun _ _ => mem_univ _)
    (Cuts.planeFits_saddleTop hI)
  have hfc := h.comp_planeMap hf (contDiff_planeMap_cupFun_apply 1) (fun _ _ => mem_univ _)
    (Cuts.planeFits_circleCuts hI)
  have ec₂ : Cuts.circleCuts.select (SimplexCategory.δ 2) (𝟙 _) = Cuts.cupCuts :=
    Cuts.ext_ends (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, rfl⟩,
      Fin.forall_fin_one.2 rfl⟩) (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, rfl⟩,
        Fin.forall_fin_one.2 rfl⟩)
  have es₀ : Cuts.saddleTop.select (SimplexCategory.δ 0) (𝟙 _) = Cuts.cupCuts :=
    Cuts.ext_ends (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, rfl⟩,
      Fin.forall_fin_one.2 rfl⟩) (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, rfl⟩,
        Fin.forall_fin_one.2 rfl⟩)
  have hψ : ∀ p : Icc (0 : ℝ) 1,
      I.PlaneFits univ univ (fun x _ => x) (cupFun p) (Cuts.lerp Cuts.cupCuts Cuts.cupCuts p) :=
    fun p => (Cuts.lerp_self Cuts.cupCuts p).symm ▸ Cuts.planeFits_cupCuts hI p
  have hS : N.Fits (planeMap (fun x _ => x) saddleFun ∘ f) Cuts.cupCuts := es₀ ▸ hft.select _ _
  have key := invHor_of_triangles hC (N.cell _ hc _ hfc) (N.cell _ hs _ hft)
    (hcircle hfc) (invHor_horFace_saddle hC h hf hI hsaddle hft) (by
      rw [Cell.horFace, Cell.horFace, N.reindex_cell _ hfc, N.reindex_cell _ hft,
        N.cell_congr (hf' := hc) (hfc.select _ _) hK rfl ec₂,
        N.cell_congr (hf' := hs) (hft.select _ _) hS rfl es₀]
      exact (piZero_mk_cell_eq_of_planeMap (S' := fun _ x _ => x) (T' := cupFun) h hf
        contDiff_planeMap_cupFun (fun _ _ => mem_univ _) hψ (hf₀ := hs) (hf₁ := hc) hS hK).symm)
  rwa [Cell.horFace, N.reindex_cell _ hfc,
    N.cell_congr (hf' := hc) (hfc.select _ _) hK rfl ec₂] at key

/-- **The value at an object is invertible when the saddle and the circle over it are**, for
the intervals `[-3, 3]`. -/
theorem invObj_cell_of_saddle_of_circle (hC : IsSymmetricMonoidalComplete C) (h : N.Fits f I)
    (hf : ContDiff ℝ ∞ f) (hI : I.IsSquare)
    (hsaddle : ∀ hq : N.Fits (planeMap (fun x _ => x) saddleFun ∘ f) Cuts.saddleSlab,
      InvVert C Z (N.cell _ ((contDiff_planeMap_cupFun_apply 0).comp hf) _ hq))
    (hcircle : ∀ hc : N.Fits (planeMap (fun x _ => x) circleFun ∘ f) Cuts.circleCuts,
      InvHor C Z ((N.cell _ ((contDiff_planeMap_cupFun_apply 1).comp hf) _ hc).horFace 1)) :
    InvObj C Z (N.cell f hf I h).toObj := by
  have hc : ContDiff ℝ ∞ (planeMap (fun x _ => x) circleFun ∘ f) :=
    (contDiff_planeMap_cupFun_apply 1).comp hf
  have hK : N.Fits (planeMap (fun x _ => x) circleFun ∘ f) Cuts.cupCuts :=
    h.comp_planeMap hf (contDiff_planeMap_cupFun_apply 1) (fun _ _ => mem_univ _)
      (Cuts.planeFits_cupCuts hI 1)
  -- the source of the cup is empty, so its target is invertible
  have ep : Cuts.cupCuts.select (SimplexCategory.δ 0) (𝟙 _) = Cuts.pairCuts :=
    Cuts.ext_ends (Fin.forall_fin_two.2 ⟨Fin.forall_fin_one.2 rfl, Fin.forall_fin_one.2 rfl⟩)
      (Fin.forall_fin_two.2 ⟨Fin.forall_fin_one.2 rfl, Fin.forall_fin_one.2 rfl⟩)
  have hKp : N.Fits (planeMap (fun x _ => x) circleFun ∘ f) Cuts.pairCuts := ep ▸ hK.select _ _
  have hpair : InvObj C Z (N.cell _ hc _ hKp).toObj := by
    have := invObj_horFace_of_invHor hC (invHor_cell_cup hC h hf hI hsaddle hcircle hK) 1 0 (by
      rw [Cell.horFace, N.reindex_cell _ hK]
      refine invObj_cell_of_forall_not_inBox hC N _ _ fun v _ hb => ?_
      have h0 : f v 0 < 1 / 8 := (hb 0).2
      have h1 : -1 / 16 < circleFun (f v 0) (f v 1) := (hb 1).1
      rw [circleFun_apply] at h1
      nlinarith)
    rwa [Cell.horFace, N.reindex_cell _ hK,
      N.cell_congr (hf' := hc) (hK.select _ _) hKp rfl ep] at this
  -- the two points of the target
  let O₀ : Set V := {v | f v 1 < 0}
  let O₁ : Set V := {v | 0 < f v 1}
  have hf1 : Continuous fun v => f v 1 := ((continuous_apply 1).comp hf.continuous :)
  have hO₀ : IsOpen O₀ := isOpen_lt hf1 continuous_const
  have hO₁ : IsOpen O₁ := isOpen_lt continuous_const hf1
  have hR₀ : IsClosed {z : Fin (1 + 1) → ℝ | z 1 ≤ -1 / 4} :=
    isClosed_le (continuous_apply 1) continuous_const
  have hRO₀ : ∀ v ∈ N.carrier, f v ∈ {z : Fin (1 + 1) → ℝ | z 1 ≤ -1 / 4} → v ∈ O₀ :=
    fun v _ (hv : f v 1 ≤ -1 / 4) => show f v 1 < 0 by linarith
  let T' : ℝ → ℝ → ℝ → ℝ := fun p x y => (1 - p) * circleFun x y + p * (y + 1 / 2)
  have hT' : ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ =>
      planeMap (fun x _ => x) (T' z.2) z.1 := by
    have h1 : ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ => z.1 1 :=
      (contDiff_apply ℝ ℝ (1 : Fin (1 + 1))).comp contDiff_fst
    refine contDiff_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · show ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ => z.1 0
      exact (contDiff_apply ℝ ℝ (0 : Fin (1 + 1))).comp contDiff_fst
    show ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ =>
      (1 - z.2) * circleFun (z.1 0) (z.1 1) + z.2 * (z.1 1 + 1 / 2)
    exact ((contDiff_const.sub contDiff_snd).mul
      ((contDiff_pi.1 (contDiff_planeMap_cupFun_apply 1) 1).comp contDiff_fst)).add
      (contDiff_snd.mul (h1.add contDiff_const))
  have hT'p : ∀ p : ℝ, ContDiff ℝ ∞ (planeMap (fun x _ => x) (T' p)) := fun p =>
    hT'.comp (contDiff_id.prodMk contDiff_const)
  have hlow : ∀ p : Icc (0 : ℝ) 1, I.PlaneFits {z | z 1 < 0} {z | z 1 ≤ -1 / 4} (fun x _ => x)
      (T' p) (Cuts.lerp Cuts.pairCuts Cuts.pairCuts p) :=
    fun p => (Cuts.lerp_self Cuts.pairCuts p).symm ▸ Cuts.planeFits_pairCuts_lower hI p
  have hfit₀ : ∀ p : Icc (0 : ℝ) 1,
      (N.restrict O₀ hO₀).Fits (planeMap (fun x _ => x) (T' p) ∘ f) Cuts.pairCuts := fun p =>
    h.restrict_comp_planeMap hf (hT'p p) hO₀ hR₀ hRO₀ (fun v _ hv => hv)
      (Cuts.planeFits_pairCuts_lower hI p)
  have e0' : planeMap (fun x _ => x) circleFun ∘ f = planeMap (fun x _ => x) (T' 0) ∘ f :=
    funext fun v => funext fun i => by fin_cases i <;> simp [T', planeMap]
  have hneg : (N.restrict O₀ hO₀).Fits (planeMap (fun x _ => x) circleFun ∘ f) Cuts.pairCuts :=
    e0' ▸ hfit₀ 0
  have hpos : (N.restrict O₁ hO₁).Fits (planeMap (fun x _ => x) circleFun ∘ f) Cuts.pairCuts :=
    h.restrict_comp_planeMap hf (contDiff_planeMap_cupFun_apply 1) hO₁
      (isClosed_le continuous_const (continuous_apply 1))
      (fun v _ (hv : 1 / 4 ≤ f v 1) => show 0 < f v 1 by linarith) (fun v _ hv => hv)
      (Cuts.planeFits_pairCuts_upper hI)
  obtain ⟨q, hq0, hqn, -⟩ := N.exists_pair_cell hc hKp hO₀ hO₁
    (Set.disjoint_left.2 fun v (h0 : f v 1 < 0) (h1 : 0 < f v 1) => absurd h1 h0.not_gt)
    hneg hpos fun v _ hb => by
      rcases lt_trichotomy (f v 1) 0 with hlt | heq | hgt
      · exact Or.inl hlt
      · have h0 : 7 / 8 < f v 0 ∧ f v 0 < 9 / 8 := hb 0
        have h1 : circleFun (f v 0) (f v 1) < 1 / 16 := (hb 1).2
        rw [circleFun_apply, heq] at h1
        nlinarith
      · exact Or.inr hgt
  have hhalf : InvObj C Z ((N.restrict O₀ hO₀).cell _ hc _ hneg).toObj := by
    rw [← hqn]
    exact invObj_segalMorphism_of_fold hC q (by rw [hq0]; exact hpair) 0
  -- the lower point is the object
  let Jo : Cuts 0 0 := Cuts.mk (IntSimplex.const 0 0 (7 / 8) (9 / 8) (by norm_num))
    (IntSimplex.const 0 0 (-9 / 16) (-7 / 16) (by norm_num))
  obtain ⟨hfo, eo⟩ := exists_cell_narrow h hf Jo
    (Fin.forall_fin_two.2 ⟨fun j => (hI _ _).1.trans_le (show (-3 : ℝ) ≤ 7 / 8 by norm_num),
      fun j => (hI _ _).1.trans_le (show (-3 : ℝ) ≤ -9 / 16 by norm_num)⟩)
    (Fin.forall_fin_two.2 ⟨fun j => (show (9 / 8 : ℝ) ≤ 3 by norm_num).trans_eq (hI _ _).2.symm,
      fun j => (show (-7 / 16 : ℝ) ≤ 3 by norm_num).trans_eq (hI _ _).2.symm⟩)
  obtain ⟨hfg, eg⟩ := N.piZero_mk_cell_eq_of_affine hf (I := Jo) (J := Cuts.pairCuts)
    ![1, 1] ![0, 1 / 2] (Fin.forall_fin_two.2 ⟨one_pos, one_pos⟩)
    (Fin.forall_fin_two.2 ⟨fun _ => show (7 / 8 : ℝ) = 1 * (7 / 8) + 0 by norm_num,
      fun _ => show (-1 / 16 : ℝ) = 1 * (-9 / 16) + 1 / 2 by norm_num⟩)
    (Fin.forall_fin_two.2 ⟨fun _ => show (9 / 8 : ℝ) = 1 * (9 / 8) + 0 by norm_num,
      fun _ => show (1 / 16 : ℝ) = 1 * (-7 / 16) + 1 / 2 by norm_num⟩)
    (g := planeMap (fun x _ => x) (T' 1) ∘ f) ((hT'p 1).comp hf)
    (fun v => Fin.forall_fin_two.2 ⟨by simp [planeMap], by simp [planeMap, T']⟩) hfo
  have hbox : ∀ v ∈ N.carrier,
      Cuts.pairCuts.InBox ((planeMap (fun x _ => x) (T' 1) ∘ f) v) → v ∈ O₀ :=
    fun v _ hb => by
      have h1 : (1 - (1 : ℝ)) * circleFun (f v 0) (f v 1) + 1 * (f v 1 + 1 / 2) < 1 / 16 :=
        (hb 1).2
      show f v 1 < 0
      linarith
  refine (invObj_toObj_congr hC (valueClass_congr C Z ?_)).2 hhalf
  refine (eo.trans (eg.trans (congrArg Cell.cls
    (N.cell_restrict _ hO₀ hfg (hfit₀ 1) hbox)).symm)).trans ?_
  exact ((congrArg Cell.cls ((N.restrict O₀ hO₀).cell_congr hneg (hfit₀ 0) e0' rfl)).trans
    (piZero_mk_cell_restrict_eq_of_planeMap (S' := fun _ x _ => x) h hf hT' hO₀ hR₀ hRO₀
      (fun v _ hv => hv) hlow (hf₀ := (hT'p 0).comp hf) (hf₁ := (hT'p 1).comp hf)
      (hfit₀ 0) (hfit₀ 1))).symm

/-- **Objects are invertible when all 2-morphisms are.** -/
theorem invObj_cell_of_invVert (hC : IsSymmetricMonoidalComplete C)
    (hvert : ∀ q : Cell (PBordStrGamma F E n (1 + 1)) 1 1 1, InvVert C Z q)
    (N : StructuredSubset F E n V) {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f)
    {I : Cuts 0 0} (h : N.Fits f I) : InvObj C Z (N.cell f hf I h).toObj := by
  have hw : ∀ i, 0 < I.right i 0 - I.left i 0 := fun i => sub_pos.2 ((I i).lt 0 _)
  let α : Fin (1 + 1) → ℝ := fun i => 6 / (I.right i 0 - I.left i 0)
  let β : Fin (1 + 1) → ℝ := fun i => -3 - α i * I.left i 0
  let J : Cuts 0 0 := Cuts.mk (IntSimplex.const 0 0 (-3) 3 (by norm_num))
    (IntSimplex.const 0 0 (-3) 3 (by norm_num))
  have hJl : ∀ i j, J.left i j = -3 := Fin.forall_fin_two.2 ⟨fun _ => rfl, fun _ => rfl⟩
  have hJr : ∀ i j, J.right i j = 3 := Fin.forall_fin_two.2 ⟨fun _ => rfl, fun _ => rfl⟩
  have one : ∀ i (j : Fin ((index 0 0 i).len + 1)), j = 0 :=
    Fin.forall_fin_two.2 ⟨fun j => Subsingleton.elim (α := Fin 1) _ _,
      fun j => Subsingleton.elim (α := Fin 1) _ _⟩
  have hg : ContDiff ℝ ∞ fun v i => α i * f v i + β i :=
    contDiff_pi.2 fun i => (contDiff_const.mul (contDiff_pi.1 hf i)).add contDiff_const
  obtain ⟨h', e⟩ := N.piZero_mk_cell_eq_of_affine hf (I := I) (J := J) α β
    (fun i => div_pos (by norm_num) (hw i))
    (fun i j => by rw [hJl, one i j]; ring)
    (fun i j => by
      rw [hJr, one i j]
      have := (hw i).ne'
      simp only [α, β]
      field_simp
      ring)
    (g := fun v i => α i * f v i + β i) hg
    (fun _ _ => rfl) h
  exact (invObj_toObj_congr hC (valueClass_congr C Z e)).2
    (invObj_cell_of_saddle_of_circle hC h' hg (fun i j => ⟨hJl i j, hJr i j⟩) (fun _ => hvert _)
      (invHor_horFace_circle hC hvert hg))

end StructuredSubset

end HigherBord
