/-
Segments between the branch points of a curve of genus two.
-/
import Canon.Lemmas.BorderedFloer.GenusTwo.Slit

/-!
# Segments between branch points

The branch points other than zero lie on a circle through zero, in clockwise order.  On the closed
disc in this circle the factors of the polynomial have square roots, so that circles of the surface
lie over its chords.

## Main definitions

* `BorderedFloer.GenusTwo.tip`: the branch points.
* `BorderedFloer.GenusTwo.chordLine`: an equation of the line through two of them.

## Main results

* `BorderedFloer.GenusTwo.isSlit_ray`, `BorderedFloer.GenusTwo.isSlit_chord`: the chords.
-/

open Set Filter FloerAnalysis.Diag.Hyperelliptic Complex
open scoped Topology

noncomputable section

namespace BorderedFloer.GenusTwo

/-- The marks increase. -/
theorem strictMono_mark : StrictMono mark := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := mark_eq
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i
  · show mark 0 < mark 1
    rw [h0, h1]; norm_num
  · show mark 1 < mark 2
    rw [h1, h2]; norm_num
  · show mark 2 < mark 3
    rw [h2, h3]; norm_num
  · show mark 3 < mark 4
    rw [h3, h4]; norm_num

theorem mark_nonneg (j : Fin 5) : 0 ≤ mark j :=
  mark_eq.1.symm.le.trans (strictMono_mark.monotone (Fin.zero_le j))

theorem pole_im (j : Fin 5) : (pole j).im = -1 := by simp [pole]

theorem pole_re (j : Fin 5) : (pole j).re = mark j := by simp [pole]

theorem pole_ne_zero (j : Fin 5) : pole j ≠ 0 := fun h => by
  have := pole_im j
  rw [h, zero_im] at this
  norm_num at this

/-- The branch points other than zero. -/
def tip (j : Fin 5) : ℂ := (pole j)⁻¹

theorem pole_mul_tip (j : Fin 5) : pole j * tip j = 1 := mul_inv_cancel₀ (pole_ne_zero j)

theorem tip_ne_zero (j : Fin 5) : tip j ≠ 0 := inv_ne_zero (pole_ne_zero j)

theorem tip_re_im (j : Fin 5) : (tip j).re = mark j / (1 + mark j ^ 2) ∧
    (tip j).im = 1 / (1 + mark j ^ 2) := by
  have h : normSq (pole j) = 1 + mark j ^ 2 := by
    rw [normSq_apply, pole_re, pole_im]
    ring
  rw [tip, inv_re, inv_im, h, pole_re, pole_im, neg_neg]
  exact ⟨rfl, rfl⟩

/-- Points on the ray through a branch point are not other branch points. -/
theorem real_mul_tip_ne {j l : Fin 5} (h : l ≠ j) (r : ℝ) : (r : ℂ) * tip j ≠ tip l := fun e => by
  have e' : (r : ℂ) * pole l = pole j := by
    linear_combination (pole j * pole l) * e - r * pole l * pole_mul_tip j +
      pole j * pole_mul_tip l
  have him := congrArg im e'
  have hre := congrArg re e'
  rw [im_ofReal_mul, pole_im, pole_im] at him
  rw [re_ofReal_mul, pole_re, pole_re, show r = 1 by linarith, one_mul] at hre
  exact h (strictMono_mark.injective hre)

/-- The closed disc whose boundary contains the branch points. -/
def disc : Set ℂ := Metric.closedBall (I / 2) (1 / 2)

theorem norm_sub_sq (v : ℂ) : ‖v - I / 2‖ ^ 2 = normSq v - v.im + (1 / 2) ^ 2 := by
  rw [Complex.sq_norm, normSq_apply, normSq_apply]
  simp
  ring

theorem mem_disc_iff {v : ℂ} : v ∈ disc ↔ normSq v ≤ v.im := by
  rw [disc, mem_closedBall_iff_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_sub_sq]
  constructor <;> intro h <;> linarith

theorem mem_ball_iff {v : ℂ} : v ∈ Metric.ball (I / 2) (1 / 2 : ℝ) ↔ normSq v < v.im := by
  rw [mem_ball_iff_norm, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num), norm_sub_sq]
  constructor <;> intro h <;> linarith

theorem convex_disc : Convex ℝ disc := convex_closedBall _ _

theorem zero_mem_disc : (0 : ℂ) ∈ disc := mem_disc_iff.2 (by simp)

theorem normSq_tip (j : Fin 5) : normSq (tip j) = (tip j).im := by
  obtain ⟨h1, h2⟩ := tip_re_im j
  have h0 : (0 : ℝ) < 1 + mark j ^ 2 := by positivity
  rw [normSq_apply, h1, h2]
  field_simp
  ring

theorem tip_mem_disc (j : Fin 5) : tip j ∈ disc := mem_disc_iff.2 (normSq_tip j).le

/-- On the disc the factors of the polynomial avoid the negative axis. -/
theorem one_sub_mem_slitPlane {v : ℂ} (hv : v ∈ disc) {j : Fin 5} (hj : v ≠ tip j) :
    1 - pole j * v ∈ slitPlane := by
  rw [mem_disc_iff, normSq_apply] at hv
  refine mem_slitPlane_iff.2 (or_iff_not_imp_right.2 fun him => ?_)
  rw [not_not] at him
  simp only [sub_im, one_im, mul_im, pole_re, pole_im, sub_re, one_re, mul_re] at him ⊢
  have hx : v.re = mark j * v.im := by linarith
  have hy : (1 + mark j ^ 2) * v.im * v.im ≤ 1 * v.im := by
    rw [hx] at hv
    linarith
  have h0 : (0 : ℝ) < 1 + mark j ^ 2 := by positivity
  rcases eq_or_ne v.im 0 with hi | hi
  · rw [hx, hi]
    norm_num
  · have hpos : 0 < v.im := lt_of_le_of_ne
      (by nlinarith [mul_self_nonneg v.re, mul_self_nonneg v.im]) hi.symm
    have hle := le_of_mul_le_mul_right hy hpos
    refine lt_of_le_of_ne (by rw [hx]; linarith) fun e => hj ?_
    obtain ⟨h1, h2⟩ := tip_re_im j
    have him : v.im = 1 / (1 + mark j ^ 2) := by
      rw [eq_div_iff h0.ne']
      rw [hx] at e
      linarith
    refine Complex.ext ?_ (him.trans h2.symm)
    rw [h1, hx, him, mul_one_div]

/-- The disc without zero avoids the negative axis. -/
theorem mem_slitPlane_of_mem_disc {v : ℂ} (hv : v ∈ disc) (h0 : v ≠ 0) : v ∈ slitPlane := by
  rw [mem_disc_iff] at hv
  exact mem_slitPlane_iff.2 (Or.inr (((normSq_pos.2 h0).trans_le hv).ne'))

/-- The line through two branch points. -/
def chordLine (a b : Fin 5) (v : ℂ) : ℝ :=
  1 - ((mark a + mark b) * v.re + (1 - mark a * mark b) * v.im)

theorem chordLine_tip (a b l : Fin 5) :
    chordLine a b (tip l) = (mark l - mark a) * (mark l - mark b) / (1 + mark l ^ 2) := by
  obtain ⟨h1, h2⟩ := tip_re_im l
  have h0 : (0 : ℝ) < 1 + mark l ^ 2 := by positivity
  rw [chordLine, h1, h2]
  field_simp
  ring

theorem chordLine_combo (a b : Fin 5) {r s : ℝ} (h : r + s = 1) (u w : ℂ) :
    chordLine a b (r * u + s * w) = r * chordLine a b u + s * chordLine a b w := by
  simp only [chordLine, add_re, add_im, re_ofReal_mul, im_ofReal_mul]
  linear_combination -h

/-- Near a point that avoids some branch points the square roots of their factors are holomorphic
and do not vanish. -/
theorem eventually_factors {s : Finset (Fin 5)} {v₀ : ℂ}
    (h : ∀ l ∈ s, 1 - pole l * v₀ ∈ slitPlane) : ∀ᶠ v in 𝓝 v₀,
      DifferentiableAt ℂ (fun v => ∏ l ∈ s, csqrt (1 - pole l * v)) v ∧
        ∏ l ∈ s, csqrt (1 - pole l * v) ≠ 0 := by
  have hs : ∀ᶠ v in 𝓝 v₀, ∀ l ∈ s, 1 - pole l * v ∈ slitPlane :=
    (Finset.eventually_all s).2 fun l hl =>
      (by fun_prop : ContinuousAt (fun v => 1 - pole l * v) v₀).tendsto.eventually
        (isOpen_slitPlane.eventually_mem (h l hl))
  filter_upwards [hs] with v hv
  refine ⟨DifferentiableAt.fun_finsetProd fun l hl => ?_, Finset.prod_ne_zero_iff.2 fun l hl h0 =>
    slitPlane_ne_zero (hv l hl) (csqrt_eq_zero_iff.1 h0)⟩
  exact DifferentiableAt.comp v (differentiableAt_csqrt (hv l hl)) (by fun_prop)

/-- The square root of the other factors along the segment from zero. -/
def rayRoot (j : Fin 5) (v : ℂ) : ℂ :=
  8 / 13 * (csqrt (tip j) / 2) * ∏ l ∈ Finset.univ.erase j, csqrt (1 - pole l * v)

theorem prod_csqrt_sq (s : Finset (Fin 5)) (v : ℂ) :
    (∏ l ∈ s, csqrt (1 - pole l * v)) ^ 2 = ∏ l ∈ s, (1 - pole l * v) := by
  simp only [← Finset.prod_pow, csqrt_sq]

/-- **The segments from zero** to the other branch points. -/
theorem isSlit_ray (j : Fin 5) : IsSlit (tip j / 2) (-(tip j / 2)) (rayRoot j) where
  ne_zero := neg_ne_zero.2 (div_ne_zero (tip_ne_zero j) two_ne_zero)
  eventually x hx := by
    have hv : tip j / 2 + -(tip j / 2) * x = ((1 - x) / 2 : ℝ) * tip j := by
      push_cast
      ring
    have hd : ((1 - x) / 2 : ℝ) * tip j ∈ disc := by
      have := convex_disc zero_mem_disc (tip_mem_disc j) (a := (1 + x) / 2) (b := (1 - x) / 2)
        (by linarith [hx.1]) (by linarith [hx.2]) (by ring)
      rwa [smul_zero, zero_add, real_smul] at this
    rw [hv]
    filter_upwards [eventually_factors (s := Finset.univ.erase j) fun l hl =>
      one_sub_mem_slitPlane hd (real_mul_tip_ne (Finset.ne_of_mem_erase hl) _)] with v hv
    exact ⟨hv.1.const_mul _, mul_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero
      (csqrt_eq_zero_iff.not.2 (tip_ne_zero j)) two_ne_zero)) hv.2⟩
  sq C := by
    rw [rayRoot, mul_pow, prod_csqrt_sq, mul_pow, div_pow (csqrt _), csqrt_sq, poly,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    linear_combination ((8 / 13) ^ 2 * tip j / 4 * (1 - C) ^ 2 *
      ∏ l ∈ Finset.univ.erase j, (1 - pole l * (tip j / 2 + -(tip j / 2) * C))) * pole_mul_tip j

/-- The square root of the other factors along a chord. -/
def chordRoot (a b : Fin 5) (v : ℂ) : ℂ :=
  8 / 13 * csqrt (-(pole a * pole b * ((tip a - tip b) / 2) ^ 2)) *
    (csqrt v * ∏ l ∈ (Finset.univ.erase a).erase b, csqrt (1 - pole l * v))

/-- **The segments between the other branch points.** -/
theorem isSlit_chord {a b : Fin 5} (hab : a ≠ b) :
    IsSlit ((tip a + tip b) / 2) ((tip a - tip b) / 2) (chordRoot a b) where
  ne_zero := div_ne_zero (sub_ne_zero.2 fun e => real_mul_tip_ne hab 1
    (by rw [ofReal_one, one_mul, e])) two_ne_zero
  eventually x hx := by
    have hv : (tip a + tip b) / 2 + (tip a - tip b) / 2 * x =
        ((1 + x) / 2 : ℝ) * tip a + ((1 - x) / 2 : ℝ) * tip b := by
      push_cast
      ring
    have hd : ((1 + x) / 2 : ℝ) * tip a + ((1 - x) / 2 : ℝ) * tip b ∈ disc := by
      have := convex_disc (tip_mem_disc a) (tip_mem_disc b) (a := (1 + x) / 2) (b := (1 - x) / 2)
        (by linarith [hx.1]) (by linarith [hx.2]) (by ring)
      rwa [real_smul, real_smul] at this
    have hline : chordLine a b (((1 + x) / 2 : ℝ) * tip a + ((1 - x) / 2 : ℝ) * tip b) = 0 := by
      rw [chordLine_combo a b (by ring), chordLine_tip, chordLine_tip]
      ring
    rw [hv]
    set v₀ := ((1 + x) / 2 : ℝ) * tip a + ((1 - x) / 2 : ℝ) * tip b
    have h0 : v₀ ≠ 0 := fun e => by
      rw [e, chordLine] at hline
      norm_num at hline
    have hl : ∀ l ∈ (Finset.univ.erase a).erase b, 1 - pole l * v₀ ∈ slitPlane := fun l hl =>
      one_sub_mem_slitPlane hd fun e => by
        rw [e, chordLine_tip] at hline
        have hla := (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1
        have hlb := (Finset.mem_erase.1 hl).1
        exact div_ne_zero (mul_ne_zero (sub_ne_zero.2 (strictMono_mark.injective.ne hla))
          (sub_ne_zero.2 (strictMono_mark.injective.ne hlb))) (by positivity) hline
    filter_upwards [eventually_factors hl,
      isOpen_slitPlane.eventually_mem (mem_slitPlane_of_mem_disc hd h0)] with v hv hv'
    refine ⟨((differentiableAt_csqrt hv').mul hv.1).const_mul _, mul_ne_zero (mul_ne_zero
      (by norm_num) (csqrt_eq_zero_iff.not.2 (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero
        (pole_ne_zero a) (pole_ne_zero b)) (pow_ne_zero 2 ?_))))) (mul_ne_zero
          (csqrt_eq_zero_iff.not.2 (slitPlane_ne_zero hv')) hv.2)⟩
    exact div_ne_zero (sub_ne_zero.2 fun e => real_mul_tip_ne hab 1
      (by rw [ofReal_one, one_mul, e])) two_ne_zero
  sq C := by
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩
    rw [chordRoot, mul_pow, mul_pow, mul_pow, prod_csqrt_sq, csqrt_sq, csqrt_sq, poly,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ _ hb]
    set v := (tip a + tip b) / 2 + (tip a - tip b) / 2 * C
    set P := ∏ l ∈ (Finset.univ.erase a).erase b, (1 - pole l * v)
    have e : -((tip a - tip b) / 2) ^ 2 * (1 - C ^ 2) = (tip a - v) * (tip b - v) := by
      simp only [v]
      ring
    linear_combination ((8 / 13) ^ 2 * v * P * pole a * pole b) * e +
      ((8 / 13) ^ 2 * v * P * (pole b * (tip b - v))) * pole_mul_tip a +
      ((8 / 13) ^ 2 * v * P * (1 - pole a * v)) * pole_mul_tip b

end BorderedFloer.GenusTwo

end
