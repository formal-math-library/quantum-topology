import Canon.Lemmas.Braid.Homological.TorusDetect

/-!
# The ordered pair under a point of the Lawrence–Krammer cover

A point `(c, u, v)` of the cover `Braid.LKCover P` singles out an order of the two points of the
configuration `c = {x, y}`: the number `exp (v / 2)` is a square root of `(x - y) ^ 2`, hence the
difference of the two points in one of their two orders.  The covering transformation `t`, which
adds `2 π i` to `v`, reverses this order.  So for a torus in the cover above the configurations
`{X s, Y t}` of two closed curves, the directions from two marked points to the first and to the
second point of the ordered pair tell the torus from its image under `t`.

## Main definitions and results

* `Braid.LKCover.firstPt`, `Braid.LKCover.secondPt`: the two points of the configuration under a
  point of the cover, in the order that the point of the cover singles out.
* `Braid.LKCover.firstPt_deck_t`, `Braid.LKCover.secondPt_deck_t`: the covering transformation
  `t` exchanges them.
* `Braid.exists_homologyTwo_map_deck_ne_of_pairTorus`: if a torus in the cover lies above the
  configurations `{X s, Y t}`, with `Y t` the first point, and
  `turns Y b₁ * turns X b₂ + turns X b₁ * turns Y b₂` is not zero for two marked points `b₁`, `b₂`,
  then the covering transformation `t` moves a class of the second singular homology of the
  cover.
-/

open CategoryTheory

namespace Braid

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The sum of the two points of a configuration. -/
noncomputable def PairConfig.pairSum : PairConfig P → ℂ :=
  Quotient.lift (fun w : orderedConfig P => (w.1.1 : ℂ) + (w.1.2 : ℂ))
    (by
      rintro a b (hab | hab)
      · simp only [hab]
      · simp only [hab, Prod.fst_swap, Prod.snd_swap, add_comm])

theorem PairConfig.continuous_pairSum : Continuous (PairConfig.pairSum P) := by
  unfold PairConfig.pairSum
  refine Continuous.quotient_lift ?_ _
  fun_prop

namespace LKCover

/-- The first point of the ordered pair under a point `(c, u, v)` of the cover: the point `x`
of the configuration `c = {x, y}` with `x - y = exp (v / 2)`. -/
noncomputable def firstPt (e : LKCover P) : ℂ :=
  (PairConfig.pairSum P e.1.1 + Complex.exp (e.1.2.2 / 2)) / 2

/-- The second point of the ordered pair under a point `(c, u, v)` of the cover: the point `y`
of the configuration `c = {x, y}` with `x - y = exp (v / 2)`. -/
noncomputable def secondPt (e : LKCover P) : ℂ :=
  (PairConfig.pairSum P e.1.1 - Complex.exp (e.1.2.2 / 2)) / 2

theorem continuous_firstPt : Continuous (firstPt P) := by
  have h : Continuous fun e : LKCover P => e.1 := continuous_subtype_val
  exact (((PairConfig.continuous_pairSum P).comp (continuous_fst.comp h)).add
    (Complex.continuous_exp.comp
      ((continuous_snd.comp (continuous_snd.comp h)).div_const 2))).div_const 2

theorem continuous_secondPt : Continuous (secondPt P) := by
  have h : Continuous fun e : LKCover P => e.1 := continuous_subtype_val
  exact (((PairConfig.continuous_pairSum P).comp (continuous_fst.comp h)).sub
    (Complex.continuous_exp.comp
      ((continuous_snd.comp (continuous_snd.comp h)).div_const 2))).div_const 2

/-- The two points singled out by a point of the cover are the two points of the configuration
under it, in one of the two orders. -/
theorem exists_firstPt_secondPt (e : LKCover P) :
    ∃ w : orderedConfig P, firstPt P e = w.1.1 ∧ secondPt P e = w.1.2 := by
  obtain ⟨⟨c, u, v⟩, h1, h2⟩ := e
  induction c using Quotient.inductionOn with
  | _ w =>
    have h2' : Complex.exp v = ((w.1.1 : ℂ) - (w.1.2 : ℂ)) ^ 2 := h2
    have h3 : Complex.exp (v / 2) ^ 2 = ((w.1.1 : ℂ) - (w.1.2 : ℂ)) ^ 2 := by
      rw [← h2', ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h | h
    · refine ⟨w, ?_, ?_⟩
      · show ((w.1.1 : ℂ) + (w.1.2 : ℂ) + Complex.exp (v / 2)) / 2 = w.1.1
        rw [h]
        ring
      · show ((w.1.1 : ℂ) + (w.1.2 : ℂ) - Complex.exp (v / 2)) / 2 = w.1.2
        rw [h]
        ring
    · refine ⟨⟨(w.1.2, w.1.1), w.2.2.1, w.2.1, fun h' => w.2.2.2 h'.symm⟩, ?_, ?_⟩
      · show ((w.1.1 : ℂ) + (w.1.2 : ℂ) + Complex.exp (v / 2)) / 2 = w.1.2
        rw [h]
        ring
      · show ((w.1.1 : ℂ) + (w.1.2 : ℂ) - Complex.exp (v / 2)) / 2 = w.1.1
        rw [h]
        ring

theorem firstPt_not_mem (e : LKCover P) : firstPt P e ∉ punctures P := by
  obtain ⟨w, h, -⟩ := exists_firstPt_secondPt P e
  rw [h]
  exact w.2.1

theorem secondPt_not_mem (e : LKCover P) : secondPt P e ∉ punctures P := by
  obtain ⟨w, -, h⟩ := exists_firstPt_secondPt P e
  rw [h]
  exact w.2.2.1

/-- The covering transformation `t` exchanges the two points of the ordered pair. -/
theorem firstPt_deck_t (e : LKCover P) :
    firstPt P (deck P (Multiplicative.ofAdd (0, 1)) e) = secondPt P e := by
  show (PairConfig.pairSum P e.1.1 +
      Complex.exp ((e.1.2.2 + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) / 2)) / 2 =
    (PairConfig.pairSum P e.1.1 - Complex.exp (e.1.2.2 / 2)) / 2
  have h : (e.1.2.2 + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) / 2 =
      e.1.2.2 / 2 + Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

theorem secondPt_deck_t (e : LKCover P) :
    secondPt P (deck P (Multiplicative.ofAdd (0, 1)) e) = firstPt P e := by
  show (PairConfig.pairSum P e.1.1 -
      Complex.exp ((e.1.2.2 + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) / 2)) / 2 =
    (PairConfig.pairSum P e.1.1 + Complex.exp (e.1.2.2 / 2)) / 2
  have h : (e.1.2.2 + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) / 2 =
      e.1.2.2 / 2 + Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- The direction from the marked point `b` to the first point of the ordered pair, as a map
from the cover to the circle. -/
noncomputable def firstDir {b : ℂ} (hb : b ∈ punctures P) : C(LKCover P, Circle) where
  toFun e := Circle.direction (firstPt P e - b)
    (sub_ne_zero.2 fun h => firstPt_not_mem P e (h ▸ hb))
  continuous_toFun := Circle.continuous_direction ((continuous_firstPt P).sub continuous_const) _

/-- The direction from the marked point `b` to the second point of the ordered pair, as a map
from the cover to the circle. -/
noncomputable def secondDir {b : ℂ} (hb : b ∈ punctures P) : C(LKCover P, Circle) where
  toFun e := Circle.direction (secondPt P e - b)
    (sub_ne_zero.2 fun h => secondPt_not_mem P e (h ▸ hb))
  continuous_toFun := Circle.continuous_direction ((continuous_secondPt P).sub continuous_const) _

end LKCover

variable {P}

/-- **A class of the second homology that the covering transformation `t` moves.**  Let `τ` be
a torus in the cover such that the ordered pair under `τ (s, t)` is `(Y t, X s)`, for two
closed curves `X` and `Y` in the disc, and let `b₁`, `b₂` be marked points.  If the integer
`turns Y b₁ * turns X b₂ + turns X b₁ * turns Y b₂` is not zero, then the covering
transformation `t` moves a class of the second singular homology of the cover. -/
theorem exists_homologyTwo_map_deck_ne_of_pairTorus (τ : C(Circle × Circle, LKCover P))
    {X Y : Circle → ℂ} (hX : Continuous X) (hY : Continuous Y)
    (hXP : ∀ s, X s ∉ punctures P) (hYP : ∀ t, Y t ∉ punctures P)
    (hfirst : ∀ s t, LKCover.firstPt P (τ (s, t)) = Y t)
    (hsecond : ∀ s t, LKCover.secondPt P (τ (s, t)) = X s)
    {b₁ b₂ : ℂ} (hb₁ : b₁ ∈ punctures P) (hb₂ : b₂ ∈ punctures P)
    (hdeg : Circle.turns hY (ne_of_mem_punctures hYP hb₁) *
        Circle.turns hX (ne_of_mem_punctures hXP hb₂) +
      Circle.turns hX (ne_of_mem_punctures hXP hb₁) *
        Circle.turns hY (ne_of_mem_punctures hYP hb₂) ≠ 0) :
    ∃ v : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (LKCover P)),
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ((LKCover.deck P (Multiplicative.ofAdd (0, 1)) : LKCover P ≃ₜ LKCover P) :
          C(LKCover P, LKCover P)))).hom v ≠ v := by
  refine AlgebraicTopology.exists_homologyTwo_map_ne_of_torus _ τ (LKCover.firstDir P hb₁)
    (LKCover.secondDir P hb₂)
    (ContinuousMap.const Circle 1)
    ⟨fun t => Circle.direction (Y t - b₁) (sub_ne_zero.2 (ne_of_mem_punctures hYP hb₁ t)),
      Circle.continuous_direction (hY.sub continuous_const) _⟩
    ⟨fun s => Circle.direction (X s - b₂) (sub_ne_zero.2 (ne_of_mem_punctures hXP hb₂ s)),
      Circle.continuous_direction (hX.sub continuous_const) _⟩
    (ContinuousMap.const Circle 1)
    ⟨fun s => Circle.direction (X s - b₁) (sub_ne_zero.2 (ne_of_mem_punctures hXP hb₁ s)),
      Circle.continuous_direction (hX.sub continuous_const) _⟩
    (ContinuousMap.const Circle 1)
    (ContinuousMap.const Circle 1)
    ⟨fun t => Circle.direction (Y t - b₂) (sub_ne_zero.2 (ne_of_mem_punctures hYP hb₂ t)),
      Circle.continuous_direction (hY.sub continuous_const) _⟩
    (fun s t => ?_) (fun s t => ?_) (fun s t => ?_) (fun s t => ?_) ?_
  · rw [ContinuousMap.const_apply, one_mul]
    exact Circle.direction_eq_direction (z := LKCover.firstPt P (τ (s, t)) - b₁)
      (w := Y t - b₁) (by rw [hfirst])
      (sub_ne_zero.2 fun h => LKCover.firstPt_not_mem P _ (h ▸ hb₁))
      (sub_ne_zero.2 (ne_of_mem_punctures hYP hb₁ t))
  · rw [ContinuousMap.const_apply, mul_one]
    exact Circle.direction_eq_direction (z := LKCover.secondPt P (τ (s, t)) - b₂)
      (w := X s - b₂) (by rw [hsecond])
      (sub_ne_zero.2 fun h => LKCover.secondPt_not_mem P _ (h ▸ hb₂))
      (sub_ne_zero.2 (ne_of_mem_punctures hXP hb₂ s))
  · rw [ContinuousMap.const_apply, mul_one]
    exact Circle.direction_eq_direction
      (z := LKCover.firstPt P (LKCover.deck P (Multiplicative.ofAdd (0, 1)) (τ (s, t))) - b₁)
      (w := X s - b₁) (by rw [LKCover.firstPt_deck_t, hsecond])
      (sub_ne_zero.2 fun h => LKCover.firstPt_not_mem P _ (h ▸ hb₁))
      (sub_ne_zero.2 (ne_of_mem_punctures hXP hb₁ s))
  · rw [ContinuousMap.const_apply, one_mul]
    exact Circle.direction_eq_direction
      (z := LKCover.secondPt P (LKCover.deck P (Multiplicative.ofAdd (0, 1)) (τ (s, t))) - b₂)
      (w := Y t - b₂) (by rw [LKCover.secondPt_deck_t, hfirst])
      (sub_ne_zero.2 fun h => LKCover.secondPt_not_mem P _ (h ▸ hb₂))
      (sub_ne_zero.2 (ne_of_mem_punctures hYP hb₂ t))
  · rw [Circle.degree_const, zero_mul, zero_sub, sub_zero]
    intro h
    apply hdeg
    unfold Circle.turns
    linear_combination -h

end Braid
