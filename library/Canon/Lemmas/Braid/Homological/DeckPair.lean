import Canon.Lemmas.Braid.Homological.HalfTwistPair

/-!
# The covering transformations of one moving point and two punctures

For two punctures `±1/3` and one moving point, `z + √(z² - 1/9)` is a function without zeros on
the cover by logarithms.  A covering transformation by one turn about the punctures turns it into
its inverse up to a constant, and along a figure eight around the punctures it turns an odd number
of times.  So that transformation moves a class of degree one.

## Main results

* `Braid.exists_homology_one_deck_ne`
-/

open CategoryTheory Set Metric
open scoped Real

namespace Braid

open Config UnorderedConfigurationSpace

variable {P : Finset (ball (0 : ℂ) 1)}
  (hP : ∀ w : ℂ, w ∈ punctures P ↔ w = ((-1 / 3 : ℝ) : ℂ) ∨ w = ((1 / 3 : ℝ) : ℂ))

include hP

/-- The product of the differences with the punctures `±1/3`. -/
theorem punctureProd_pair (w : Tuples P 1) :
    funs 0 (mk w) = (point w 0 - ((-1 / 3 : ℝ) : ℂ)) * (point w 0 - ((1 / 3 : ℝ) : ℂ)) := by
  let A : ball (0 : ℂ) 1 := ⟨((-1 / 3 : ℝ) : ℂ), by
    rw [mem_ball_zero_iff, Complex.norm_real]; norm_num⟩
  let B : ball (0 : ℂ) 1 := ⟨((1 / 3 : ℝ) : ℂ), by
    rw [mem_ball_zero_iff, Complex.norm_real]; norm_num⟩
  have hAB : A ≠ B := fun e => by
    have := congrArg (fun z : ball (0 : ℂ) 1 => (z : ℂ).re) e
    norm_num [A, B] at this
  have hPeq : P = {A, B} := by
    ext p
    rw [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact ((hP _).1 ⟨p, h, rfl⟩).imp (fun e => Subtype.ext e) fun e => Subtype.ext e
    · obtain ⟨q, hq, e⟩ := (hP (p : ℂ)).2 (h.imp (congrArg Subtype.val) (congrArg Subtype.val))
      exact Subtype.ext e ▸ hq
  show punctureProd (mk w) = _
  rw [punctureProd_mk, Fin.prod_univ_one]
  exact (Finset.prod_congr hPeq fun _ _ => rfl).trans
    (Finset.prod_pair (f := fun p : ball (0 : ℂ) 1 => point w 0 - (p : ℂ)) hAB)

/-- One turn about the punctures moves a class of degree one. -/
theorem exists_homology_one_deck_ne :
    ∃ v : (AlgebraicTopology.singularChainComplexB ℤ
        (LogCover.Total (funs (P := P) (n := 1)))).homology 1,
      (HomologicalComplex.homologyMap (AlgebraicTopology.singularChainMap ℤ
        (⟨LogCover.deck ![1, 0], LogCover.continuous_deck _⟩ :
          C(LogCover.Total (funs (P := P) (n := 1)), LogCover.Total (funs (P := P) (n := 1)))))
        1).hom v ≠ v := by
  have hp : ∀ r : ℝ, |r| = 1 / 3 → r ≠ (0 : ℝ) ∧ |r - 0| ≠ 1 / 2 := fun r hr =>
    ⟨fun e => by norm_num [e] at hr, by rw [sub_zero, hr]; norm_num⟩
  obtain ⟨La, hLa, hea, hLa0⟩ := Lemniscate.exists_log (m := 0) (w := 1 / 2) (h := 1 / 10)
    (p := -1 / 3) (by norm_num) (by norm_num) (hp _ (by norm_num)).1 (hp _ (by norm_num)).2
  obtain ⟨Lb, hLb, heb, hLb0⟩ := Lemniscate.exists_log (m := 0) (w := 1 / 2) (h := 1 / 10)
    (p := 1 / 3) (by norm_num) (by norm_num) (hp _ (by norm_num)).1 (hp _ (by norm_num)).2
  have hper := Lemniscate.log_add_log_periodic (m := 0) (w := 1 / 2) (h := 1 / 10)
    (a := -1 / 3) (b := 1 / 3) (by norm_num) hLa hLb hea heb
  -- the turn around the right puncture
  have hb1 : Lb 1 = Lb 0 + 2 * π * Complex.I := by
    have h1 := Lemniscate.log_eq_lowerLog_of_left (m := 0) (w := 1 / 2) (h := 1 / 10)
      (p := 1 / 3) (by norm_num) (by norm_num) hLb heb hLb0 (hp _ (by norm_num)).1
      (hp _ (by norm_num)).2 (θ := 1 / 2) ⟨le_rfl, by norm_num⟩
    rw [if_pos (by norm_num : (0 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) < 0 + 1 / 2), one_mul] at h1
    have hhalf : Lemniscate.curve 0 (1 / 2) (1 / 10) (1 / 2) =
        Lemniscate.curve 0 (1 / 2) (1 / 10) 0 := by
      apply Complex.ext
      · rw [Lemniscate.re_curve, Lemniscate.re_curve, show 2 * π * (1 / 2 : ℝ) = π by ring]
        simp
      · rw [Lemniscate.im_curve, Lemniscate.im_curve, show 2 * π * (1 / 2 : ℝ) = π by ring]
        simp
    have hre : ∀ θ ∈ Icc (1 / 2 : ℝ) 1,
        (Lemniscate.curve 0 (1 / 2) (1 / 10) θ).re < 1 / 3 := fun θ hθ => by
      rw [Lemniscate.re_curve, zero_add]
      have : Real.sin (2 * π * θ) ≤ 0 := by
        rw [show 2 * π * θ = 2 * π * θ - 2 * π + 2 * π by ring, Real.sin_add_two_pi]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos, hθ.2])
          (by nlinarith [Real.pi_pos, hθ.1])
      linarith
    have h2 := Lemniscate.sub_eq_sub_of_exp_eq (L := Lb)
      (B := fun θ => LKCover.lowerLog (Lemniscate.curve 0 (1 / 2) (1 / 10) θ - ((1 / 3 : ℝ) : ℂ)))
      (a := 1 / 2) (b := 1) (by norm_num) hLb.continuousOn (fun θ hθ => ?_) fun θ hθ => ?_
    · rw [show (1 : ℝ) = 0 + 1 by norm_num, Lemniscate.curve_periodic, zero_add, hhalf] at h2
      rw [hhalf, Lemniscate.curve_zero, ← Complex.ofReal_sub, ← hLb0] at h1
      linear_combination h2 + h1
    · refine ((LKCover.continuousAt_lowerLog ?_).comp
        ((Lemniscate.continuous_curve.sub continuous_const).continuousAt)).continuousWithinAt
      intro h
      have h' := h.1
      simp only [Pi.sub_apply, Complex.sub_re, Complex.ofReal_re, sub_eq_zero] at h'
      linarith [hre θ hθ]
    · rw [heb, LKCover.exp_lowerLog (Lemniscate.curve_sub_ne_zero (by norm_num) (by norm_num)
        (hp _ (by norm_num)).1 (hp _ (by norm_num)).2 θ)]
  have hne : ∀ θ, Lemniscate.curve 0 (1 / 2) (1 / 10) θ ∉ punctures P := fun θ h => by
    rcases (hP _).1 h with e | e
    · exact Lemniscate.curve_sub_ne_zero (by norm_num) (by norm_num) (hp _ (by norm_num)).1
        (hp _ (by norm_num)).2 θ (sub_eq_zero.2 e)
    · exact Lemniscate.curve_sub_ne_zero (by norm_num) (by norm_num) (hp _ (by norm_num)).1
        (hp _ (by norm_num)).2 θ (sub_eq_zero.2 e)
  have hdisc : ∀ θ, ‖Lemniscate.curve 0 (1 / 2) (1 / 10) θ‖ ≤ 1 := fun θ => by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 := Lemniscate.abs_re_curve_sub_le (m := 0) (h := 1 / 10) (w := 1 / 2) (by norm_num) θ
    rw [sub_zero] at h1
    have h2 : |(Lemniscate.curve 0 (1 / 2) (1 / 10) θ).im| ≤ 1 / 10 := by
      show |-(1 / 10 * Real.sin (4 * π * θ))| ≤ _
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
      exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)
    linarith
  let z : unitInterval → Tuples P 1 := fun s =>
    ⟨fun _ => ⟨⟨Lemniscate.curve 0 (1 / 2) (1 / 10) s, mem_closedBall_zero_iff.2 (hdisc _)⟩,
      hne _⟩, fun a b _ => Subsingleton.elim a b⟩
  let L : Fin 2 → unitInterval → ℂ := ![fun s => La s + Lb s, fun _ => 0]
  have hexp : ∀ s k, Complex.exp (L k s) = funs k (mk (z s)) := fun s k => by
    fin_cases k
    · show Complex.exp (La s + Lb s) = funs 0 (mk (z s))
      rw [Complex.exp_add, hea, heb, punctureProd_pair hP]
      rfl
    · show Complex.exp 0 = sepSq (mk (z s))
      rw [Complex.exp_zero, sepSq_mk, Fin.prod_univ_one,
        show Finset.Ioi (0 : Fin 1) = ∅ from rfl, Finset.prod_empty]
  let Γ : unitInterval → LogCover.Total (funs (P := P) (n := 1)) := fun s =>
    ⟨(mk (z s), fun k => L k s), hexp s⟩
  have hΓ : Continuous Γ := LogCover.continuous_of_components
    (continuous_mk.comp (continuous_tuple fun _ => Continuous.subtype_mk (Continuous.subtype_mk
      (Lemniscate.continuous_curve.comp continuous_subtype_val) _) _)) fun k => by
    fin_cases k
    exacts [(hLa.add hLb).comp continuous_subtype_val, continuous_const]
  have hloop : Γ 1 = Γ 0 := by
    refine LogCover.ext (congrArg mk (Subtype.ext (funext fun _ => Subtype.ext (Subtype.ext ?_))))
      fun k => ?_
    · show Lemniscate.curve 0 (1 / 2) (1 / 10) ((1 : unitInterval) : ℝ) =
        Lemniscate.curve 0 (1 / 2) (1 / 10) ((0 : unitInterval) : ℝ)
      simpa using Lemniscate.curve_periodic (m := 0) (w := 1 / 2) (h := 1 / 10) 0
    · fin_cases k
      · show La ((1 : unitInterval) : ℝ) + Lb ((1 : unitInterval) : ℝ) =
          La ((0 : unitInterval) : ℝ) + Lb ((0 : unitInterval) : ℝ)
        simpa using hper 0
      · rfl
  -- the function
  let z₀ : Space P 1 → ℂ := descend (fun w => point w 0) fun σ w => by
    show ((w.1 (σ 0) : UnmarkedPoint P).1 : ℂ) = ((w.1 0 : UnmarkedPoint P).1 : ℂ)
    rw [Subsingleton.elim (σ 0) 0]
  let f : C(LogCover.Total (funs (P := P) (n := 1)), ℂ) :=
    ⟨fun x => z₀ (LogCover.proj x) + Complex.exp (LogCover.log x 0 / 2),
      ((continuous_descend _ (continuous_point 0)).comp LogCover.continuous_proj).add
        ((LogCover.continuous_log 0).div_const 2).cexp⟩
  have hsq : ∀ x : LogCover.Total (funs (P := P) (n := 1)),
      Complex.exp (LogCover.log x 0 / 2) ^ 2 = z₀ (LogCover.proj x) ^ 2 - 1 / 9 := fun x => by
    obtain ⟨w, hw⟩ := mk_surjective (LogCover.proj x)
    rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (LogCover.log x 0 / 2) = LogCover.log x 0 by
      push_cast; ring, LogCover.exp_log, ← hw, punctureProd_pair hP]
    show _ = point w 0 ^ 2 - 1 / 9
    push_cast
    ring
  have hf : ∀ x, f x ≠ 0 := fun x hx => by
    have h := hsq x
    rw [show Complex.exp (LogCover.log x 0 / 2) = -z₀ (LogCover.proj x) from
      eq_neg_of_add_eq_zero_right hx, neg_sq] at h
    exact (by norm_num : (1 / 9 : ℂ) ≠ 0) (by linear_combination h)
  refine Hurewicz.exists_homologyMap_ne_of_logChange_ne _ f hf ⟨⟨Γ, hΓ⟩, rfl, hloop⟩ ?_
  show Complex.logChange (fun s => f (LogCover.deck ![1, 0] (Γ s))) ≠
    Complex.logChange fun s => f (Γ s)
  -- the square root along the loop changes its sign
  let v : unitInterval → ℂ := fun s => Complex.exp (La s / 2) + Complex.exp (Lb s / 2)
  have hfv : ∀ s, f (Γ s) = v s ^ 2 / 2 := fun s => by
    show Lemniscate.curve 0 (1 / 2) (1 / 10) s + Complex.exp ((La s + Lb s) / 2) = _
    have ha : Complex.exp (La s / 2) ^ 2 =
        Lemniscate.curve 0 (1 / 2) (1 / 10) s - ((-1 / 3 : ℝ) : ℂ) := by
      rw [← Complex.exp_nat_mul, ← hea]; push_cast; ring_nf
    have hb : Complex.exp (Lb s / 2) ^ 2 =
        Lemniscate.curve 0 (1 / 2) (1 / 10) s - ((1 / 3 : ℝ) : ℂ) := by
      rw [← Complex.exp_nat_mul, ← heb]; push_cast; ring_nf
    rw [add_div, Complex.exp_add]
    push_cast at ha hb
    linear_combination (-1 / 2 : ℂ) * ha - (1 / 2 : ℂ) * hb
  have hv0 : ∀ s, v s ≠ 0 := fun s e => hf (Γ s) (by rw [hfv, e]; simp)
  have hvc : Continuous v :=
    ((hLa.comp continuous_subtype_val).div_const 2).cexp.add
      ((hLb.comp continuous_subtype_val).div_const 2).cexp
  have hv1 : v 1 = -v 0 := by
    show Complex.exp (La ((1 : unitInterval) : ℝ) / 2) + Complex.exp (Lb ((1 : unitInterval) : ℝ) /
        2) =
      -(Complex.exp (La ((0 : unitInterval) : ℝ) / 2) + Complex.exp (Lb ((0 : unitInterval) : ℝ) /
          2))
    have h1 : La 1 + Lb 1 = La 0 + Lb 0 := by simpa using hper 0
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero]
    rw [hb1, show La 1 = La 0 - 2 * π * Complex.I by linear_combination h1 - hb1, sub_div, add_div,
      Complex.exp_sub, Complex.exp_add, show 2 * (π : ℂ) * Complex.I / 2 = π * Complex.I by ring,
      Complex.exp_pi_mul_I]
    ring
  obtain ⟨l, hl, hlexp⟩ := Complex.exists_continuous_log_of_ne_zero hvc hv0
  have hdeck : ∀ s, f (LogCover.deck ![1, 0] (Γ s)) = (1 / 9) / f (Γ s) := fun s => by
    have he : Complex.exp (LogCover.log (LogCover.deck ![1, 0] (Γ s)) 0 / 2) =
        -Complex.exp (LogCover.log (Γ s) 0 / 2) := by
      rw [LogCover.log_deck, add_div, Complex.exp_add,
        show ((![1, 0] : Fin 2 → ℤ) 0 : ℂ) * (2 * π * Complex.I) / 2 = π * Complex.I by
          simp; ring,
        Complex.exp_pi_mul_I]
      ring
    rw [eq_div_iff (hf _)]
    show (z₀ (LogCover.proj (LogCover.deck ![1, 0] (Γ s))) + _) *
      (z₀ (LogCover.proj (Γ s)) + _) = _
    rw [he, LogCover.proj_deck]
    linear_combination -(hsq (Γ s))
  intro h
  have e : (fun s => f (LogCover.deck ![1, 0] (Γ s))) = fun s => (1 / 9 : ℂ) / (v s ^ 2 / 2) :=
    funext fun s => by rw [hdeck, hfv]
  rw [e, funext hfv,
    Complex.logChange_eq (γ := fun s => (1 / 9 : ℂ) / (v s ^ 2 / 2))
      (ℓ := fun s => Complex.log (2 / 9) - 2 * l s) (by fun_prop) (fun s => by
        rw [Complex.exp_sub, Complex.exp_log (by norm_num : (2 / 9 : ℂ) ≠ 0),
          show 2 * l s = ((2 : ℕ) : ℂ) * l s by norm_num, Complex.exp_nat_mul, hlexp]
        field_simp),
    Complex.logChange_eq (γ := fun s => v s ^ 2 / 2)
      (ℓ := fun s => 2 * l s - Complex.log 2) (by fun_prop) (fun s => by
        rw [Complex.exp_sub, Complex.exp_log (two_ne_zero : (2 : ℂ) ≠ 0),
          show 2 * l s = ((2 : ℕ) : ℂ) * l s by norm_num, Complex.exp_nat_mul, hlexp])] at h
  have h01 : l 1 = l 0 := by linear_combination (-1 / 4 : ℂ) * h
  refine hv0 0 ?_
  have := hlexp 1
  rw [h01, hlexp, hv1] at this
  linear_combination (1 / 2 : ℂ) * this

end Braid
