/-
Integrability of products of functions of one variable with inverse square root singularities and
guarded simple poles.
-/
import Canon.Lemmas.Analysis.PowerSingularity
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Products with guarded poles

A product of functions of one real variable each is integrable over a box when the factors are.
A factor with a simple pole is not integrable; but on a set of sequences on which another
variable, a guard, stays nearer to the pole, a small power of the pole can be moved to the
factor of the guard: `1 / x ≤ x ^ (θ - 1) * y ^ (-θ)` for `0 < y ≤ x`.  If the guard has no pole
of its own at the same place, all factors become integrable.  This is the analytic core of the
convergence of the Kontsevich integral of a Morse knot near the critical points.

## Main definitions and results

* `PowerSingularity.poleBound`: the majorant of one variable, a sum of inverse square root
  singularities and of simple poles, cut off outside a set.
* `PowerSingularity.integrableOn_prod_poleBound`: the product of the majorants of the variables
  is integrable on a measurable set of sequences on which every pole has a guard.
-/

open MeasureTheory Set

noncomputable section

namespace PowerSingularity

/-- The inverse of a positive number `x` is at most `x ^ (θ - 1)` times `y ^ (-θ)` for a positive
number `y ≤ x` and `θ ≥ 0`. -/
theorem inv_le_rpow_mul_rpow {θ x y : ℝ} (hθ : 0 ≤ θ) (hy : 0 < y) (hyx : y ≤ x) :
    x⁻¹ ≤ x ^ (θ - 1) * y ^ (-θ) := by
  have hx : 0 < x := hy.trans_le hyx
  have h1 : x⁻¹ = x ^ (θ - 1) * x ^ (-θ) := by
    rw [← Real.rpow_add hx, ← Real.rpow_neg_one]
    congr 1
    ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hy hyx (by linarith))
    (Real.rpow_nonneg hx.le _)

/-- A nonnegative number plus a sum of nonnegative terms with factors at least one is at most
the sum of all the terms times the product of the factors. -/
theorem add_sum_mul_le_mul_prod {κ : Type*} (s : Finset κ) {X : ℝ} {Y F : κ → ℝ} (hX : 0 ≤ X)
    (hY : ∀ p ∈ s, 0 ≤ Y p) (hF : ∀ p ∈ s, 1 ≤ F p) :
    X + ∑ p ∈ s, Y p * F p ≤ (X + ∑ p ∈ s, Y p) * ∏ p ∈ s, F p := by
  classical
  have hone : 1 ≤ ∏ p ∈ s, F p := Finset.one_le_prod hF
  have hle : ∀ p ∈ s, F p ≤ ∏ q ∈ s, F q := by
    intro p hp
    have h1 : F p = ∏ q ∈ s, if q = p then F p else 1 := by
      rw [Finset.prod_ite_eq' s p fun _ => F p, if_pos hp]
    rw [h1]
    refine Finset.prod_le_prod (fun q _ => ?_) fun q hq => ?_
    · split_ifs
      · exact zero_le_one.trans (hF p hp)
      · exact zero_le_one
    · split_ifs with h
      · rw [h]
      · exact hF q hq
  calc X + ∑ p ∈ s, Y p * F p ≤ X * ∏ p ∈ s, F p + ∑ p ∈ s, Y p * ∏ q ∈ s, F q :=
        add_le_add (le_mul_of_one_le_right hX hone)
          (Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hle p hp) (hY p hp))
    _ = (X + ∑ p ∈ s, Y p) * ∏ p ∈ s, F p := by rw [add_mul, Finset.sum_mul]

variable {m : ℕ} {ι P : Type*} [Fintype ι] [Fintype P]

open Classical in
/-- The majorant of the `i`-th variable: zero outside the set `J`, and on `J` the sum of `C`
times the inverse square roots of the distances to the points `a k` and of `C` over the distances
to the levels `lev p` of the poles `p` of the variable, those with `letter p = i`. -/
def poleBound (C : ℝ) (J : Set ℝ) (a : ι → ℝ) (lev : P → ℝ) (letter : P → Fin m) (i : Fin m)
    (t : ℝ) : ℝ :=
  J.indicator (fun t => C * ∑ k, |t - a k| ^ (-(1 / 2) : ℝ) +
    ∑ p with letter p = i, C / |t - lev p|) t

/-- The majorant of a variable is nonnegative. -/
theorem poleBound_nonneg {C : ℝ} (hC : 0 ≤ C) (J : Set ℝ) (a : ι → ℝ) (lev : P → ℝ)
    (letter : P → Fin m) (i : Fin m) (t : ℝ) : 0 ≤ poleBound C J a lev letter i t := by
  classical
  refine indicator_nonneg (fun t _ => add_nonneg (mul_nonneg hC (Finset.sum_nonneg fun k _ =>
    Real.rpow_nonneg (abs_nonneg _) _)) (Finset.sum_nonneg fun p _ =>
      div_nonneg hC (abs_nonneg _))) t

/-- The majorant of a variable is measurable. -/
theorem measurable_poleBound (C : ℝ) {J : Set ℝ} (hJ : MeasurableSet J) (a : ι → ℝ)
    (lev : P → ℝ) (letter : P → Fin m) (i : Fin m) :
    Measurable (poleBound C J a lev letter i) := by
  classical
  refine Measurable.indicator (Measurable.add (Measurable.const_mul
    (Finset.measurable_sum _ fun k _ => measurable_abs_sub_rpow _ _) C)
    (Finset.measurable_sum _ fun p _ => ?_)) hJ
  exact Measurable.const_div (continuous_abs.measurable.comp (measurable_id.sub_const (lev p))) C

/-- **Guarded poles are integrable.**  Let the `i`-th of `m` real variables run through a
measurable subset `J i` of a bounded interval, and let it carry inverse square root
singularities at finitely many points and simple poles at finitely many levels.  Let every pole
`p` have a guard: another variable which, on the set `S`, is nearer to the level of `p` than the
variable of `p` without reaching it, and which has no pole of its own on that level.  Then the
product of the majorants of the variables is integrable on `S`. -/
theorem integrableOn_prod_poleBound {A B : ℝ} {J : Fin m → Set ℝ}
    (hJ : ∀ i, MeasurableSet (J i)) (hJAB : ∀ i, J i ⊆ Ioo A B) (a : Fin m → ι → ℝ)
    (letter guard : P → Fin m) (lev : P → ℝ) {C : ℝ} (hC : 0 ≤ C) {S : Set (Fin m → ℝ)}
    (hS : MeasurableSet S)
    (hguard : ∀ p, ∀ τ ∈ S, (∀ i, τ i ∈ J i) →
      0 < |τ (guard p) - lev p| ∧ |τ (guard p) - lev p| ≤ |τ (letter p) - lev p|)
    (hsep : ∀ p q, letter q = guard p → lev q ≠ lev p) :
    IntegrableOn (fun τ : Fin m → ℝ => ∏ i, poleBound C (J i) (a i) lev letter i (τ i)) S
      volume := by
  classical
  -- the exponent
  set θ : ℝ := 1 / (3 * (Fintype.card P : ℝ) + 3) with hθdef
  have hden : (0 : ℝ) < 3 * (Fintype.card P : ℝ) + 3 := by positivity
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθdef, div_le_one hden]
    linarith [(Nat.cast_nonneg (Fintype.card P) : (0 : ℝ) ≤ Fintype.card P)]
  have hθP : θ * (3 * (Fintype.card P : ℝ)) < 1 := by
    rw [hθdef, div_mul_eq_mul_div, one_mul, div_lt_one hden]
    linarith
  -- the functions of one variable
  set Γ : Fin m → ℝ → ℝ := fun i => guardProd θ lev (fun p => guard p = i) with hΓ
  set Y : P → ℝ → ℝ := fun p t => C * |t - lev p| ^ (θ - 1) with hY
  set X : Fin m → ℝ → ℝ := fun i t => C * ∑ k, |t - a i k| ^ (-(1 / 2) : ℝ) with hX
  set own : Fin m → ℝ → ℝ := fun i t => X i t + ∑ p with letter p = i, Y p t with hown
  set Φ : Fin m → ℝ → ℝ := fun i => (J i).indicator fun t => own i t * Γ i t with hΦ
  have hY0 : ∀ p t, 0 ≤ Y p t := fun p t => mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _)
  have hX0 : ∀ i t, 0 ≤ X i t := fun i t =>
    mul_nonneg hC (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hown0 : ∀ i t, 0 ≤ own i t := fun i t =>
    add_nonneg (hX0 i t) (Finset.sum_nonneg fun p _ => hY0 p t)
  have hΓ1 : ∀ i t, 1 ≤ Γ i t := fun i t => one_le_guardProd _ _ _ t
  have hΦ0 : ∀ i t, 0 ≤ Φ i t := fun i t =>
    indicator_nonneg (fun t _ => mul_nonneg (hown0 i t) (zero_le_one.trans (hΓ1 i t))) t
  -- each function of one variable is integrable
  have hΦint : ∀ i, Integrable (Φ i) volume := by
    intro i
    rw [hΦ, integrable_indicator_iff (hJ i)]
    refine IntegrableOn.mono_set ?_ (hJAB i)
    have hσ : ∀ k, IntegrableOn (fun t => C * (|t - a i k| ^ (-(1 / 2) : ℝ) * Γ i t))
        (Ioo A B) := fun k => (integrableOn_rpow_mul_guardProd hθP lev _ (a i k) A B).const_mul C
    have htip : ∀ p, letter p = i → IntegrableOn (fun t => C * (|t - lev p| ^ (θ - 1) * Γ i t))
        (Ioo A B) := fun p hp =>
      (integrableOn_tip_mul_guardProd hθ0 hθ1 hθP lev _
        (fun q hq => (hsep q p (hp.trans hq.symm)).symm) A B).const_mul C
    have hsum : IntegrableOn (fun t => ∑ k, C * (|t - a i k| ^ (-(1 / 2) : ℝ) * Γ i t) +
        ∑ p with letter p = i, C * (|t - lev p| ^ (θ - 1) * Γ i t)) (Ioo A B) :=
      (integrable_finsetSum _ fun k _ => hσ k).add
        (integrable_finsetSum _ fun p hp => htip p (Finset.mem_filter.1 hp).2)
    refine hsum.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [hown, hX, hY, add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> ring
  have hprod : Integrable (fun τ : Fin m → ℝ => ∏ i, Φ i (τ i)) volume :=
    Integrable.fintype_prod (f := Φ) (μ := fun _ => (volume : Measure ℝ)) hΦint
  -- the product of the majorants is measurable
  have hmeas : Measurable fun τ : Fin m → ℝ => ∏ i, poleBound C (J i) (a i) lev letter i (τ i) :=
    Finset.measurable_prod _ fun i _ =>
      (measurable_poleBound C (hJ i) (a i) lev letter i).comp (measurable_pi_apply i)
  -- the bound on `S`
  have hbound : ∀ τ ∈ S, ‖∏ i, poleBound C (J i) (a i) lev letter i (τ i)‖ ≤ ∏ i, Φ i (τ i) := by
    intro τ hτ
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => poleBound_nonneg hC _ _ _ _ _ _)]
    by_cases hal : ∀ i, τ i ∈ J i
    · set F : P → ℝ := fun p => 1 + |τ (guard p) - lev p| ^ (-θ) with hF
      have hF1 : ∀ p, 1 ≤ F p := fun p =>
        le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
      -- a pole is bounded through its guard
      have hpole : ∀ p, C / |τ (letter p) - lev p| ≤ Y p (τ (letter p)) * F p := by
        intro p
        obtain ⟨hpos, hle⟩ := hguard p τ hτ hal
        have h1 := inv_le_rpow_mul_rpow hθ0.le hpos hle
        have h2 : 0 ≤ |τ (letter p) - lev p| ^ (θ - 1) := Real.rpow_nonneg (abs_nonneg _) _
        have h3 : 0 ≤ |τ (guard p) - lev p| ^ (-θ) := Real.rpow_nonneg (abs_nonneg _) _
        simp only [hY, hF]
        calc C / |τ (letter p) - lev p| = C * |τ (letter p) - lev p|⁻¹ := div_eq_mul_inv _ _
          _ ≤ C * (|τ (letter p) - lev p| ^ (θ - 1) * |τ (guard p) - lev p| ^ (-θ)) :=
              mul_le_mul_of_nonneg_left h1 hC
          _ ≤ C * |τ (letter p) - lev p| ^ (θ - 1) * (1 + |τ (guard p) - lev p| ^ (-θ)) := by
              nlinarith [mul_nonneg hC h2, mul_nonneg (mul_nonneg hC h2) h3]
      -- the bound for one variable
      have hvar : ∀ i, poleBound C (J i) (a i) lev letter i (τ i) ≤
          own i (τ i) * ∏ p with letter p = i, F p := by
        intro i
        have h1 : poleBound C (J i) (a i) lev letter i (τ i) =
            X i (τ i) + ∑ p with letter p = i, C / |τ i - lev p| := by
          unfold poleBound
          rw [indicator_of_mem (hal i)]
        rw [h1]
        refine le_trans (add_le_add le_rfl (Finset.sum_le_sum fun p hp => ?_))
          (add_sum_mul_le_mul_prod _ (hX0 i (τ i)) (fun p _ => hY0 p (τ i)) fun p _ => hF1 p)
        have h2 := hpole p
        rwa [(Finset.mem_filter.1 hp).2] at h2
      -- the guard factors, regrouped by the guard
      have hreg : ∏ i, Γ i (τ i) = ∏ i, ∏ p with letter p = i, F p := by
        rw [Finset.prod_fiberwise Finset.univ letter F, ← Finset.prod_fiberwise Finset.univ guard F]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [hΓ, guardProd]
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl fun p _ => ?_
        by_cases hp : guard p = i
        · simp only [hp, if_true, hF]
        · simp only [hp, if_false]
      have hR : ∏ i, Φ i (τ i) = ∏ i, own i (τ i) * ∏ p with letter p = i, F p := by
        rw [Finset.prod_mul_distrib, ← hreg, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [hΦ]
        exact indicator_of_mem (hal i) _
      rw [hR]
      exact Finset.prod_le_prod (fun i _ => poleBound_nonneg hC _ _ _ _ _ _) fun i _ => hvar i
    · rw [not_forall] at hal
      obtain ⟨j, hj⟩ := hal
      have h0 : ∏ i, poleBound C (J i) (a i) lev letter i (τ i) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        unfold poleBound
        exact indicator_of_notMem hj _
      rw [h0]
      exact Finset.prod_nonneg fun i _ => hΦ0 i (τ i)
  exact hprod.integrableOn.mono' hmeas.aestronglyMeasurable
    ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall hbound))

end PowerSingularity

end
