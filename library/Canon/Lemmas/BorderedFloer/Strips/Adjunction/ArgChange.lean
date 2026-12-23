/-
The change of the argument of a function without zeros along an interval.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.HeegaardFloer.Winding

/-!
# Change of the argument

The change of the argument of a function without zeros along an interval is the increase of the
imaginary part of a continuous logarithm.  It does not depend on the logarithm and is additive in
products and in adjacent intervals.

## Main results

* `BorderedFloer.Strips.Adjunction.HasArgChange`: the change along an interval.
* `BorderedFloer.Strips.Adjunction.HasArgChange.unique`: it is well defined.
* `BorderedFloer.Strips.Adjunction.hasWinding_of_argChange`: the winding along the circle.
-/

open Set Complex ContinuousLog
open scoped Real

noncomputable section

namespace BorderedFloer.Strips.Adjunction

/-- The argument of `f` changes by `x` from `a` to `b`. -/
def HasArgChange (f : ℝ → ℂ) (a b x : ℝ) : Prop :=
  ∃ L : ℝ → ℂ, ContinuousOn L (Icc a b) ∧ (∀ t ∈ Icc a b, f t = exp (L t)) ∧
    (L b).im - (L a).im = x

variable {f g : ℝ → ℂ} {a b c x y : ℝ}

/-- A continuous function without zeros has a change of the argument. -/
theorem exists_argChange (hf : ContinuousOn f (Icc a b)) (h0 : ∀ t ∈ Icc a b, f t ≠ 0) :
    ∃ x, HasArgChange f a b x := by
  obtain ⟨L, hL, he⟩ := hasLogOn_of_isCompact_convex isCompact_Icc (convex_Icc a b) hf h0
  exact ⟨_, L, hL, he, rfl⟩

/-- The change of the argument does not depend on the logarithm. -/
theorem HasArgChange.unique (hab : a ≤ b) (h : HasArgChange f a b x) (h' : HasArgChange f a b y) :
    x = y := by
  obtain ⟨L, hL, he, rfl⟩ := h
  obtain ⟨L', hL', he', rfl⟩ := h'
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq isPreconnected_Icc hL hL'
    (fun t ht => by rw [← he t ht, ← he' t ht]) (left_mem_Icc.2 hab)
  rw [hn b (right_mem_Icc.2 hab), hn a (left_mem_Icc.2 hab)]
  simp

/-- A function with a change of the argument has no zeros. -/
theorem HasArgChange.ne_zero (h : HasArgChange f a b x) {t : ℝ} (ht : t ∈ Icc a b) : f t ≠ 0 := by
  obtain ⟨L, -, he, -⟩ := h
  rw [he t ht]
  exact exp_ne_zero _

/-- The change depends on the values on the interval alone. -/
theorem HasArgChange.congr (h : HasArgChange f a b x) (he : ∀ t ∈ Icc a b, g t = f t) :
    HasArgChange g a b x := by
  obtain ⟨L, hL, hf, hx⟩ := h
  exact ⟨L, hL, fun t ht => (he t ht).trans (hf t ht), hx⟩

/-- Changes add in products. -/
theorem HasArgChange.mul (h : HasArgChange f a b x) (h' : HasArgChange g a b y) :
    HasArgChange (fun t => f t * g t) a b (x + y) := by
  obtain ⟨L, hL, he, rfl⟩ := h
  obtain ⟨L', hL', he', rfl⟩ := h'
  refine ⟨fun t => L t + L' t, hL.add hL', fun t ht => ?_, by simp only [add_im]; ring⟩
  show f t * g t = _
  rw [exp_add, he t ht, he' t ht]

/-- Changes add in finite products. -/
theorem argChange_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {x : ι → ℝ}
    (h : ∀ i ∈ s, HasArgChange (f i) a b (x i)) :
    HasArgChange (fun t => ∏ i ∈ s, f i t) a b (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, continuousOn_const, fun t _ => by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).congr
        fun t _ => Finset.prod_insert (f := fun i => f i t) hi

/-- A non-zero constant factor does not change the change of the argument. -/
theorem HasArgChange.const_mul (h : HasArgChange f a b x) {k : ℂ} (hk : k ≠ 0) :
    HasArgChange (fun t => k * f t) a b x := by
  obtain ⟨L, hL, he, hx⟩ := h
  refine ⟨fun t => log k + L t, continuousOn_const.add hL, fun t ht => ?_, by simpa using hx⟩
  show k * f t = _
  rw [exp_add, exp_log hk, he t ht]

/-- Changes add over adjacent intervals. -/
theorem HasArgChange.append (hab : a ≤ b) (hbc : b ≤ c) (h : HasArgChange f a b x)
    (h' : HasArgChange f b c y) : HasArgChange f a c (x + y) := by
  obtain ⟨L, hL, he, rfl⟩ := h
  obtain ⟨L', hL', he', rfl⟩ := h'
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1
    ((he b (right_mem_Icc.2 hab)).symm.trans (he' b (left_mem_Icc.2 hbc)))
  set M : ℝ → ℂ := fun t => if t ≤ b then L t else L' t + n * (2 * π * I) with hM
  have hMl : ∀ t ∈ Icc a b, M t = L t := fun t ht => if_pos ht.2
  have hMr : ∀ t ∈ Icc b c, M t = L' t + n * (2 * π * I) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | hlt
    · exact (if_pos le_rfl).trans hn
    · exact if_neg hlt.not_ge
  refine ⟨M, ?_, fun t ht => ?_, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact (hL.congr hMl).union_of_isClosed ((hL'.add continuousOn_const).congr hMr)
      isClosed_Icc isClosed_Icc
  · rcases le_total t b with htb | htb
    · rw [hMl t ⟨ht.1, htb⟩]; exact he t ⟨ht.1, htb⟩
    · rw [hMr t ⟨htb, ht.2⟩, exp_add, exp_int_mul_two_pi_mul_I, mul_one]; exact he' t ⟨htb, ht.2⟩
  · have e := congrArg Complex.im hn
    rw [hMr c (right_mem_Icc.2 hbc), hMl a (left_mem_Icc.2 hab)]
    simp only [add_im] at e ⊢
    linarith

/-- A logarithm along a path gives the change of the argument. -/
theorem argChange_of_log {Y : Type*} [TopologicalSpace Y] {F : Y → ℂ} {L : Y → ℂ} {s : Set Y}
    {γ : ℝ → Y} (hL : ContinuousOn L s) (he : ∀ p ∈ s, F p = exp (L p))
    (hγ : ContinuousOn γ (Icc a b)) (hm : MapsTo γ (Icc a b) s) :
    HasArgChange (fun t => F (γ t)) a b ((L (γ b)).im - (L (γ a)).im) :=
  ⟨fun t => L (γ t), hL.comp hγ hm, fun _ ht => he _ (hm ht), rfl⟩

/-- The winding along the circle from the changes along its two halves. -/
theorem hasWinding_of_argChange {F : ℂ → ℂ} {n : ℤ}
    (h : HasArgChange (fun t => F (exp (t * I))) (-(π / 2)) (π / 2) x)
    (h' : HasArgChange (fun t => F (exp (t * I))) (π / 2) (3 * π / 2) y)
    (hn : x + y = 2 * π * n) : HeegaardFloer.ModelDisk.HasWinding F n := by
  obtain ⟨L, hL, he, hx⟩ := h
  obtain ⟨L', hL', he', hy⟩ := h'
  have key : ∀ {w z : ℂ}, w = exp z → exp ((z.im : ℂ) * I) = w / ‖w‖ := by
    rintro w z rfl
    rw [norm_exp, ofReal_exp, ← exp_sub]
    congr 1
    apply Complex.ext <;> simp
  exact ⟨fun t => (L t).im, fun t => (L' t).im, continuous_im.comp_continuousOn hL,
    continuous_im.comp_continuousOn hL', fun t ht => key (he t ht), fun t ht => key (he' t ht),
    by rw [hx, hy, hn]⟩

/-- A winding gives changes along the two halves of the circle. -/
theorem exists_argChange_of_hasWinding {F : ℂ → ℂ} {n : ℤ}
    (hF : ContinuousOn F (Metric.sphere 0 1)) (h : HeegaardFloer.ModelDisk.HasWinding F n) :
    ∃ x y, HasArgChange (fun t => F (exp (t * I))) (-(π / 2)) (π / 2) x ∧
      HasArgChange (fun t => F (exp (t * I))) (π / 2) (3 * π / 2) y ∧ x + y = 2 * π * n := by
  have hm : ∀ t : ℝ, exp (t * I) ∈ Metric.sphere (0 : ℂ) 1 := fun t => by simp
  have hc : ∀ u v : ℝ, ∃ x, HasArgChange (fun t => F (exp (t * I))) u v x := fun u v =>
    exists_argChange (hF.comp (by fun_prop) fun t _ => hm t) fun t _ => h.ne_zero (by simp)
  obtain ⟨x, hx⟩ := hc (-(π / 2)) (π / 2)
  obtain ⟨y, hy⟩ := hc (π / 2) (3 * π / 2)
  refine ⟨x, y, hx, hy, ?_⟩
  obtain ⟨L, hL, he, rfl⟩ := hx
  obtain ⟨L', hL', he', rfl⟩ := hy
  obtain ⟨φ, φ', hφ, hφ', e, e', hn⟩ := h
  have key : ∀ {w z : ℂ}, w = exp z → exp ((z.im : ℂ) * I) = w / ‖w‖ := by
    rintro w z rfl
    rw [norm_exp, ofReal_exp, ← exp_sub]
    congr 1
    apply Complex.ext <;> simp
  have h1 := HeegaardFloer.ModelDisk.sub_eq_sub_of_exp_eq
    HeegaardFloer.ModelDisk.neg_pi_div_two_le_pi_div_two (continuous_im.comp_continuousOn hL) hφ
    fun t ht => (key (he t ht)).trans (e t ht).symm
  have h2 := HeegaardFloer.ModelDisk.sub_eq_sub_of_exp_eq
    HeegaardFloer.ModelDisk.pi_div_two_le_three_pi_div_two (continuous_im.comp_continuousOn hL')
    hφ' fun t ht => (key (he' t ht)).trans (e' t ht).symm
  simp only [Function.comp_apply] at h1 h2
  linarith

end BorderedFloer.Strips.Adjunction
