/-
Two sheets with one branch value are the standard double cover.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleCover
import Canon.Lemmas.RiemannSurface.DoubleCoverRoot

/-!
# Two sheets with one branch value

A connected double cover of a half disc with one branch value `b` in the open half-plane has a
coordinate `z` in the closed upper half-plane in which it is `(z - p) (z + q) / z`, for the one
pair `p, q > 0` with that branch value: `z` is a root of the quadratic equation, chosen by the
square root of the cover.

## Main result

* `BorderedFloer.Strips.East.exists_coordinate`.
-/

open Set Filter Metric Complex SectorPuncture
open scoped ComplexConjugate Real Topology

noncomputable section

namespace BorderedFloer.Strips.East

/-- **Two sheets with one branch value.** -/
theorem exists_coordinate {Y : Type*} [TopologicalSpace Y] [T2Space Y] {v : Y → ℂ} {S : Set Y}
    {y₀ : Y} {R : ℝ} {b : ℂ} (hb : b ∈ ball (0 : ℂ) R) (hbim : 0 < b.im) (hc : ContinuousOn v S)
    (hm : MapsTo v S (ball (0 : ℂ) R ∩ {w | 0 ≤ w.im})) (hy₀ : y₀ ∈ S) (hv₀ : v y₀ = b)
    (hfib₀ : ∀ y ∈ S, v y = b → y = y₀)
    (hfib : ∀ w ∈ ball (0 : ℂ) R ∩ {w : ℂ | 0 ≤ w.im}, w ≠ b → {y ∈ S | v y = w}.ncard = 2)
    (hinj : ∀ y ∈ S, y ≠ y₀ → ∃ N ∈ 𝓝[S] y, InjOn v N)
    (hopen : ∀ y ∈ S, y ≠ y₀ → ∀ M ∈ 𝓝[S] y,
      v '' M ∈ 𝓝[ball (0 : ℂ) R ∩ {w | 0 ≤ w.im}] (v y))
    (hconn : IsPreconnected (S \ {y₀})) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ b = ⟨q - p, 2 * √(p * q)⟩ ∧ ∃ z : Y → ℂ, ContinuousOn z S ∧
      InjOn z S ∧ (∀ y ∈ S, z y ≠ 0 ∧ 0 ≤ (z y).im ∧ doubleCover p q (z y) = v y) ∧
      ∀ w : ℂ, w ≠ 0 → 0 ≤ w.im → doubleCover p q w ∈ ball (0 : ℂ) R → ∃ y ∈ S, z y = w := by
  set D : Set ℂ := ball (0 : ℂ) R ∩ {w | 0 ≤ w.im} with hD
  have hDb : D ∈ 𝓝 b := inter_mem (isOpen_ball.mem_nhds hb)
    (mem_of_superset ((isOpen_lt continuous_const continuous_im).mem_nhds hbim)
      fun w (hw : 0 < w.im) => (show (0 : ℝ) ≤ w.im from hw.le))
  obtain ⟨s, hsc, hsq, hsi⟩ := DoubleCover.exists_sqrt
    ((convex_ball _ _).inter (convex_halfSpace_im_ge 0)) hDb hc hm hv₀ hfib₀ hfib hinj hopen hconn
  obtain ⟨⟨p, q⟩, ⟨hp, hq, hre, him⟩, -⟩ := exists_doubleCover_eq hbim
  dsimp only at hp hq hre him
  set σ : ℂ → ℂ := fun w => exp (upperLog (w - conj b) / 2) with hσ
  have hpos : ∀ w ∈ D, 0 < (w - conj b).im := fun w hw => by
    rw [sub_im, conj_im, sub_neg_eq_add]
    exact add_pos_of_nonneg_of_pos hw.2 hbim
  have hσsq : ∀ w ∈ D, σ w ^ 2 = w - conj b := fun w hw => by
    have hne : w - conj b ≠ 0 := fun e => by simpa [e] using hpos w hw
    rw [hσ, ← exp_nat_mul]
    push_cast
    rw [mul_div_cancel₀ _ (two_ne_zero' ℂ), exp_upperLog hne]
  have hσc : ContinuousOn σ D := fun w hw =>
    ((((differentiableAt_upperLog (hpos w hw).le fun e => by simpa [e] using hpos w hw).comp w
      (f := fun w => w - conj b) (by fun_prop)).continuousAt.div_const 2).cexp).continuousWithinAt
  have hpq : 0 < p * q := mul_pos hp hq
  set z : Y → ℂ := fun y => (v y + ((p - q : ℝ) : ℂ) + s y * σ (v y)) / 2 with hz
  have hb2 : b.im * b.im = 4 * (p * q) := by
    rw [← him, show (2 * √(p * q)) * (2 * √(p * q)) = 4 * (√(p * q) * √(p * q)) by ring,
      Real.mul_self_sqrt hpq.le]
  have hquad : ∀ y ∈ S, z y * z y + ((q - p : ℝ) - v y) * z y - (p * q : ℝ) = 0 := fun y hy => by
    have h1 : (s y * σ (v y)) ^ 2 = (v y - b) * (v y - conj b) := by
      rw [mul_pow, hsq y hy, hσsq _ (hm hy)]
    have h2 : b + conj b = ((2 * (q - p) : ℝ) : ℂ) := by
      rw [add_conj, hre]
    have h3 : b * conj b = (((q - p) * (q - p) + 4 * (p * q) : ℝ) : ℂ) := by
      rw [mul_conj, normSq_apply, hb2, hre]
    simp only [hz]
    push_cast at h2 h3 ⊢
    linear_combination (1 / 4 : ℂ) * h1 - (v y / 4) * h2 + (1 / 4 : ℂ) * h3
  have hne : ∀ y ∈ S, z y ≠ 0 := fun y hy e => by
    have := hquad y hy
    rw [e] at this
    simp only [mul_zero, add_zero, zero_sub, neg_eq_zero, ofReal_eq_zero] at this
    exact hpq.ne' this
  have hval : ∀ y ∈ S, doubleCover p q (z y) = v y := fun y hy => by
    have h := hquad y hy
    have h0 := hne y hy
    rw [doubleCover]
    push_cast at h ⊢
    field_simp
    linear_combination h
  have hzinj : InjOn z S := fun y hy y' hy' e => by
    have hv : v y = v y' := by rw [← hval y hy, ← hval y' hy', e]
    have h1 : s y * σ (v y) = s y' * σ (v y') := by
      simp only [hz, hv] at e ⊢
      linear_combination 2 * e
    rw [hv] at h1
    exact hsi y hy y' hy' hv (mul_right_cancel₀ (exp_ne_zero _) h1)
  refine ⟨p, q, hp, hq, Complex.ext hre.symm him.symm, z, ?_, hzinj,
    fun y hy => ⟨hne y hy, ?_, hval y hy⟩, fun w hw0 hwim hw => ?_⟩
  · exact ((hc.add continuousOn_const).add (hsc.mul (hσc.comp hc hm))).div_const 2
  · have h1 := doubleCover_im p q (z y)
    rw [hval y hy] at h1
    have hpos' : 0 < 1 + p * q / normSq (z y) :=
      add_pos_of_pos_of_nonneg one_pos (div_nonneg hpq.le (normSq_nonneg _))
    have hvim : (0 : ℝ) ≤ (v y).im := (hm hy).2
    exact nonneg_of_mul_nonneg_left (h1 ▸ hvim) hpos'
  · have hwD : doubleCover p q w ∈ D := ⟨hw, doubleCover_im_nonneg hp.le hq.le hwim⟩
    set m : ℂ := (√(p * q) : ℝ) * I with hm'
    have hm0 : m ≠ 0 := by simp [hm', Real.sqrt_ne_zero'.2 hpq]
    have hmm : m * m = -((p * q : ℝ) : ℂ) := by
      rw [hm', mul_mul_mul_comm, I_mul_I, ← ofReal_mul, Real.mul_self_sqrt hpq.le, mul_neg_one]
    have hmb : doubleCover p q m = b := by
      rw [hm', doubleCover_branch hp hq]
      exact Complex.ext hre him
    have hmroot : ∀ x : ℂ, x ≠ 0 → doubleCover p q x = b → x = m := fun x hx hxb => by
      rcases (doubleCover_eq_iff hx hm0).1 (hxb.trans hmb.symm) with h | h
      · exact h
      · exact mul_right_cancel₀ hm0 (h.trans hmm.symm)
    by_cases hwb : doubleCover p q w = b
    · refine ⟨y₀, hy₀, ?_⟩
      rw [hmroot w hw0 hwb, hmroot (z y₀) (hne y₀ hy₀) ((hval y₀ hy₀).trans hv₀)]
    · obtain ⟨a, a', haa, he⟩ := ncard_eq_two.1 (hfib _ hwD hwb)
      have ha : a ∈ S ∧ v a = doubleCover p q w :=
        show a ∈ {y ∈ S | v y = doubleCover p q w} from he.symm ▸ mem_insert a {a'}
      have ha' : a' ∈ S ∧ v a' = doubleCover p q w :=
        show a' ∈ {y ∈ S | v y = doubleCover p q w} from he.symm ▸ mem_insert_of_mem a rfl
      have h1 := (doubleCover_eq_iff (hne a ha.1) hw0).1 ((hval a ha.1).trans ha.2)
      have h2 := (doubleCover_eq_iff (hne a' ha'.1) hw0).1 ((hval a' ha'.1).trans ha'.2)
      rcases h1 with h1 | h1
      · exact ⟨a, ha.1, h1⟩
      rcases h2 with h2 | h2
      · exact ⟨a', ha'.1, h2⟩
      exact absurd (hzinj ha.1 ha'.1 (mul_right_cancel₀ hw0 (h1.trans h2.symm))) haa

end BorderedFloer.Strips.East
