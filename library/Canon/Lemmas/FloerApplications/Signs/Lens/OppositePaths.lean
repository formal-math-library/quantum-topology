/-
Two paths on a circle that only meet at their common ends go around it in opposite directions.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Paths around a circle in opposite directions

Two paths on the circle run from one point to another and meet only in these.  Then one of them
turns to the left at some time and the other to the right.

## Main definitions and results

* `FarFloer.Signs.HasAngularSpeed`: the angular speed of a path on the circle.
* `FarFloer.Signs.exists_opposite_speeds`: two paths in opposite directions.
-/

open Set Filter
open scoped Topology Real

noncomputable section

namespace FarFloer.Signs

variable {P P' : ℝ → Circle} {w w' Θ Θ' : ℝ → ℝ} {p q : Circle}

/-- The path `P` on the circle has the angular speed `w`. -/
def HasAngularSpeed (P : ℝ → Circle) (w : ℝ → ℝ) : Prop :=
  ∀ t, ∃ ψ : ℝ → ℝ, HasDerivAt ψ (w t) t ∧ ∀ᶠ s in 𝓝 t, Circle.exp (ψ s) = P s

/-- Angles of one point of the circle that are closer than `2 π` are equal. -/
theorem eq_of_circleExp_eq {a b : ℝ} (h : Circle.exp a = Circle.exp b) (hab : |a - b| < 2 * π) :
    a = b := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hab
  have h1 : |(m : ℝ)| < 1 := by
    by_contra h1
    nlinarith [Real.two_pi_pos]
  obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  simpa using hm

/-- The angle of a path with an angular speed. -/
theorem HasAngularSpeed.exists_lift (h : HasAngularSpeed P w) :
    ∃ Θ : ℝ → ℝ, (∀ t, Circle.exp (Θ t) = P t) ∧ ∀ t, HasDerivAt Θ (w t) t := by
  have hP : Continuous P := continuous_iff_continuousAt.2 fun t => by
    obtain ⟨ψ, hψ, he⟩ := h t
    exact (Circle.exp.continuous.continuousAt.comp hψ.continuousAt).congr he
  obtain ⟨a, ha⟩ := Circle.exp_surjective (P 0)
  obtain ⟨Θ, ⟨-, hΘ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (f := ⟨P, hP⟩) (a₀ := 0) (e₀ := a) ha
  have hΘ' : ∀ t, Circle.exp (Θ t) = P t := fun t => congrFun hΘ t
  refine ⟨Θ, hΘ', fun t => ?_⟩
  obtain ⟨ψ, hψ, he⟩ := h t
  have hc : ContinuousAt (fun s => (ψ s - Θ s) - (ψ t - Θ t)) t :=
    (hψ.continuousAt.sub Θ.continuous.continuousAt).sub continuousAt_const
  refine (hψ.sub_const (ψ t - Θ t)).congr_of_eventuallyEq ?_
  filter_upwards [he, (hc.abs.eventually_lt_const
    (by simp [Real.pi_pos] : |(ψ t - Θ t) - (ψ t - Θ t)| < 2 * π))] with s hs hs'
  have h1 : Circle.exp (ψ s - (ψ t - Θ t)) = Circle.exp (Θ s) := by
    rw [Circle.exp_sub, Circle.exp_sub, hs, hΘ', hΘ', he.self_of_nhds]
    simp
  exact (eq_of_circleExp_eq h1 (by rwa [sub_right_comm])).symm

/-- The angle of a path that converges converges. -/
theorem exists_tendsto_lift {l : Filter ℝ} [l.NeBot]
    (hl : ∀ s ∈ l, ∃ c ∈ l, c ⊆ s ∧ IsPreconnected c) (hΘ : Continuous Θ)
    (hp : Tendsto (fun t => Circle.exp (Θ t)) l (𝓝 p)) :
    ∃ a, Circle.exp a = p ∧ Tendsto Θ l (𝓝 a) := by
  have hg : Tendsto (fun t => Complex.arg ((Circle.exp (Θ t) / p : Circle) : ℂ)) l (𝓝 0) := by
    have h1 : Tendsto (fun t => ((Circle.exp (Θ t) / p : Circle) : ℂ)) l (𝓝 1) := by
      have h2 := (continuous_subtype_val.tendsto _).comp (hp.div_const' p)
      rwa [div_self', Circle.coe_one] at h2
    have h3 := (Complex.continuousAt_arg (x := 1) (by simp)).tendsto.comp h1
    rwa [Complex.arg_one] at h3
  obtain ⟨c, hcl, hcs, hc⟩ := hl _ (hg.abs.eventually_lt_const (by simp [Real.pi_pos] :
    |(0 : ℝ)| < π / 2))
  obtain ⟨T, hT⟩ := l.nonempty_of_mem hcl
  set a := Θ T - Complex.arg ((Circle.exp (Θ T) / p : Circle) : ℂ) with ha
  have hap : Circle.exp a = p := by
    rw [ha, Circle.exp_sub, Circle.exp_arg]
    simp
  have hd : ∀ t, |Θ t - a| ≤ π / 2 →
      Complex.arg ((Circle.exp (Θ t) / p : Circle) : ℂ) = Θ t - a := fun t ht => by
    rw [← hap, ← Circle.exp_sub, Circle.arg_exp] <;> linarith [abs_le.1 ht, Real.pi_pos]
  have hsmall : ∀ t ∈ c, |Θ t - a| < π / 2 := fun t ht => by
    by_contra h0
    have h2 : |Θ T - a| ≤ π / 2 := by
      rw [ha, sub_sub_cancel]
      exact (hcs hT).le
    have h1 : π / 2 ∈ (fun t => |Θ t - a|) '' c :=
      (hc.image _ (hΘ.sub continuous_const).abs.continuousOn).ordConnected.out
        (mem_image_of_mem _ hT) (mem_image_of_mem _ ht) ⟨h2, not_lt.1 h0⟩
    obtain ⟨s, hs, h2⟩ := h1
    have h3 : |Complex.arg ((Circle.exp (Θ s) / p : Circle) : ℂ)| < π / 2 := hcs hs
    rw [hd s h2.le] at h3
    exact absurd h2 h3.ne
  refine ⟨a, hap, ?_⟩
  have h4 := hg.add_const a
  rw [zero_add] at h4
  refine h4.congr' ?_
  filter_upwards [hcl] with t ht
  rw [hd t (hsmall t ht).le, sub_add_cancel]

/-- Two paths that both turn to the left from one point meet elsewhere. -/
theorem not_lt_of_disjoint (hΘ : Continuous Θ) (hΘ' : Continuous Θ') {a b a' b' : ℝ}
    (ha : Tendsto Θ atBot (𝓝 a)) (hb : Tendsto Θ atTop (𝓝 b)) (ha' : Tendsto Θ' atBot (𝓝 a'))
    (hb' : Tendsto Θ' atTop (𝓝 b')) (haa : Circle.exp a = Circle.exp a')
    (hne : Circle.exp a ≠ Circle.exp b)
    (hdisj : ∀ t t', Circle.exp (Θ t) = Circle.exp (Θ' t') →
      Circle.exp (Θ t) = Circle.exp a ∨ Circle.exp (Θ t) = Circle.exp b)
    (h : a < b) : b' ≤ a' := by
  by_contra! h'
  have hq : ∀ᶠ ε : ℝ in 𝓝 0, Circle.exp (a + ε) ≠ Circle.exp b :=
    (Circle.exp.continuous.comp (continuous_const.add continuous_id)).continuousAt.eventually_ne
      (by simpa using hne)
  obtain ⟨ε, hε, h1, h2, h3, h4⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and
    ((hq.filter_mono nhdsWithin_le_nhds).and
      (((eventually_lt_nhds (sub_pos.2 h)).filter_mono nhdsWithin_le_nhds).and
        (((eventually_lt_nhds (sub_pos.2 h')).filter_mono nhdsWithin_le_nhds).and
          ((eventually_lt_nhds Real.two_pi_pos).filter_mono nhdsWithin_le_nhds))))).exists
  have hε0 : (0 : ℝ) < ε := hε
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hΘ
    (ha.eventually_le_const (by linarith : a < a + ε)).exists
    (hb.eventually_const_le (by linarith : a + ε < b)).exists
  obtain ⟨t', ht'⟩ := mem_range_of_exists_le_of_exists_ge hΘ'
    (ha'.eventually_le_const (by linarith : a' < a' + ε)).exists
    (hb'.eventually_const_le (by linarith : a' + ε < b')).exists
  have h5 := hdisj t t' (by rw [ht, ht', Circle.exp_add, Circle.exp_add, haa])
  rw [ht] at h5
  refine h5.elim (fun h6 => ?_) h1
  have h7 := eq_of_circleExp_eq h6 (by rw [add_sub_cancel_left, abs_of_pos hε0]; exact h4)
  linarith

/-- A path that ends to the left of its start turns to the left at some time. -/
theorem exists_pos_speed (hΘ : ∀ t, HasDerivAt Θ (w t) t) {a b : ℝ} (ha : Tendsto Θ atBot (𝓝 a))
    (hb : Tendsto Θ atTop (𝓝 b)) (h : a < b) : ∃ t, 0 < w t := by
  by_contra! h0
  have h1 : Antitone Θ := antitone_of_deriv_nonpos (fun t => (hΘ t).differentiableAt)
    fun t => (hΘ t).deriv ▸ h0 t
  exact absurd ((h1.le_of_tendsto hb 0).trans (h1.ge_of_tendsto ha 0)) h.not_ge

/-- **Two paths in opposite directions.** -/
theorem exists_opposite_speeds (hpq : p ≠ q) (h : HasAngularSpeed P w) (h' : HasAngularSpeed P' w')
    (hp : Tendsto P atBot (𝓝 p)) (hq : Tendsto P atTop (𝓝 q)) (hp' : Tendsto P' atBot (𝓝 p))
    (hq' : Tendsto P' atTop (𝓝 q)) (hdisj : ∀ t t', P t = P' t' → P t = p ∨ P t = q) :
    (∃ t t', 0 < w t ∧ w' t' < 0) ∨ ∃ t t', w t < 0 ∧ 0 < w' t' := by
  obtain ⟨Θ, hΘ, hd⟩ := h.exists_lift
  obtain ⟨Θ', hΘ', hd'⟩ := h'.exists_lift
  obtain rfl : P = fun t => Circle.exp (Θ t) := funext fun t => (hΘ t).symm
  obtain rfl : P' = fun t => Circle.exp (Θ' t) := funext fun t => (hΘ' t).symm
  have hc : Continuous Θ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hc' : Continuous Θ' := continuous_iff_continuousAt.2 fun t => (hd' t).continuousAt
  have hbot : ∀ s ∈ (atBot : Filter ℝ), ∃ c ∈ atBot, c ⊆ s ∧ IsPreconnected c := fun s hs => by
    obtain ⟨T, hT⟩ := mem_atBot_sets.1 hs
    exact ⟨Iic T, Iic_mem_atBot T, hT, isPreconnected_Iic⟩
  have htop : ∀ s ∈ (atTop : Filter ℝ), ∃ c ∈ atTop, c ⊆ s ∧ IsPreconnected c := fun s hs => by
    obtain ⟨T, hT⟩ := mem_atTop_sets.1 hs
    exact ⟨Ici T, Ici_mem_atTop T, hT, isPreconnected_Ici⟩
  obtain ⟨a, rfl, ha⟩ := exists_tendsto_lift hbot hc hp
  obtain ⟨b, rfl, hb⟩ := exists_tendsto_lift htop hc hq
  obtain ⟨a', haa, ha'⟩ := exists_tendsto_lift hbot hc' hp'
  obtain ⟨b', hbb, hb'⟩ := exists_tendsto_lift htop hc' hq'
  have hne' : a' ≠ b' := fun he => hpq (by rw [← haa, ← hbb, he])
  have hinv : ∀ {s t : ℝ}, Circle.exp (-s) = Circle.exp (-t) ↔ Circle.exp s = Circle.exp t :=
    fun {s t} => by rw [Circle.exp_neg, Circle.exp_neg, inv_inj]
  rcases lt_or_gt_of_ne (fun he => hpq (by rw [he]) : a ≠ b) with hab | hab
  · have h1 := not_lt_of_disjoint hc hc' ha hb ha' hb' haa.symm hpq hdisj hab
    obtain ⟨t, ht⟩ := exists_pos_speed hd ha hb hab
    obtain ⟨t', ht'⟩ := exists_pos_speed (fun t => (hd' t).neg) ha'.neg hb'.neg
      (neg_lt_neg (lt_of_le_of_ne h1 hne'.symm))
    exact Or.inl ⟨t, t', ht, neg_pos.1 ht'⟩
  · have h1 := not_lt_of_disjoint hc.neg hc'.neg ha.neg hb.neg ha'.neg hb'.neg
      (hinv.2 haa.symm) (fun he => hpq (hinv.1 he))
      (fun t t' he => (hdisj t t' (hinv.1 he)).imp hinv.2 hinv.2) (neg_lt_neg hab)
    obtain ⟨t, ht⟩ := exists_pos_speed (fun t => (hd t).neg) ha.neg hb.neg (neg_lt_neg hab)
    obtain ⟨t', ht'⟩ := exists_pos_speed hd' ha' hb' (lt_of_le_of_ne (neg_le_neg_iff.1 h1) hne')
    exact Or.inr ⟨t, t', neg_pos.1 ht, ht'⟩

end FarFloer.Signs

end
