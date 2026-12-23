/-
The winding along the circle as the sum of the orders inside.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LocalOrder
import Canon.Lemmas.FloerAnalysis.CLS.DiscMotions

/-!
# The orders inside add up to the winding

A function on the closed disc with finitely many isolated singular points inside, each with an
order, winds along the circle as often as the sum of the orders.  The points are removed one at a
time: divided by the power of the order the function does not wind about the point and extends over
a small disc.

## Main results

* `BorderedFloer.Strips.Adjunction.hasWinding_sum_order`: the winding is the sum of the orders.
-/

open Set Filter Metric HeegaardFloer.ModelDisk
open Complex
open scoped Topology Real

noncomputable section

namespace BorderedFloer.Strips.Adjunction

/-- The power of `z - a` with any exponent winds as often as the exponent says. -/
theorem hasWinding_sub_zpow {a : ℂ} (ha : ‖a‖ < 1) (j : ℤ) :
    HasWinding (fun z => (z - a) ^ j) j := by
  obtain ⟨x, y, hx, hy, he⟩ := exists_argChange_of_hasWinding (F := fun z => z - a)
    (continuous_id.sub continuous_const).continuousOn (hasWinding_sub_const ha)
  have key : ∀ {s t x : ℝ}, HasArgChange (fun r => exp (r * I) - a) s t x →
      HasArgChange (fun r => (exp (r * I) - a) ^ j) s t (j * x) := by
    rintro s t x ⟨L, hL, hLe, rfl⟩
    exact ⟨fun r => (j : ℂ) * L r, continuousOn_const.mul hL,
      fun r hr => by
        have := hLe r hr; simp only at this ⊢; rw [this, exp_int_mul], by simp [mul_sub]⟩
  refine hasWinding_of_argChange (key hx) (key hy) ?_
  push_cast at he
  linear_combination (j : ℝ) * he

/-- **The winding is the sum of the orders.** -/
theorem hasWinding_sum_order (Z : Finset ℂ) (hZ : ∀ a ∈ Z, ‖a‖ < 1) (m : ℂ → ℤ) {g : ℂ → ℂ}
    (hg : ∀ z ∈ closedBall (0 : ℂ) 1, z ∉ Z →
      ContinuousWithinAt g (closedBall 0 1) z ∧ g z ≠ 0)
    (hm : ∀ a ∈ Z, HasOrder g a (m a)) : HasWinding g (∑ a ∈ Z, m a) := by
  classical
  induction Z using Finset.induction_on generalizing g with
  | empty =>
    simpa using hasWinding_zero_of_forall_ne_zero (g := g)
      (fun z hz => (hg z hz (Finset.notMem_empty z)).1)
      fun z hz => (hg z hz (Finset.notMem_empty z)).2
  | @insert a Z ha ih =>
    have ha1 : ‖a‖ < 1 := hZ a (Finset.mem_insert_self a Z)
    set h : ℂ → ℂ := fun z => g z * (z - a) ^ (-(m a))
    have hp : ∀ z, z ≠ a → ContinuousAt (fun z : ℂ => (z - a) ^ (-(m a))) z ∧
        (z - a) ^ (-(m a)) ≠ 0 := fun z hz =>
      ⟨(continuousAt_id.sub continuousAt_const).zpow₀ _ (Or.inl (sub_ne_zero.2 hz)),
        zpow_ne_zero _ (sub_ne_zero.2 hz)⟩
    have hh : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ a → z ∉ Z →
        ContinuousWithinAt h (closedBall 0 1) z ∧ h z ≠ 0 := fun z hz hza hzZ =>
      ⟨(hg z hz (by simp [hza, hzZ])).1.mul (hp z hza).1.continuousWithinAt,
        mul_ne_zero (hg z hz (by simp [hza, hzZ])).2 (hp z hza).2⟩
    -- near `a` the quotient does not wind
    have hha : HasOrder h a 0 := by
      obtain ⟨R, L, hL, he⟩ := hm a (Finset.mem_insert_self a Z)
      refine ⟨R, fun w => L w + (-(m a) : ℤ) * w, hL.add (by fun_prop), fun w hw => ⟨?_, ?_⟩⟩
      · simp only [h, add_sub_cancel_left, (he w hw).1, exp_add, exp_int_mul]
      · simp only [(he w hw).2]
        push_cast
        ring
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1 (inter_mem
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ha1))
      (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds ha))
    obtain ⟨ε, hw0, hεI⟩ := (hha.eventually_hasWinding.and (Ioo_mem_nhdsGT hρ)).exists
    obtain ⟨hε, hερ⟩ := hεI
    have hin : ∀ z ∈ closedBall a ε, ‖z‖ < 1 ∧ z ∉ Z := fun z hz => by
      have := hρsub (closedBall_subset_ball hερ hz)
      exact ⟨mem_ball_zero_iff.1 this.1, this.2⟩
    have hsph : ∀ z : ℂ, ‖z‖ = 1 → a + ε * z ∈ sphere a ε := fun z hz => by
      simp [hz, abs_of_pos hε]
    have hhs : ContinuousOn h (sphere a ε) := fun z hz =>
      ((hh z (mem_closedBall_zero_iff.2 (hin z (sphere_subset_closedBall hz)).1.le)
        (ne_of_mem_sphere hz hε.ne') (hin z (sphere_subset_closedBall hz)).2).1).mono fun y hy =>
          mem_closedBall_zero_iff.2 (hin y (sphere_subset_closedBall hy)).1.le
    have hcs : ContinuousOn (fun z => h (a + ε * z)) (sphere 0 1) :=
      hhs.comp (by fun_prop) fun z hz => hsph z (mem_sphere_zero_iff_norm.1 hz)
    obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hcs
    obtain ⟨ψ, hψc, hψ0, -, hψe⟩ := FloerAnalysis.DivisorAvoid.exists_extension_of_hasWinding_zero
      (ρ := C + 1) hcs hw0 fun z hz =>
        (hC z (mem_sphere_zero_iff_norm.2 hz)).trans_lt (lt_add_one C)
    set ψa : ℂ → ℂ := fun z => ψ ((z - a) / ε)
    have hψh : ∀ z ∈ sphere a ε, ψa z = h z := fun z hz => by
      rw [mem_sphere, dist_eq_norm] at hz
      simp only [ψa]
      rw [hψe _ (by rw [norm_div, norm_real, Real.norm_of_nonneg hε.le, hz, div_self hε.ne'])]
      congr 1
      field_simp [hε.ne']
      ring
    set g' : ℂ → ℂ := fun z => if z ∈ ball a ε then ψa z else h z
    have hcl : ∀ z ∈ closedBall a ε, g' z = ψa z := fun z hz => by
      by_cases hzb : z ∈ ball a ε
      · exact if_pos hzb
      · exact (if_neg hzb).trans (hψh z (mem_sphere.2 (le_antisymm (mem_closedBall.1 hz)
          (not_lt.1 hzb)))).symm
    have hout : ∀ z ∉ ball a ε, g' z = h z := fun z hz => if_neg hz
    have hg' : ∀ z ∈ closedBall (0 : ℂ) 1, z ∉ Z →
        ContinuousWithinAt g' (closedBall 0 1) z ∧ g' z ≠ 0 := by
      intro z hz hzZ
      constructor
      · refine (ContinuousWithinAt.union (s := closedBall a ε)
          (t := closedBall 0 1 \ ball a ε) ?_ ?_).mono fun y hy => ?_
        · by_cases hza : z ∈ closedBall a ε
          · exact (hψc.comp (by fun_prop)).continuousWithinAt.congr hcl (hcl z hza)
          · exact continuousWithinAt_of_notMem_closure (by rwa [isClosed_closedBall.closure_eq])
        · by_cases hzb : z ∈ ball a ε
          · exact continuousWithinAt_of_notMem_closure fun hc =>
              (closure_minimal (fun y hy => hy.2)  isOpen_ball.isClosed_compl hc) hzb
          · exact ((hh z hz (fun e => hzb (e ▸ mem_ball_self hε)) hzZ).1.mono sdiff_subset).congr
              (fun y hy => hout y hy.2) (hout z hzb)
        · by_cases hyb : y ∈ ball a ε
          · exact Or.inl (ball_subset_closedBall hyb)
          · exact Or.inr ⟨hy, hyb⟩
      · by_cases hzb : z ∈ ball a ε
        · rw [hcl z (ball_subset_closedBall hzb)]
          exact hψ0 _
        · rw [hout z hzb]
          exact (hh z hz (fun e => hzb (e ▸ mem_ball_self hε)) hzZ).2
    have hm' : ∀ b ∈ Z, HasOrder g' b (m b) := fun b hb => by
      have hbε : b ∉ closedBall a ε := fun hbb => (hin b hbb).2 hb
      have hba : b ≠ a := fun e => hbε (e ▸ mem_closedBall_self hε.le)
      have h0 := (hm b (Finset.mem_insert_of_mem hb)).mul (hasOrder_zero_of_ne
        ((eventually_ne_nhds hba).mono fun z hz => (hp z hz).1) (hp b hba).2)
      rw [add_zero] at h0
      refine h0.congr ?_
      filter_upwards [nhdsWithin_le_nhds (isClosed_closedBall.isOpen_compl.mem_nhds hbε)] with z hz
      exact hout z fun hzb => hz (ball_subset_closedBall hzb)
    rw [Finset.sum_insert ha, add_comm]
    refine ((ih (fun b hb => hZ b (Finset.mem_insert_of_mem hb)) hg' hm').mul
      (hasWinding_sub_zpow ha1 (m a))).congr fun z hz => ?_
    have hzb : z ∉ ball a ε := fun hzb => (hin z (ball_subset_closedBall hzb)).1.ne hz
    have hza : z ≠ a := fun e => hzb (e ▸ mem_ball_self hε)
    rw [hout z hzb]
    simp only [h]
    rw [mul_assoc, ← zpow_add₀ (sub_ne_zero.2 hza), neg_add_cancel, zpow_zero, mul_one]

end BorderedFloer.Strips.Adjunction
