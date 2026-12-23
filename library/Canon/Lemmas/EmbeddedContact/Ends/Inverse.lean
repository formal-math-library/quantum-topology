/-
Inverses of maps that are exponentially close to a translation.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Composition

/-!
# Maps exponentially close to a translation

A map of height and angle that differs from a translation of the height by a function that decays
exponentially has an inverse far out, which differs from the inverse translation by such a function.

## Main results

* `EmbeddedContact.Ends.HasDecay.exists_openPartialHomeomorph`
-/

open Filter Topology Asymptotics Set
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {δ a₀ : ℝ} {φ : ℝ × ℝ → ℝ × ℝ}

theorem HasDecay.eventually_contDiffAt_add (h : HasDecay δ fun z => φ z - (z + (a₀, 0))) :
    ∀ᶠ z in comap Prod.fst atTop, ContDiffAt ℝ ∞ φ z :=
  h.eventually_contDiffAt.mono fun _ hz =>
    (hz.add (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq
      (.of_forall fun y => (sub_add_cancel (φ y) (y + (a₀, 0))).symm)

/-- Far out a map close to a translation approximates the identity. -/
theorem HasDecay.exists_approximatesLinearOn (hδ : 0 < δ)
    (h : HasDecay δ fun z => φ z - (z + (a₀, 0))) (s₀ : ℝ) :
    ∃ s₁ ≥ s₀, (∀ z : ℝ × ℝ, s₁ < z.1 → ContDiffAt ℝ ∞ φ z ∧ IsUnit (fderiv ℝ φ z)) ∧
      ApproximatesLinearOn φ (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ)
        {z | s₁ < z.1} 2⁻¹ := by
  have h1 : Tendsto (fderiv ℝ φ) (comap Prod.fst atTop) (𝓝 1) := by
    simpa using (h.fderiv_sub_one.tendsto hδ).add_const 1
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (eventually_comap.1
    (((h1.eventually (Metric.closedBall_mem_nhds _ (half_pos one_pos))).and
      (h1.eventually (Units.isOpen.mem_nhds isUnit_one))).and
      (h.eventually_contDiffAt_add.and (eventually_lt_fst s₀))))
  refine ⟨s₁, (hs₁ s₁ le_rfl (s₁, 0) rfl).2.2.le, fun z hz =>
    ⟨(hs₁ z.1 hz.le z rfl).2.1, (hs₁ z.1 hz.le z rfl).1.2⟩, fun z hz z' hz' => ?_⟩
  refine (((convex_Ioi s₁).is_linear_preimage ⟨fun _ _ => rfl, fun _ _ => rfl⟩ :
    Convex ℝ (Prod.fst ⁻¹' Ioi s₁)).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy => (hs₁ y.1 (le_of_lt hy) y rfl).2.1.differentiableAt (by simp))
    (fun y hy => mem_closedBall_iff_norm.1 (hs₁ y.1 (le_of_lt hy) y rfl).1.1) hz' hz).trans_eq
      (by simp)

/-- A map close to a translation takes every value far out. -/
theorem HasDecay.eventually_exists_eq (hδ : 0 < δ) (h : HasDecay δ fun z => φ z - (z + (a₀, 0)))
    (s₀ : ℝ) : ∀ᶠ y in comap Prod.fst atTop, ∃ z : ℝ × ℝ, s₀ < z.1 ∧ φ z = y := by
  obtain ⟨s₁, hs, -, ha⟩ := h.exists_approximatesLinearOn hδ s₀
  obtain ⟨s₂, hs₂⟩ := eventually_atTop.1 (eventually_comap.1 (((h.tendsto hδ).eventually
    (Metric.closedBall_mem_nhds _ (half_pos one_pos))).and (eventually_lt_fst (s₁ + 1))))
  filter_upwards [eventually_lt_fst (s₂ + a₀)] with y hy
  obtain ⟨h1, h2⟩ := hs₂ (y - (a₀, 0)).1 (by simp only [Prod.fst_sub]; linarith) _ rfl
  have hb (z : ℝ × ℝ) (hz : z ∈ Metric.closedBall (y - (a₀, 0)) 1) : s₁ < z.1 := by
    have h3 := (norm_fst_le _).trans (mem_closedBall_iff_norm.1 hz)
    rw [Real.norm_eq_abs, abs_le, Prod.fst_sub] at h3
    linarith
  obtain ⟨z, hz, hzy⟩ := ha.surjOn_closedBall_of_nonlinearRightInverse
    (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).toNonlinearRightInverse zero_le_one hb (a := y) (by
      have h3 := mem_closedBall_iff_norm.1 h1
      rw [sub_add_cancel, sub_zero] at h3
      rw [mem_closedBall_iff_norm']
      refine h3.trans_eq ?_
      simp [ContinuousLinearEquiv.toNonlinearRightInverse]
      norm_num)
  exact ⟨z, hs.trans_lt (hb z hz), hzy⟩

/-- **The inverse** of a map close to a translation of the height is close to the inverse
translation. -/
theorem HasDecay.exists_openPartialHomeomorph (hδ : 0 < δ)
    (h : HasDecay δ fun z => φ z - (z + (a₀, 0))) (s₀ : ℝ) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ), ⇑e = φ ∧ (∃ s₁ ≥ s₀, e.source = {z | s₁ < z.1}) ∧
      (∀ᶠ y in comap Prod.fst atTop, y ∈ e.target) ∧
        HasDecay δ fun y => e.symm y - (y - (a₀, 0)) := by
  obtain ⟨s₁, hs, hd, ha⟩ := h.exists_approximatesLinearOn hδ s₀
  let e := ha.toOpenPartialHomeomorph φ _ (.inr (by
    simpa using two_inv_lt_one)) (isOpen_lt_fst s₁)
  have he : ∀ᶠ y in comap Prod.fst atTop, y ∈ e.target := h.eventually_exists_eq hδ s₁
  obtain ⟨s₂, hs₂⟩ := eventually_atTop.1 (eventually_comap.1 he)
  have hsm : ContDiffOn ℝ ∞ (fun y => e.symm y - (y - (a₀, 0))) {y | s₂ < y.1} := fun y hy => by
    have h1 : y ∈ e.target := hs₂ y.1 (le_of_lt hy) y rfl
    obtain ⟨h2, u, hu⟩ := hd (e.symm y) (e.map_target h1)
    have h3 : HasFDerivAt e (ContinuousLinearEquiv.unitsEquiv ℝ (ℝ × ℝ) u : ℝ × ℝ →L[ℝ] ℝ × ℝ)
      (e.symm y) := (h2.differentiableAt (by simp)).hasFDerivAt.congr_fderiv hu.symm
    exact ((e.contDiffAt_symm h1 h3 h2).sub (contDiffAt_id.sub contDiffAt_const)).contDiffWithinAt
  refine ⟨e, rfl, ⟨s₁, hs, rfl⟩, he, .of_comp hδ h (h.eventually_exists_eq hδ) hsm
    (h.neg.congr ?_)⟩
  filter_upwards [eventually_lt_fst s₁] with z hz
  have h1 : e.symm (φ z) = z := e.left_inv hz
  rw [h1]
  abel

end EmbeddedContact.Ends
