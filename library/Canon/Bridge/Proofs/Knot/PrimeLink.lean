/-
Prime links of the sphere and prime links of period one.
-/
import Canon.Bridge.Proofs.Knot.PlaneSumLink
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Knot.PrimeLink
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Prime links of the sphere and prime links of period one

A link of period one is decomposed by a plane that it meets in two points. Its normal form, in
which both summands follow the unit circle next to the plane, is a sum position in the sense of
`Knot.IsSumPosition`. So a link of `ℝ³` that represents a prime link of the sphere is prime after
passing to period one.

## Main results

* `Knot.isSumPosition_of_isNormalForm`
* `Knot.Link.isPrime_toPeriodOne`
-/

noncomputable section

open scoped Manifold
open Real

namespace Knot

/-- A plane sum of knots in normal form, run with period `2π`, is in sum position. -/
theorem isSumPosition_of_isNormalForm {A B L : Canon.Knot} {δ : ℝ}
    (h : Canon.Tie.IsNormalForm A B L δ) :
    IsSumPosition (fun t => A.curve ((2 * π)⁻¹ * t)) (fun t => B.curve ((2 * π)⁻¹ * t))
      (fun t => L.curve ((2 * π)⁻¹ * t)) := by
  have hp := pi_pos
  have hδ := h.pos
  have hδ8 := h.le_eighth
  set r : ℝ → ℝ := fun t => ‖(((2 * π)⁻¹ * t : ℝ) : UnitAddCircle)‖ with hr
  have hr2 : ∀ t, r t ≤ 1 / 2 := fun t => by
    simpa [hr] using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero
      (x := (((2 * π)⁻¹ * t : ℝ) : UnitAddCircle))
  have hcirc : ∀ t, Canon.Knot.unknot.curve ((2 * π)⁻¹ * t) = !₂[cos t, sin t, 0] := fun t => by
    rw [Canon.Knot.unknot_curve, mul_inv_cancel_left₀ (by positivity)]
  have hcos : ∀ t, cos t = cos (2 * π * r t) := fun t => by
    rw [hr, ← Canon.Knot.circle_curve_zero, hcirc]
    simp
  have hneg : ∀ t, cos t < 0 → 1 / 4 < r t := fun t ht => by
    by_contra! hle
    have := cos_nonneg_of_mem_Icc (x := 2 * π * r t)
      ⟨by nlinarith [norm_nonneg (((2 * π)⁻¹ * t : ℝ) : UnitAddCircle)], by nlinarith⟩
    linarith [hcos t]
  have hpos : ∀ t, 0 < cos t → r t < 1 / 4 := fun t ht => by
    by_contra! hle
    have := cos_nonpos_of_pi_div_two_le_of_le (x := 2 * π * r t) (by nlinarith)
      (by nlinarith [hr2 t])
    linarith [hcos t]
  have hnn : ∀ t, 0 ≤ cos t → r t ≤ 1 / 4 := fun t ht => by
    by_contra! hlt
    have := cos_neg_of_pi_div_two_lt_of_lt (x := 2 * π * r t) (by nlinarith)
      (by nlinarith [hr2 t])
    linarith [hcos t]
  have hnp : ∀ t, cos t ≤ 0 → 1 / 4 ≤ r t := fun t ht => by
    by_contra! hlt
    have := cos_pos_of_mem_Ioo (x := 2 * π * r t)
      ⟨by nlinarith [norm_nonneg (((2 * π)⁻¹ * t : ℝ) : UnitAddCircle)], by nlinarith⟩
    linarith [hcos t]
  refine ⟨⟨cos (2 * π * (1 / 4 + δ)), ?_, fun t ht => ?_, fun t ht => ?_⟩,
    ⟨cos (2 * π * (1 / 4 - δ)), ?_, fun t ht => ?_, fun t ht => ?_⟩, fun t ht => ?_,
    fun t ht => ?_⟩
  · exact cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
  · rw [← hcirc]
    refine h.left_circle _ ?_
    by_contra! hlt
    have := cos_le_cos_of_nonneg_of_le_pi (x := 2 * π * (1 / 4 + δ)) (y := 2 * π * r t)
      (by positivity) (by nlinarith [hr2 t]) (by nlinarith)
    linarith [hcos t]
  · exact h.left_neg _ (hneg t ht)
  · exact cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  · rw [← hcirc]
    refine h.right_circle _ ?_
    by_contra! hlt
    have := cos_le_cos_of_nonneg_of_le_pi (x := 2 * π * r t) (y := 2 * π * (1 / 4 - δ))
      (by positivity) (by nlinarith) (by nlinarith)
    linarith [hcos t]
  · exact h.right_pos _ (hpos t ht)
  · exact h.eq_right _ (hnn t ht)
  · exact h.eq_left _ (hnp t ht)

namespace Link

variable {n : ℕ}

/-- Every decomposition of a link of period one as a connected sum comes from one of a link of
period `2π` isotopic to it. -/
theorem exists_isConnectedSum_of_toPeriodOne
    {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {A B : Canon.Link}
    (h : Canon.Link.IsConnectedSum A B M.toPeriodOne) :
    ∃ (n₁ n₂ : ℕ) (l₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁)
      (l₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂)
      (l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      A.IsIsotopic l₁.toPeriodOne ∧ B.IsIsotopic l₂.toPeriodOne ∧ M.IsotopicB l ∧
        l₁.IsConnectedSum l₂ l := by
  obtain ⟨M₁, M₂, M', hA, hB, hM', hsum⟩ := h
  obtain ⟨N₁, N₂, N, i₁, i₂, i, δ, hN₁, hN₂, hN, hnf, h₁, h₂, hcov⟩ :=
    Canon.Link.exists_normalForm_of_isPlaneSum hsum
  obtain ⟨e, he⟩ := exists_isotopicB_ofPeriodOne (hM'.trans hN)
  refine ⟨_, _, ofPeriodOne N₁ (Equiv.refl _), ofPeriodOne N₂ (Equiv.refl _), ofPeriodOne N e,
    ?_, ?_, he, _, _, _, i₁, i₂, e.symm i, .refl _, .refl _, .refl _, ?_, fun k hk => ?_,
    fun k hk => ?_, fun j hj => ?_⟩
  · rw [toPeriodOne_ofPeriodOne]
    exact hA.trans hN₁
  · rw [toPeriodOne_ofPeriodOne]
    exact hB.trans hN₂
  · convert isSumPosition_of_isNormalForm hnf using 1 <;>
      exact funext fun t => by simp [Canon.Link.componentKnot_curve]
  · obtain ⟨hside, j, hj, hjk⟩ := h₁ k hk
    refine ⟨fun t => hside _, e.symm j, fun hh => hj (e.symm.injective hh), funext fun t => ?_⟩
    simp [hjk]
  · obtain ⟨hside, j, hj, hjk⟩ := h₂ k hk
    refine ⟨fun t => hside _, e.symm j, fun hh => hj (e.symm.injective hh), funext fun t => ?_⟩
    simp [hjk]
  · rcases hcov (e j) (fun hh => hj (by simp [← hh])) with ⟨k, hk, hkj⟩ | ⟨k, hk, hkj⟩
    · exact Or.inl ⟨k, hk, funext fun t => by simp [hkj]⟩
    · exact Or.inr ⟨k, hk, funext fun t => by simp [hkj]⟩

/-- A link of `ℝ³` that represents a prime link of the sphere with at least one component is
prime after passing to period one. -/
theorem isPrime_toPeriodOne {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hn : n ≠ 0) (hL : L.IsPrime)
    (hM : M.toSphere.UnorientedEquivalent L) : M.toPeriodOne.IsPrime := by
  refine ⟨hn, ?_, fun A B hAB => ?_⟩
  · rintro ⟨htriv, hn12⟩
    refine hL.1 ⟨?_, ?_, hM.symm.trans
      (unorientedEquivalent_toSphere_iff.2 (isUnlink_toPeriodOne_iff.1 htriv))⟩ <;>
    · rw [toPeriodOne_numComponents] at hn12
      omega
  · obtain ⟨n₁, n₂, l₁, l₂, l, hA, hB, hl, hsum⟩ := exists_isConnectedSum_of_toPeriodOne hAB
    have key : ∀ {m : ℕ} (C : Canon.Link) (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
        C.IsIsotopic k.toPeriodOne → m = 1 ∧ k.UnorientedEquivalent (trivialLink m) →
          C.IsUnknot := by
      rintro m C k hC ⟨rfl, hk⟩
      exact hC.isIsotopicUnoriented.trans (isUnlink_toPeriodOne_iff.2 hk)
    exact (hL.2 n₁ n₂ l₁ l₂ l
      ((unorientedEquivalent_toSphere_iff.2 hl.symm.equivalent.unorientedEquivalent).trans hM)
      hsum).imp (key A l₁ hA) (key B l₂ hB)

end Link

end Knot
