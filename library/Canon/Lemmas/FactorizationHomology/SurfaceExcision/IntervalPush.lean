/-
Increasing maps of the line that push a basic interval into a smaller one and fix its end.
-/
import Canon.FactorizationHomology.IntervalOperad
import Canon.Lemmas.FactorizationHomology.PlaneProduct

/-!
# Pushing a basic interval into a smaller one

A basic interval `B` of an interval `J` contains at most one end point of `J`.  An increasing
smooth map of the line with positive derivative can push `B` into a given smaller interval `A`
that contains this end point, and be the identity near it.

* `FactorizationHomology.IntervalOp.exists_push`: the increasing map.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FactorizationHomology

namespace IncreasingMap

/-- An affine map of positive slope is increasing. -/
theorem affine_mem {c : ℝ} (hc : 0 < c) (d : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ => c * x + d) ∧ ∀ x, 0 < deriv (fun x : ℝ => c * x + d) x :=
  ⟨(contDiff_const.mul contDiff_id).add contDiff_const, fun x => by
    have h : HasDerivAt (fun x : ℝ => c * x + d) (c * 1) x :=
      ((hasDerivAt_id x).const_mul c).add_const d
    rw [h.deriv, mul_one]
    exact hc⟩

/-- The affine map `x ↦ c x + d` of positive slope `c`. -/
def affine {c : ℝ} (hc : 0 < c) (d : ℝ) : IncreasingMap :=
  ⟨fun x => c * x + d, affine_mem hc d⟩

/-- An increasing map conjugated by the reflection of the line is increasing. -/
theorem reflect_mem (a : IncreasingMap) :
    ContDiff ℝ ∞ (fun x : ℝ => -a (-x)) ∧ ∀ x, 0 < deriv (fun x : ℝ => -a (-x)) x :=
  ⟨(a.contDiff.comp contDiff_neg).neg, fun x => by
    have h : HasDerivAt (fun x : ℝ => -a (-x)) (-(deriv a (-x) * -1)) x :=
      ((a.hasDerivAt (-x)).comp x (hasDerivAt_neg x)).neg
    rw [h.deriv, mul_neg_one, neg_neg]
    exact a.deriv_pos _⟩

/-- The increasing map `x ↦ -a (-x)`. -/
def reflect (a : IncreasingMap) : IncreasingMap :=
  ⟨fun x => -a (-x), reflect_mem a⟩

/-- For `a < b` there is an increasing map of the line with all its values in `(a, b)`. -/
theorem exists_range_subset_Ioo {a b : ℝ} (hab : a < b) :
    ∃ ψ : IncreasingMap, ∀ x, ψ x ∈ Ioo a b := by
  refine ⟨(exp.comp negExp).comp (affine (sub_pos.2 hab) b), fun x => ?_⟩
  have h1 := exp_comp_negExp_gt x
  have h2 := exp_comp_negExp_lt x
  change (b - a) * exp.comp negExp x + b ∈ Ioo a b
  rw [mem_Ioo]
  constructor <;> nlinarith

/-- For `m < b` there is an increasing map of the line with its values below `b` that is the
identity near `m`. -/
theorem exists_lt_eventuallyEq {m b : ℝ} (hmb : m < b) :
    ∃ ψ : IncreasingMap, (∀ x, ψ x < b) ∧ ∀ᶠ x in 𝓝 m, ψ x = x := by
  have hc : 0 < (b - m) / 3 := by linarith
  refine ⟨(affine (inv_pos.2 hc) (-(m + (b - m) / 3) * ((b - m) / 3)⁻¹)).comp
    (squeeze.comp (affine hc (m + (b - m) / 3))), fun x => ?_, ?_⟩
  · simp only [comp_apply]
    have h := mul_lt_mul_of_pos_left
      (squeeze_lt (affine (inv_pos.2 hc) (-(m + (b - m) / 3) * ((b - m) / 3)⁻¹) x)) hc
    change (b - m) / 3 * _ + (m + (b - m) / 3) < b
    linarith
  · filter_upwards [Iio_mem_nhds (show m < m + (b - m) / 3 by linarith)] with x hx
    simp only [comp_apply]
    change (b - m) / 3 * squeeze (((b - m) / 3)⁻¹ * x + -(m + (b - m) / 3) * ((b - m) / 3)⁻¹) +
      (m + (b - m) / 3) = x
    have hle : ((b - m) / 3)⁻¹ * x + -(m + (b - m) / 3) * ((b - m) / 3)⁻¹ ≤ 0 := by
      have : ((b - m) / 3)⁻¹ * (x - (m + (b - m) / 3)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hc.le) (by linarith [mem_Iio.1 hx])
      linarith
    rw [squeeze_of_nonpos hle]
    generalize hc' : (b - m) / 3 = c at hc
    field_simp
    ring

/-- For `b < m` there is an increasing map of the line with its values above `b` that is the
identity near `m`. -/
theorem exists_gt_eventuallyEq {m b : ℝ} (hbm : b < m) :
    ∃ ψ : IncreasingMap, (∀ x, b < ψ x) ∧ ∀ᶠ x in 𝓝 m, ψ x = x := by
  obtain ⟨ψ, h1, h2⟩ := exists_lt_eventuallyEq (neg_lt_neg hbm)
  refine ⟨reflect ψ, fun x => lt_neg.1 (h1 (-x)), ?_⟩
  filter_upwards [(continuous_neg.tendsto m).eventually h2] with x hx
  change -ψ (-x) = x
  rw [hx, neg_neg]

end IncreasingMap

namespace IntervalOp

/-- A point of an interval `J` outside its interior is a least or a greatest element of `J`. -/
theorem isLeast_or_isGreatest_of_notMem_interior {J : Set ℝ} (hJ : J.OrdConnected) {x : ℝ}
    (hx : x ∈ J) (hxi : x ∉ interior J) : IsLeast J x ∨ IsGreatest J x := by
  by_contra h
  rw [not_or] at h
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ J, y < x := by
    by_contra h'
    push Not at h'
    exact h.1 ⟨hx, h'⟩
  obtain ⟨z, hz, hxz⟩ : ∃ z ∈ J, x < z := by
    by_contra h'
    push Not at h'
    exact h.2 ⟨hx, h'⟩
  exact hxi (mem_interior.2 ⟨Ioo y z, fun w hw => hJ.out hy hz ⟨hw.1.le, hw.2.le⟩, isOpen_Ioo,
    hyx, hxz⟩)

/-- A basic interval `B` of an interval `J` can be pushed, by an increasing map that is the
identity near the end point of `J` in `B`, into any interval `A ⊆ B` with more than one point
that contains this end point. -/
theorem exists_push {J A B : Set ℝ} (hJ : J.OrdConnected) (hB : IsBasic J B)
    (hA : A.OrdConnected) (hA2 : A.Nontrivial) (hAB : A ⊆ B)
    (hend : ∀ x ∈ B, x ∉ interior J → x ∈ A) :
    ∃ ψ : IncreasingMap, (∀ x ∈ B, ψ x ∈ A) ∧
      ∀ x ∈ B, x ∉ interior J → ∀ᶠ y in 𝓝 x, ψ y = y := by
  obtain ⟨a, ha, b, hb, hab⟩ := hA2.exists_lt
  by_cases h : ∃ m ∈ B, m ∉ interior J
  · obtain ⟨m, hmB, hmi⟩ := h
    have hmA := hend m hmB hmi
    have huniq : ∀ x ∈ B, x ∉ interior J → x = m := by
      intro x hx hxi
      have key : ∀ y z, IsLeast J y → IsGreatest J z → y ∈ B → z ∈ B → False := by
        intro y z hy hz hyB hzB
        have hBJ : B = J := hB.1.antisymm fun w hw => hB.2.2.1.out hyB hzB ⟨hy.2 hw, hz.2 hw⟩
        have hJ' : J = Icc y z := Subset.antisymm (fun w hw => ⟨hy.2 hw, hz.2 hw⟩)
          (hJ.out hy.1 hz.1)
        exact hB.2.2.2.2 (by rw [hBJ, hJ']; exact isCompact_Icc)
      rcases isLeast_or_isGreatest_of_notMem_interior hJ (hB.1 hx) hxi with h1 | h1 <;>
        rcases isLeast_or_isGreatest_of_notMem_interior hJ (hB.1 hmB) hmi with h2 | h2
      · exact h1.unique h2
      · exact (key x m h1 h2 hx hmB).elim
      · exact (key m x h2 h1 hmB hx).elim
      · exact h1.unique h2
    have finish_ : ∀ ψ : IncreasingMap, (∀ x ∈ B, ψ x ∈ A) → (∀ᶠ y in 𝓝 m, ψ y = y) →
        ∃ ψ : IncreasingMap, (∀ x ∈ B, ψ x ∈ A) ∧
          ∀ x ∈ B, x ∉ interior J → ∀ᶠ y in 𝓝 x, ψ y = y :=
      fun ψ h1 h2 => ⟨ψ, h1, fun x hx hxi => huniq x hx hxi ▸ h2⟩
    rcases isLeast_or_isGreatest_of_notMem_interior hJ (hB.1 hmB) hmi with hm | hm
    · have hmb : m < b := (hm.2 (hB.1 (hAB ha))).trans_lt hab
      obtain ⟨ψ, h1, h2⟩ := IncreasingMap.exists_lt_eventuallyEq hmb
      refine finish_ ψ (fun x hx => hA.out hmA hb ⟨?_, (h1 x).le⟩) h2
      rw [← h2.self_of_nhds]
      exact ψ.strictMono.monotone (hm.2 (hB.1 hx))
    · have ham : a < m := hab.trans_le (hm.2 (hB.1 (hAB hb)))
      obtain ⟨ψ, h1, h2⟩ := IncreasingMap.exists_gt_eventuallyEq ham
      refine finish_ ψ (fun x hx => hA.out ha hmA ⟨(h1 x).le, ?_⟩) h2
      rw [← h2.self_of_nhds]
      exact ψ.strictMono.monotone (hm.2 (hB.1 hx))
  · obtain ⟨ψ, hψ⟩ := IncreasingMap.exists_range_subset_Ioo hab
    exact ⟨ψ, fun x _ => hA.out ha hb ⟨(hψ x).1.le, (hψ x).2.le⟩,
      fun x hx hxi => absurd ⟨x, hx, hxi⟩ h⟩

end IntervalOp

end FactorizationHomology
