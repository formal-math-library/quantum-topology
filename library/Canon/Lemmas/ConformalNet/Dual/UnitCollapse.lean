/-
The collapses used for fusions with identity defects.
-/
import Canon.ConformalNet.Adjunction
import Canon.Lemmas.ConformalNet.Collapse
import Canon.Lemmas.ConformalNet.Dual.CircleDiffeo
import Canon.Lemmas.ConformalNet.Dual.CollapseSector

/-!
# Collapses for fusions with identity defects

A left collapse, centred anew, collapses the white segment of length `2/3` that fusion with an
identity defect puts in, and a right collapse the black one. To realise such a fusion a vacuum
circle is glued along the arc `[1/3, 5/3]`; the remaining arc `[-7/3, 1/3]` is brought onto the
gluing interval by a diffeomorphism of the circle whose upper part is a collapse.

## Main results

* `ConformalNet.isPadCollapse_of_isLeftCollapse`, `isPadCollapse_of_isRightCollapse`.
* `ConformalNet.exists_gluing_collapse`: the diffeomorphism of the circle and its collapse.
-/

open Set
open scoped ContDiff Topology NNReal

noncomputable section

namespace ConformalNet

/-- The length of the segment put in by fusion with an identity defect. -/
def unitGap : ℝ≥0 := ⟨2 / 3, by norm_num⟩

/-- The length of that segment, as a real number. -/
theorem coe_unitGap : (unitGap : ℝ) = 2 / 3 := rfl

/-- A collapse read about the colour change of the other side. -/
theorem IsPadCollapse.mirror {a b : ℝ≥0} {c : ℝ → ℝ} (hc : IsPadCollapse a b c) :
    IsPadCollapse b a fun x => -c (-x) where
  contDiff := (hc.contDiff.comp contDiff_neg).neg
  deriv_pos x := by
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    exact hc.deriv_pos _
  eq_self_near := by
    obtain ⟨ε, hε, h⟩ := hc.eq_self_near
    exact ⟨ε, hε, fun x hx => by rw [h (-x) (by rwa [abs_neg]), neg_neg]⟩
  apply_of_le x hx := by
    rw [hc.apply_of_ge (-x) (by linarith)]
    ring
  apply_of_ge x hx := by
    rw [hc.apply_of_le (-x) (by linarith)]
    ring

/-- A left collapse collapses a white segment of length `2/3`. -/
theorem isPadCollapse_of_isLeftCollapse {Φ : ℝ → ℝ} (hΦ : Sector.IsLeftCollapse Φ) :
    IsPadCollapse unitGap 0 fun x => Φ (x + 1 / 3) := by
  obtain ⟨hΦs, hΦd, ε, hε, hlo, hhi⟩ := hΦ
  refine ⟨hΦs.comp (contDiff_id.add contDiff_const), fun x => ?_, ⟨ε, hε, fun x hx => ?_⟩,
    fun x hx => ?_, fun x hx => ?_⟩
  · rw [deriv_comp_add_const]
    exact hΦd _
  · rw [hhi _ (by linarith [(abs_lt.1 hx).1])]
    ring
  · rw [coe_unitGap] at hx ⊢
    rw [hlo _ (by linarith)]
    ring
  · rw [NNReal.coe_zero] at hx ⊢
    rw [hhi _ (by linarith)]
    ring

/-- A right collapse collapses a black segment of length `2/3`. -/
theorem isPadCollapse_of_isRightCollapse {Φ : ℝ → ℝ} (hΦ : Sector.IsRightCollapse Φ) :
    IsPadCollapse 0 unitGap fun x => Φ (x - 1 / 3) := by
  have h := (isPadCollapse_of_isLeftCollapse hΦ).mirror
  simp only [neg_neg, neg_add, ← sub_eq_add_neg] at h
  exact h

/-- **The diffeomorphism of a gluing.** A diffeomorphism of the circle is affine from `[1, 3]`
onto the gluing arc, and on the rest of the upper half is inverse to a collapse that is the
identity from `-2/3` on. -/
theorem exists_gluing_collapse : ∃ Φ c : ℝ → ℝ, IsCircleDiffeo Φ ∧ IsPadCollapse unitGap 0 c ∧
    (∀ y, -(2 / 3) ≤ y → c y = y) ∧ (∀ t ∈ Icc (1 : ℝ) 3, Φ t = (2 * t - 1) / 3) ∧
      ∀ x ∈ Icc (-1 : ℝ) (1 / 3), Φ (3 / 2 * (c (x - 2 / 3) + 1)) = x := by
  obtain ⟨Ψ, hΨs, hΨd, ε, hε, hlo, hhi⟩ := Sector.exists_isLeftCollapse
  have hmono : StrictMono Ψ := strictMono_of_deriv_pos hΨd
  let c : ℝ → ℝ := fun y => Ψ (y + 1) - 2 / 3
  have hc : IsPadCollapse unitGap 0 c := by
    refine ⟨(hΨs.comp (contDiff_id.add contDiff_const)).sub contDiff_const, fun x => ?_,
      ⟨2 / 3, by norm_num, fun x hx => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
    · show 0 < deriv (fun y => Ψ (y + 1) - 2 / 3) x
      rw [deriv_sub_const, deriv_comp_add_const]
      exact hΨd _
    · show Ψ (x + 1) - 2 / 3 = x
      rw [hhi _ (by linarith [(abs_lt.1 hx).1])]
      ring
    · rw [coe_unitGap] at hx ⊢
      show Ψ (x + 1) - 2 / 3 = _
      rw [hlo _ (by linarith)]
      ring
    · rw [NNReal.coe_zero] at hx ⊢
      show Ψ (x + 1) - 2 / 3 = _
      rw [hhi _ (by linarith)]
      ring
  let h : ℝ → ℝ := fun x => Ψ (Ψ (x + 4 / 3) - 2 / 3) + 1 / 3
  have hs : ContDiff ℝ ∞ h :=
    (hΨs.comp ((hΨs.comp (contDiff_id.add contDiff_const)).sub contDiff_const)).add contDiff_const
  have hd : ∀ x, 0 < deriv h x := fun x => by
    have e := ((((hΨs.differentiable (by simp)) (x + 4 / 3)).hasDerivAt.comp_add_const x (4 / 3)
      ).sub_const (2 / 3))
    have e' := (((hΨs.differentiable (by simp)) (Ψ (x + 4 / 3) - 2 / 3)).hasDerivAt.comp x e
      ).add_const (1 / 3)
    rw [show deriv h x = _ from e'.deriv]
    exact mul_pos (hΨd _) (hΨd _)
  have hleft : ∀ x, x < -2 + ε → h x = x + 5 / 3 := fun x hx => by
    show Ψ (Ψ (x + 4 / 3) - 2 / 3) + 1 / 3 = _
    rw [hlo (x + 4 / 3) (by linarith), hlo _ (by linarith)]
    ring
  have hright : ∀ x, -1 ≤ x → h x = c (x - 2 / 3) + 1 := fun x hx => by
    show Ψ (Ψ (x + 4 / 3) - 2 / 3) + 1 / 3 = Ψ (x - 2 / 3 + 1) - 2 / 3 + 1
    rw [hhi (x + 4 / 3) (by linarith), show x + 4 / 3 - 1 / 3 - 2 / 3 = x - 2 / 3 + 1 by ring]
    ring
  have hfar : ∀ x, 0 ≤ x → h x = x + 1 / 3 := fun x hx => by
    rw [hright x (by linarith), show c (x - 2 / 3) = Ψ (x - 2 / 3 + 1) - 2 / 3 from rfl,
      hhi _ (by linarith)]
    ring
  let G : ℝ → ℝ := fun x =>
    3 / 2 * h (x - 4 * (⌊(x + 7 / 3) / 4⌋ : ℤ)) + 4 * (⌊(x + 7 / 3) / 4⌋ : ℤ)
  have hloc : ∀ x, ∀ k : ℤ, -7 / 3 - 1 / 3 < x - 4 * (k : ℝ) → x - 4 * (k : ℝ) < 5 / 3 + 1 / 3 →
      G x = 3 / 2 * h (x - 4 * (k : ℝ)) + 4 * (k : ℝ) := fun x k h₁ h₂ => by
    show 3 / 2 * h (x - 4 * (⌊(x + 7 / 3) / 4⌋ : ℤ)) + 4 * (⌊(x + 7 / 3) / 4⌋ : ℤ) = _
    have f₁ := Int.floor_le ((x + 7 / 3) / 4)
    have f₂ := Int.lt_floor_add_one ((x + 7 / 3) / 4)
    generalize ⌊(x + 7 / 3) / 4⌋ = m at f₁ f₂ ⊢
    have e₁ : (k : ℝ) < ((m + 2 : ℤ) : ℝ) := by push_cast; linarith
    have e₂ : (m : ℝ) < ((k + 2 : ℤ) : ℝ) := by push_cast; linarith
    rcases (show m = k ∨ m = k + 1 ∨ m + 1 = k by
      have := Int.cast_lt.1 e₁; have := Int.cast_lt.1 e₂; omega) with e | e | e
    · rw [e]
    · subst e
      push_cast at f₁ f₂ ⊢
      rw [hfar (x - 4 * (k : ℝ)) (by linarith), hleft (x - 4 * ((k : ℝ) + 1)) (by linarith)]
      ring
    · subst e
      push_cast at f₁ f₂ h₁ h₂ ⊢
      rw [hfar (x - 4 * (m : ℝ)) (by linarith), hleft (x - 4 * ((m : ℝ) + 1)) (by linarith)]
      ring
  have hev : ∀ x, ∃ k : ℤ, G =ᶠ[𝓝 x] fun y => 3 / 2 * h (y - 4 * (k : ℝ)) + 4 * (k : ℝ) :=
    fun x => by
    refine ⟨⌊(x + 7 / 3) / 4⌋, ?_⟩
    have f₁ := Int.floor_le ((x + 7 / 3) / 4)
    have f₂ := Int.lt_floor_add_one ((x + 7 / 3) / 4)
    filter_upwards [eventually_gt_nhds (show x - 1 / 3 < x by linarith),
      eventually_lt_nhds (show x < x + 1 / 3 by linarith)] with y hy hy'
    exact hloc y _ (by linarith) (by linarith)
  have hG : IsCircleDiffeo G := by
    refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_, fun x => ?_⟩
    · obtain ⟨k, hk⟩ := hev x
      exact ((contDiff_const.mul (hs.comp (contDiff_id.sub contDiff_const))).add
        contDiff_const).contDiffAt.congr_of_eventuallyEq hk
    · obtain ⟨k, hk⟩ := hev x
      rw [hk.deriv_eq, deriv_add_const, deriv_const_mul_field, deriv_comp_sub_const]
      exact mul_pos (by norm_num) (hd _)
    · show 3 / 2 * h (x + 4 - 4 * (⌊(x + 4 + 7 / 3) / 4⌋ : ℤ)) + _ = _
      rw [show (x + 4 + 7 / 3) / 4 = (x + 7 / 3) / 4 + 1 by ring, Int.floor_add_one]
      push_cast
      rw [show x + 4 - 4 * ((⌊(x + 7 / 3) / 4⌋ : ℝ) + 1) = x - 4 * (⌊(x + 7 / 3) / 4⌋ : ℝ) by ring]
      simp only [G]
      ring
  obtain ⟨Φ, hΦ, hl, -⟩ := hG.exists_inverse
  refine ⟨Φ, c, hΦ, hc, fun y hy => ?_, fun t ht => ?_, fun x hx => ?_⟩
  · show Ψ (y + 1) - 2 / 3 = y
    rw [hhi _ (by linarith)]
    ring
  · have e := hloc ((2 * t - 1) / 3) 0 (by push_cast; linarith [ht.1])
      (by push_cast; linarith [ht.2])
    rw [Int.cast_zero, mul_zero, sub_zero, add_zero, hfar _ (by linarith [ht.1]),
      show 3 / 2 * ((2 * t - 1) / 3 + 1 / 3) = t by ring] at e
    nth_rewrite 1 [← e]
    exact hl _
  · have e := hloc x 0 (by push_cast; linarith [hx.1]) (by push_cast; linarith [hx.2])
    rw [Int.cast_zero, mul_zero, sub_zero, add_zero, hright x hx.1] at e
    rw [← e]
    exact hl _

end ConformalNet
