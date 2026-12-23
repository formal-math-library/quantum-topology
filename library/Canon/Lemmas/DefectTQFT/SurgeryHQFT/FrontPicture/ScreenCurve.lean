/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Branches

/-!
# Branches along curves of the screen

A ribbon of a diagram follows a curve of the screen when, by a strictly monotone change of time,
it is seen as the curve up to positive scales and a shift.  Then a stretch of the curve with
monotone height is a branch, it points as the curve climbs, and a nondegenerate extreme of the
height of the curve is one of the ribbon.

## Main definitions

* `RibbonGraphB.Diagram.FollowsCurve`: a ribbon follows a curve.
* `RibbonGraphB.Diagram.FollowsCurve.branch`: the branch of a stretch.

## Main results

* `RibbonGraphB.Diagram.FollowsCurve.branch_sign`: its direction.
* `RibbonGraphB.Diagram.FollowsCurve.iteratedDeriv_ne_zero`: nondegenerate extremes.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- How a ribbon is seen as a curve of the screen: by the times `time`, forwards or backwards on
the parameters of `dom`, with the scales `scale` about `centre`. -/
structure FollowsCurve (D : Diagram A B) (γ : ℝ → ℝ × ℝ) (dom : Set ℝ) where
  /-- The ribbon. -/
  ribbon : Fin D.graph.ribbons
  /-- The time of a parameter. -/
  time : ℝ → ℝ
  /-- Whether the times increase. -/
  forward : Bool
  /-- The scales across and of the height. -/
  scale : ℝ × ℝ
  /-- The point of the screen seen at the origin. -/
  centre : ℝ × ℝ
  scale_pos : 0 < scale.1 ∧ 0 < scale.2
  contDiff : ContDiff ℝ ∞ time
  contDiff_curve : ContDiff ℝ ∞ fun s => (γ s).2
  time_mem : ∀ s ∈ dom, time s ∈ Icc (0 : ℝ) 1
  deriv_time : ∀ s ∈ dom, 0 < outward forward * deriv time s
  strand_time : ∀ s ∈ dom, (D.strand ribbon (time s)).2 =
    (centre.1 + scale.1 * (γ s).1, centre.2 + scale.2 * (γ s).2)

namespace FollowsCurve

variable {γ : ℝ → ℝ × ℝ} {dom : Set ℝ} (F : D.FollowsCurve γ dom) {a b s : ℝ}

/-- The height at a parameter. -/
theorem height_eq (hs : s ∈ dom) :
    (D.strand F.ribbon (F.time s)).2.2 = F.centre.2 + F.scale.2 * (γ s).2 :=
  congrArg Prod.snd (F.strand_time s hs)

/-- The place across at a parameter. -/
theorem across_eq (hs : s ∈ dom) :
    (D.strand F.ribbon (F.time s)).2.1 = F.centre.1 + F.scale.1 * (γ s).1 :=
  congrArg Prod.fst (F.strand_time s hs)

theorem outward_mul_self (u : Bool) : outward u * outward u = 1 := by cases u <;> simp [outward]

/-- The height of the ribbon as a function of its time. -/
theorem hasDerivAt_strand_height (t : ℝ) :
    HasDerivAt (fun t => (D.strand F.ribbon t).2.2) (deriv (D.strand F.ribbon) t).2.2 t :=
  (hasFDerivAt_snd.comp_hasDerivAt t (hasFDerivAt_snd.comp_hasDerivAt t
    ((D.strand_contDiff F.ribbon).differentiable (by simp) t).hasDerivAt) :)

/-- The height grows along the ribbon at the rate of the curve. -/
theorem deriv_height (hs : s ∈ interior dom) :
    (deriv (D.strand F.ribbon) (F.time s)).2.2 * deriv F.time s =
      F.scale.2 * deriv (fun s => (γ s).2) s := by
  refine ((F.hasDerivAt_strand_height (F.time s)).comp s
    ((F.contDiff.differentiable (by simp) s).hasDerivAt)).unique ?_
  refine (((F.contDiff_curve.differentiable (by simp) s).hasDerivAt.const_mul
    F.scale.2).const_add F.centre.2).congr_of_eventuallyEq ?_
  filter_upwards [mem_interior_iff_mem_nhds.1 hs] with y hy using F.height_eq hy

/-- The times keep or reverse the order. -/
theorem strictMonoOn (h : Icc a b ⊆ dom) :
    StrictMonoOn (fun s => outward F.forward * F.time s) (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_const.mul F.contDiff.continuous).continuousOn fun x hx => ?_
  rw [((F.contDiff.differentiable (by simp) x).hasDerivAt.const_mul _).deriv]
  exact F.deriv_time x (h (interior_subset hx))

/-- The times of a stretch are those between the times of its ends. -/
theorem image_Icc (hab : a < b) (h : Icc a b ⊆ dom) :
    F.time '' Icc a b = Icc (if F.forward then F.time a else F.time b)
      (if F.forward then F.time b else F.time a) := by
  have hm := F.strictMonoOn h
  have hc : ContinuousOn F.time (Icc a b) := F.contDiff.continuous.continuousOn
  have hle : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      outward F.forward * F.time x ≤ outward F.forward * F.time y := fun x hx y hy hxy =>
    hm.monotoneOn hx hy hxy
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have h₀ := hle a (left_mem_Icc.2 hab.le) x hx hx.1
    have h₁ := hle x hx b (right_mem_Icc.2 hab.le) hx.2
    cases hf : F.forward <;> simp [hf, outward] at h₀ h₁ ⊢ <;> constructor <;> linarith
  · cases F.forward
    · exact intermediate_value_Icc' hab.le hc
    · exact intermediate_value_Icc hab.le hc

/-- **The branch of a stretch** along which the height of the curve is monotone. -/
def branch (hab : a < b) (h : Icc a b ⊆ dom) (up : Bool)
    (hup : ∀ s ∈ Ioo a b, 0 < outward up * deriv (fun s => (γ s).2) s) : D.Branch where
  ribbon := F.ribbon
  start := if F.forward then F.time a else F.time b
  stop := if F.forward then F.time b else F.time a
  start_lt_stop := by
    have := F.strictMonoOn h (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
    cases hf : F.forward <;> simp [hf, outward] at this ⊢ <;> linarith
  subset := by
    rw [← F.image_Icc hab h]
    rintro _ ⟨x, hx, rfl⟩
    exact F.time_mem x (h hx)
  up := F.forward == up
  height_deriv := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ : t ∈ F.time '' Icc a b := by
      rw [F.image_Icc hab h]
      exact Ioo_subset_Icc_self ht
    have hx' : x ∈ Ioo a b := by
      refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩ <;> rintro rfl <;>
        cases hf : F.forward <;> simp [hf] at ht
    have hi : x ∈ interior dom :=
      interior_mono h (by rwa [interior_Icc])
    have e := F.deriv_height hi
    have ht' := F.deriv_time x (h hx)
    have hpos := mul_pos F.scale_pos.2 (hup x hx')
    rw [show outward (F.forward == up) = outward F.forward * outward up by
      cases F.forward <;> cases up <;> simp [outward]]
    refine pos_of_mul_pos_left (b := outward F.forward * deriv F.time x) ?_ ht'.le
    calc (0 : ℝ) < outward up * (F.scale.2 * deriv (fun s => (γ s).2) x) := by linarith
      _ = _ := by
        rw [← e]
        linear_combination (-(outward up * (deriv (D.strand F.ribbon) (F.time x)).2.2 *
          deriv F.time x)) * outward_mul_self F.forward

variable {hab : a < b} {h : Icc a b ⊆ dom} {up : Bool}
  {hup : ∀ s ∈ Ioo a b, 0 < outward up * deriv (fun s => (γ s).2) s}

@[simp] theorem branch_ribbon : (F.branch hab h up hup).ribbon = F.ribbon := rfl

/-- **The direction of a branch**: along with the curve or against it. -/
theorem branch_sign : (F.branch hab h up hup).sign =
    ((F.forward == up) == D.graph.dir F.ribbon) := by
  show (if (F.forward == up) then _ else !_) = _
  cases F.forward == up <;> simp

/-- The times of a branch are those of its stretch. -/
theorem mem_branch_iff {t : ℝ} : t ∈ Icc (F.branch hab h up hup).start
    (F.branch hab h up hup).stop ↔ ∃ s ∈ Icc a b, F.time s = t := by
  show t ∈ Icc (if F.forward then F.time a else F.time b)
    (if F.forward then F.time b else F.time a) ↔ _
  rw [← F.image_Icc hab h]
  rfl

/-- **A nondegenerate extreme** of the height of the curve is one of the ribbon. -/
theorem iteratedDeriv_ne_zero (hs : s ∈ interior dom) (h0 : deriv (fun s => (γ s).2) s = 0)
    (h2 : iteratedDeriv 2 (fun s => (γ s).2) s ≠ 0) :
    iteratedDeriv 2 (fun t => (D.strand F.ribbon t).2.2) (F.time s) ≠ 0 := by
  set f := fun t => (D.strand F.ribbon t).2.2
  have hf : ContDiff ℝ ∞ f := contDiff_snd.comp (contDiff_snd.comp (D.strand_contDiff F.ribbon))
  have hf' : ∀ t, HasDerivAt f (deriv f t) t := fun t =>
    (hf.differentiable (by simp) t).hasDerivAt
  have hf'' : ∀ t, HasDerivAt (deriv f) (deriv (deriv f) t) t := fun t =>
    (((contDiff_infty_iff_deriv.1 hf).2).differentiable (by simp) t).hasDerivAt
  have hτ : ∀ x, HasDerivAt F.time (deriv F.time x) x := fun x =>
    (F.contDiff.differentiable (by simp) x).hasDerivAt
  have hτ' : HasDerivAt (deriv F.time) (deriv (deriv F.time) s) s :=
    (((contDiff_infty_iff_deriv.1 F.contDiff).2).differentiable (by simp) s).hasDerivAt
  have he : ∀ x ∈ interior dom, F.scale.2 * deriv (fun s => (γ s).2) x =
      deriv f (F.time x) * deriv F.time x := fun x hx => by
    rw [← F.deriv_height hx, show deriv f (F.time x) = _ from
      (F.hasDerivAt_strand_height _).deriv]
  have hne := (right_ne_zero_of_mul (F.deriv_time s (interior_subset hs)).ne')
  have hf0 : deriv f (F.time s) = 0 := by
    have := he s hs
    rw [h0, mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hne
  have hd := (((hf'' (F.time s)).comp s (hτ s)).mul hτ').congr_of_eventuallyEq
    (f₁ := fun x => F.scale.2 * deriv (fun s => (γ s).2) x)
    ((isOpen_interior.eventually_mem hs).mono he)
  have hc := (((contDiff_infty_iff_deriv.1 F.contDiff_curve).2).differentiable
    (by simp) s).hasDerivAt.const_mul F.scale.2
  have e := hc.unique hd
  rw [Function.comp_apply, hf0, zero_mul, add_zero] at e
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h2 ⊢
  intro h
  rw [h, zero_mul, zero_mul] at e
  exact h2 ((mul_eq_zero.1 e).resolve_left F.scale_pos.2.ne')

end FollowsCurve

end RibbonGraphB.Diagram

end
