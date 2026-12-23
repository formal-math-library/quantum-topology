/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Germ
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.ScreenCurve

/-!
# Legs of a germ

The branches of a leg of a germ are stretches of the curve that it follows on the screen, the
first of them continued to the coupon.  Their ends, their order across and their turns are read
from the curve: the screen shows it up to positive scales and a shift.

## Main definitions

* `RibbonGraphB.Diagram.Branch.glue`: two branches with one direction, one after the other.

## Main results

* `RibbonGraphB.Diagram.FollowsCurve.branch_bottom`, `branch_top`: the ends of a stretch.
* `RibbonGraphB.Diagram.FollowsCurve.branch_leftOn`: the order of two stretches across.
* `RibbonGraphB.Diagram.FollowsCurve.deriv_height_eq_zero_iff`: the horizontal points.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

namespace Branch

/-- **Two branches one after the other** with one direction, climbing where they meet. -/
def glue (β β' : Branch D) (hr : β.ribbon = β'.ribbon) (hu : β.up = β'.up)
    (hc : β.stop = β'.start) (hd : 0 < outward β.up * (deriv (D.strand β.ribbon) β.stop).2.2) :
    Branch D where
  ribbon := β.ribbon
  start := β.start
  stop := β'.stop
  start_lt_stop := β.start_lt_stop.trans (hc ▸ β'.start_lt_stop)
  subset := Icc_subset_Icc (β.subset (left_mem_Icc.2 β.start_lt_stop.le)).1
    (β'.subset (right_mem_Icc.2 β'.start_lt_stop.le)).2
  up := β.up
  height_deriv s hs := by
    rcases lt_trichotomy s β.stop with h | rfl | h
    · exact β.height_deriv s ⟨hs.1, h⟩
    · exact hd
    · rw [hr, hu]
      exact β'.height_deriv s ⟨hc ▸ h, hs.2⟩

variable {β β' : Branch D} {hr : β.ribbon = β'.ribbon} {hu : β.up = β'.up}
  {hc : β.stop = β'.start} {hd : 0 < outward β.up * (deriv (D.strand β.ribbon) β.stop).2.2}

@[simp] theorem glue_ribbon : (β.glue β' hr hu hc hd).ribbon = β.ribbon := rfl

@[simp] theorem glue_up : (β.glue β' hr hu hc hd).up = β.up := rfl

@[simp] theorem glue_sign : (β.glue β' hr hu hc hd).sign = β.sign := rfl

/-- The times of a glued branch are those of either. -/
theorem mem_glue_iff {t : ℝ} : t ∈ Icc (β.glue β' hr hu hc hd).start
    (β.glue β' hr hu hc hd).stop ↔ t ∈ Icc β.start β.stop ∨ t ∈ Icc β'.start β'.stop := by
  show t ∈ Icc β.start β'.stop ↔ _
  rw [← mem_union, hc, Icc_union_Icc_eq_Icc (hc ▸ β.start_lt_stop.le) β'.start_lt_stop.le]

/-- A glued branch is left of what both are left of. -/
theorem LeftOn.glue {γ : Branch D} {S : Set ℝ} (h : β.LeftOn S γ) (h' : β'.LeftOn S γ) :
    (β.glue β' hr hu hc hd).LeftOn S γ := fun t ht t' ht' hm e => by
  rcases mem_glue_iff.1 ht with ht | ht
  · exact h t ht t' ht' hm e
  · simp only [Branch.height, glue_ribbon, hr] at hm e ⊢
    exact h' t ht t' ht' hm e

/-- A glued branch is right of what is left of both. -/
theorem LeftOn.glue_right {γ : Branch D} {S : Set ℝ} (h : γ.LeftOn S β) (h' : γ.LeftOn S β') :
    γ.LeftOn S (β.glue β' hr hu hc hd) := fun t ht t' ht' hm e => by
  rcases mem_glue_iff.1 ht' with ht' | ht'
  · exact h t ht t' ht' hm e
  · simp only [Branch.height, glue_ribbon, hr] at e ⊢
    exact h' t ht t' ht' hm e

/-- The time of a height depends continuously on it. -/
theorem exists_inverse (β : Branch D) {z z' : ℝ} (hz : Icc z z' ⊆ Icc β.bottom β.top) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc z z') ∧
      ∀ y ∈ Icc z z', g y ∈ Icc β.start β.stop ∧ β.height (g y) = y := by
  have : CompactSpace (Icc β.start β.stop) := isCompact_iff_compactSpace.1 isCompact_Icc
  let φ : Icc β.start β.stop → ℝ := fun s => β.height s
  have hφ : Continuous φ := β.continuous_height.comp continuous_subtype_val
  have hemb := hφ.isClosedEmbedding fun s s' e => Subtype.ext (β.injOn s.2 s'.2 e)
  have hmem : ∀ y ∈ Icc z z', y ∈ range φ := fun y hy => by
    obtain ⟨s, hs, e⟩ : y ∈ β.height '' Icc β.start β.stop := by
      have h := hz hy
      have hc := β.continuous_height.continuousOn (s := Icc β.start β.stop)
      unfold bottom top at h
      cases hu : β.up <;> simp [hu] at h
      · exact intermediate_value_Icc' β.start_lt_stop.le hc h
      · exact intermediate_value_Icc β.start_lt_stop.le hc h
    exact ⟨⟨s, hs⟩, e⟩
  let σ := hemb.toHomeomorph
  classical
  refine ⟨fun y => if h : y ∈ range φ then (σ.symm ⟨y, h⟩ : ℝ) else 0, ?_, fun y hy => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (continuous_subtype_val.comp (σ.symm.continuous.comp
      (continuous_subtype_val.subtype_mk fun y : Icc z z' => hmem y.1 y.2))) fun y => ?_
    exact (dif_pos (α := ℝ) (c := y.1 ∈ range φ) (t := fun h => (σ.symm ⟨y, h⟩ : ℝ))
      (e := fun _ => 0) (hmem y.1 y.2)).symm
  · simp only [dif_pos (hmem y hy)]
    exact ⟨(σ.symm _).2, congrArg Subtype.val (σ.apply_symm_apply ⟨y, hmem y hy⟩)⟩

/-- **Two branches that never meet keep their order** between two heights that both reach. -/
theorem leftOn_of_forall_ne {β β' : Branch D} {z z' : ℝ}
    (hz : Icc z z' ⊆ Icc β.bottom β.top) (hz' : Icc z z' ⊆ Icc β'.bottom β'.top)
    (hne : ∀ t ∈ Icc β.start β.stop, ∀ t' ∈ Icc β'.start β'.stop, β.height t ∈ Icc z z' →
      β'.height t' = β.height t → (D.strand β.ribbon t).2.1 ≠ (D.strand β'.ribbon t').2.1)
    {x : ℝ} (hx : x ∈ Icc z z') (hlt : β.LeftOn {x} β') : β.LeftOn (Icc z z') β' := by
  intro t ht t' ht' hm e
  obtain ⟨g, hg, hgm⟩ := β.exists_inverse hz
  obtain ⟨g', hg', hgm'⟩ := β'.exists_inverse hz'
  set f := fun y => (D.strand β'.ribbon (g' y)).2.1 - (D.strand β.ribbon (g y)).2.1
  have hc : ∀ {η : Branch D} {k : ℝ → ℝ}, ContinuousOn k (Icc z z') →
      ContinuousOn (fun y => (D.strand η.ribbon (k y)).2.1) (Icc z z') := fun {η k} h =>
    (continuous_fst.comp (continuous_snd.comp (D.strand_contDiff η.ribbon).continuous))
      |>.comp_continuousOn h
  have hf : ContinuousOn f (Icc z z') := (hc hg').sub (hc hg)
  have hpos : 0 < f x := sub_pos.2 (hlt _ (hgm x hx).1 _ (hgm' x hx).1 (hgm x hx).2
    ((hgm' x hx).2.trans (hgm x hx).2.symm))
  have e₁ : g (β.height t) = t := β.injOn (hgm _ hm).1 ht (hgm _ hm).2
  have e₂ : g' (β.height t) = t' := β'.injOn (hgm' _ hm).1 ht' ((hgm' _ hm).2.trans e.symm)
  have h : 0 < f (β.height t) := by
    by_contra hle
    obtain ⟨y, hy, hy0⟩ := isPreconnected_Icc.intermediate_value hm hx hf
      ⟨not_lt.1 hle, hpos.le⟩
    exact hne _ (hgm y hy).1 _ (hgm' y hy).1 ((hgm y hy).2.symm ▸ hy)
      ((hgm' y hy).2.trans (hgm y hy).2.symm) (sub_eq_zero.1 hy0).symm
  rw [← e₁, ← e₂]
  exact sub_pos.1 h

end Branch

namespace FollowsCurve

variable {γ γ' : ℝ → ℝ × ℝ} {dom dom' : Set ℝ} (F : D.FollowsCurve γ dom)
  (F' : D.FollowsCurve γ' dom') {a b a' b' : ℝ} {hab : a < b} {h : Icc a b ⊆ dom} {up : Bool}
  {hup : ∀ s ∈ Ioo a b, 0 < outward up * deriv (fun s => (γ s).2) s} {hab' : a' < b'}
  {h' : Icc a' b' ⊆ dom'} {up' : Bool}
  {hup' : ∀ s ∈ Ioo a' b', 0 < outward up' * deriv (fun s => (γ' s).2) s}

/-- **The least height of a stretch.** -/
theorem branch_bottom : (F.branch hab h up hup).bottom =
    F.centre.2 + F.scale.2 * (γ (if up then a else b)).2 := by
  rw [← F.height_eq (s := if up then a else b)
    (h (by cases up <;> simp [hab.le]))]
  show (D.strand F.ribbon (if (F.forward == up) then _ else _)).2.2 = _
  show (D.strand F.ribbon (if (F.forward == up) then (if F.forward then F.time a else F.time b)
    else (if F.forward then F.time b else F.time a))).2.2 = _
  cases F.forward <;> cases up <;> rfl

/-- **The greatest height of a stretch.** -/
theorem branch_top : (F.branch hab h up hup).top =
    F.centre.2 + F.scale.2 * (γ (if up then b else a)).2 := by
  rw [← F.height_eq (s := if up then b else a)
    (h (by cases up <;> simp [hab.le]))]
  show (D.strand F.ribbon (if (F.forward == up) then (if F.forward then F.time b else F.time a)
    else (if F.forward then F.time a else F.time b))).2.2 = _
  cases F.forward <;> cases up <;> rfl

/-- **The order of two stretches across** is that of their curves, seen with the same scales. -/
theorem branch_leftOn (hs : F'.scale = F.scale) (hc : F'.centre = F.centre) {S : Set ℝ}
    (hlt : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a' b', F.centre.2 + F.scale.2 * (γ s).2 ∈ S →
      (γ' s').2 = (γ s).2 → (γ s).1 < (γ' s').1) :
    (F.branch hab h up hup).LeftOn S (F'.branch hab' h' up' hup') := fun t ht t' ht' hm e => by
  obtain ⟨s, hs₁, rfl⟩ := F.mem_branch_iff.1 ht
  obtain ⟨s', hs₂, rfl⟩ := F'.mem_branch_iff.1 ht'
  simp only [Branch.height, branch_ribbon, F.height_eq (h hs₁), F'.height_eq (h' hs₂), hs, hc]
    at hm e
  simp only [branch_ribbon, F.across_eq (h hs₁), F'.across_eq (h' hs₂), hs, hc]
  have e' : (γ' s').2 = (γ s).2 :=
    mul_left_cancel₀ F.scale_pos.2.ne' (add_left_cancel e)
  linarith [mul_lt_mul_of_pos_left (hlt s hs₁ s' hs₂ hm e') F.scale_pos.1]

/-- **The horizontal points** of the ribbon are those of the curve. -/
theorem deriv_height_eq_zero_iff {s : ℝ} (hs : s ∈ interior dom) :
    (deriv (D.strand F.ribbon) (F.time s)).2.2 = 0 ↔ deriv (fun s => (γ s).2) s = 0 := by
  have e := F.deriv_height hs
  constructor
  · intro h
    rw [h, zero_mul] at e
    exact (mul_eq_zero.1 e.symm).resolve_left F.scale_pos.2.ne'
  · intro h
    rw [h, mul_zero] at e
    exact (mul_eq_zero.1 e).resolve_right
      (right_ne_zero_of_mul (F.deriv_time s (interior_subset hs)).ne')

end FollowsCurve

end RibbonGraphB.Diagram

end
