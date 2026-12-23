/-
A clasp and a hook pass events on the legs of clasped arcs.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.CappedLegs
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.Mirror

/-!
# A clasp and a hook absorbed by hooked arcs

A clasp followed by a hook is not the identity in every slot, but it is where a clasped arc has
hooks on its two legs above, or below: what the second leg meets slides along the arc to the
first, and the band of a hook takes the place of the first leg.

## Main results

* `FiniteTypeFoundations.LinkedRings.gadget_claspArcs`: the clasp and the hook commute.
* `FiniteTypeFoundations.LinkedRings.claspArcs_cohooks_absorb`, `hooks_claspArcs_absorb`.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

/-- A negative clasp with the right leg of a cup slides to a crossing with the left one. -/
theorem cup_clasp_slide (A : C) :
    A ◁ η ⊗≫ (β_ s A).inv ▷ s' ⊗≫ s ◁ clasp false A s' =
      A ◁ η ⊗≫ (β_ A s).hom ▷ s' ⊗≫ 𝟙 (s ⊗ (A ⊗ s')) := by
  have h : A ◁ η ≫ clasp false A (s ⊗ s') = A ◁ η := by
    have := clasp_naturality false (𝟙 A) η
    rw [id_tensorHom] at this
    rw [this]
    simp [clasp]
  calc A ◁ η ⊗≫ (β_ s A).inv ▷ s' ⊗≫ s ◁ clasp false A s'
      = A ◁ η ⊗≫ (β_ s A).inv ▷ s' ⊗≫ s ◁ clasp false A s' ⊗≫
          𝟙 ((s ⊗ A) ⊗ s') ⊗≫ ((β_ A s).inv ≫ (β_ A s).hom) ▷ s' ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; monoidal
    _ = (A ◁ η ≫ clasp false A (s ⊗ s')) ⊗≫ (β_ A s).hom ▷ s' ⊗≫ 𝟙 (s ⊗ (A ⊗ s')) := by
        simp only [clasp, BraidedCategory.braiding_tensor_left_inv,
          BraidedCategory.braiding_tensor_right_inv]
        monoidal
    _ = _ := by rw [h]

/-- A hook from below on the right leg of a cup is one of the other sign on the left leg. -/
theorem cup_cohookBand :
    η ≫ s ◁ cohookBand η s' ⊗≫ (β_ s (s ⊗ s')).hom ▷ s' =
      η ≫ ((λ_ s).inv ≫ η ▷ s ⊗≫ s ◁ clasp true s' s ⊗≫ 𝟙 ((s ⊗ s') ⊗ s)) ▷ s' := by
  have hη : s ◁ η ≫ (β_ s (s ⊗ s')).hom = (ρ_ s).hom ≫ (λ_ s).inv ≫ η ▷ s := by
    rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
    simp
  calc η ≫ s ◁ cohookBand η s' ⊗≫ (β_ s (s ⊗ s')).hom ▷ s'
      = η ⊗≫ (s ◁ η) ▷ s' ⊗≫ ((β_ s (s ⊗ s')).hom ≫ (β_ s (s ⊗ s')).inv) ▷ s' ⊗≫
          s ◁ s ◁ clasp false s' s' ⊗≫ (β_ s (s ⊗ s')).hom ▷ s' := by
        rw [Iso.hom_inv_id]; simp only [cohookBand]; monoidal
    _ = η ⊗≫ (s ◁ η ≫ (β_ s (s ⊗ s')).hom) ▷ s' ⊗≫ (β_ s (s ⊗ s')).inv ▷ s' ⊗≫
          s ◁ s ◁ clasp false s' s' ⊗≫ (β_ s (s ⊗ s')).hom ▷ s' := by monoidal
    _ = η ⊗≫ η ▷ (s ⊗ s') ⊗≫ s ◁ (β_ s s').inv ▷ s' ⊗≫
          ((β_ s s).inv ▷ (s' ⊗ s') ≫ (s ⊗ s) ◁ clasp false s' s') ⊗≫
          (β_ s s).hom ▷ (s' ⊗ s') ⊗≫ s ◁ (β_ s s').hom ▷ s' ⊗≫
            𝟙 (((s ⊗ s') ⊗ s) ⊗ s') := by
        rw [hη]
        simp only [BraidedCategory.braiding_tensor_right_hom,
          BraidedCategory.braiding_tensor_right_inv]
        monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η ≫ η ▷ (s ⊗ s')) ⊗≫ s ◁ (β_ s s').inv ▷ s' ⊗≫
          s ◁ s ◁ clasp false s' s' ⊗≫ ((β_ s s).inv ≫ (β_ s s).hom) ▷ (s' ⊗ s') ⊗≫
          s ◁ (β_ s s').hom ▷ s' ⊗≫ 𝟙 (((s ⊗ s') ⊗ s) ⊗ s') := by
        rw [← whisker_exchange]; monoidal
    _ = η ⊗≫ s ◁ (s' ◁ η ⊗≫ (β_ s s').inv ▷ s' ⊗≫ s ◁ clasp false s' s') ⊗≫
          s ◁ (β_ s s').hom ▷ s' ⊗≫ 𝟙 (((s ⊗ s') ⊗ s) ⊗ s') := by
        rw [whisker_exchange η, Iso.inv_hom_id]; monoidal
    _ = η ⊗≫ ((s ⊗ s') ◁ η) ⊗≫ s ◁ (Pivotal.monodromy s' s) ▷ s' ⊗≫
          𝟙 (((s ⊗ s') ⊗ s) ⊗ s') := by
        rw [cup_clasp_slide]; simp only [Pivotal.monodromy]; monoidal
    _ = 𝟙 _ ⊗≫ (η ▷ 𝟙_ C ≫ (s ⊗ s') ◁ η) ⊗≫ s ◁ (Pivotal.monodromy s' s) ▷ s' ⊗≫
          𝟙 (((s ⊗ s') ⊗ s) ⊗ s') := by monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [clasp]; monoidal

variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- An arc from below hooking the variable. -/
theorem isEventFamily_hookFrom (σ : Bool) : IsEventFamily Ψ fun a : C =>
    (η ▷ a ≫ (α_ s s' a).hom ≫ s ◁ clasp σ s' a ≫ (α_ s s' a).inv :
      𝟙_ C ⊗ a ⟶ (s ⊗ s') ⊗ a) :=
  (isEventFamily_whiskerRight η).comp ((isEventFamily_clasp η ev hpair σ s').whiskerLeft s)

include hpair in
/-- An arc from above hooking the variable. -/
theorem isEventFamily_hookBelow (σ : Bool) : IsEventFamily Ψ fun a : C =>
    ((α_ s s' a).hom ≫ s ◁ clasp σ s' a ≫ (α_ s s' a).inv) ≫ ev ▷ a :=
  ((isEventFamily_clasp η ev hpair σ s').whiskerLeft s).comp (isEventFamily_whiskerRight ev)

include hpair in
/-- Two clasps and a hook are a clasp. -/
theorem claspArcs_claspArcs_gadget :
    SlotEq Ψ (claspArcs η ev ≫ claspArcs η ev ≫ bandGadget η ev) (claspArcs η ev) := by
  refine (SlotEq.of_eq ?_).trans ((((((isEventFamily_hookBelow η ev hpair true).claspHook η ev
    hpair s).whiskerRight s').comp_right ((λ_ s).hom ▷ s')).comp_left
      ((ρ_ (s ⊗ s')).inv ≫ (s ⊗ s') ◁ η ≫ (α_ (s ⊗ s') s s').inv)).trans (.of_eq ?_))
  · rw [← cups_hookArcs]
    have hT : claspArcs η ev = (ρ_ _).inv ≫ (s ⊗ s') ◁ η ⊗≫
        (s ◁ clasp true s' s ⊗≫ ev ▷ s) ▷ s' ⊗≫ 𝟙 (s ⊗ s') := by
      simp only [claspArcs, clasp]; monoidal
    calc _ = 𝟙 _ ⊗≫ claspArcs η ev ▷ 𝟙_ C ⊗≫
          (claspArcs η ev ▷ 𝟙_ C ≫ (s ⊗ s') ◁ η) ⊗≫ hookBand ev s ▷ s' ⊗≫ 𝟙 (s ⊗ s') := by
          simp only [hookArcs]; monoidal
      _ = 𝟙 _ ⊗≫ (claspArcs η ev ▷ 𝟙_ C ≫ (s ⊗ s') ◁ η) ⊗≫
          (claspArcs η ev ▷ s ≫ hookBand ev s) ▷ s' ⊗≫ 𝟙 (s ⊗ s') := by
          conv_lhs => rw [← whisker_exchange (claspArcs η ev)]
          monoidal
      _ = _ := by
          rw [← whisker_exchange (claspArcs η ev)]
          generalize (claspArcs η ev ▷ s ≫ hookBand ev s) = K
          rw [hT]
          monoidal
  · simp only [claspArcs, clasp]
    monoidal

include hpair in
/-- A hook and two clasps are a clasp. -/
theorem gadget_claspArcs_claspArcs :
    SlotEq Ψ (bandGadget η ev ≫ claspArcs η ev ≫ claspArcs η ev) (claspArcs η ev) := by
  refine (SlotEq.of_eq ?_).trans ((((((isEventFamily_hookFrom η ev hpair true).cohookClasp η ev
    hpair s).whiskerRight s').comp_right
      ((α_ (s ⊗ s') s s').hom ≫ (s ⊗ s') ◁ ev ≫ (ρ_ _).hom)).comp_left
        ((λ_ s).inv ▷ s')).trans (.of_eq ?_))
  · have hg : bandGadget η ev ≫ claspArcs η ev = cohookBand η s ▷ s' ⊗≫
        ((s ⊗ s') ◁ ev ≫ claspArcs η ev ▷ 𝟙_ C) ⊗≫ 𝟙 (s ⊗ s') := by
      simp only [bandGadget]; monoidal
    rw [reassoc_of% hg]
    obtain ⟨M, hM⟩ : ∃ M : s ⊗ s' ⟶ (s ⊗ s') ⊗ (s ⊗ s'),
        M = claspArcs η ev ⊗≫ η ▷ (s ⊗ s') ⊗≫ s ◁ clasp true s' s ▷ s' ⊗≫ 𝟙 _ := ⟨_, rfl⟩
    have hT : claspArcs η ev ≫ claspArcs η ev = M ≫ (s ⊗ s') ◁ ev ≫ (ρ_ _).hom := by
      rw [hM]; nth_rw 2 [claspArcs_eq]; simp only [clasp]; monoidal
    calc _ = cohookBand η s ▷ s' ⊗≫ ((s ⊗ s') ◁ ev ≫ (claspArcs η ev ≫ claspArcs η ev) ▷ 𝟙_ C) ⊗≫
          𝟙 (s ⊗ s') := by monoidal
      _ = cohookBand η s ▷ s' ⊗≫ M ▷ (s ⊗ s') ⊗≫
          (s ⊗ s') ◁ (((s ⊗ s') ◁ ev) ≫ ev ▷ 𝟙_ C) ⊗≫ 𝟙 (s ⊗ s') := by
          rw [hT, comp_whiskerRight, whisker_exchange_assoc]; monoidal
      _ = _ := by rw [whisker_exchange ev, hM]; monoidal
  · rw [claspArcs_eq]; simp only [clasp]; monoidal

include hpair in
/-- **The clasp and the hook commute.** -/
theorem gadget_claspArcs :
    SlotEq Ψ (bandGadget η ev ≫ claspArcs η ev) (claspArcs η ev ≫ bandGadget η ev) := by
  refine ((claspArcs_claspArcs_gadget η ev hpair).symm.comp_left (bandGadget η ev)).trans ?_
  refine (SlotEq.of_eq (by simp)).trans
    ((gadget_claspArcs_claspArcs η ev hpair).comp_right (bandGadget η ev))

include hpair in
/-- A clasp, a hook and a clasp are a clasp. -/
theorem claspArcs_gadget_claspArcs :
    SlotEq Ψ (claspArcs η ev ≫ bandGadget η ev ≫ claspArcs η ev) (claspArcs η ev) :=
  ((gadget_claspArcs η ev hpair).comp_left (claspArcs η ev)).trans
    (claspArcs_claspArcs_gadget η ev hpair)

include hpair in
/-- **A clasped arc with hooks on both legs absorbs a clasp and a hook above it.** -/
theorem claspArcs_cohooks_absorb :
    SlotEq Ψ
      ((claspArcs η ev ≫ (cohookBand η s ⊗ₘ cohookBand η s') ⊗≫
          (s ⊗ s') ◁ (β_ s (s ⊗ s')).hom ▷ s' ⊗≫ 𝟙 (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s'))) ≫
        ((s ⊗ s') ⊗ (s ⊗ s')) ◁ (claspArcs η ev ≫ bandGadget η ev))
      (claspArcs η ev ≫ (cohookBand η s ⊗ₘ cohookBand η s') ⊗≫
        (s ⊗ s') ◁ (β_ s (s ⊗ s')).hom ▷ s' ⊗≫ 𝟙 (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s'))) := by
  have hG := (isEventFamily_hookBelow η ev hpair true).comp (isEventFamily_hookFrom η ev hpair false)
  have hF := ((isEventFamily_whiskerRight (Ψ := Ψ) (ρ_ (s ⊗ s')).inv).comp
    ((isEventFamily_hookFrom η ev hpair true).whiskerLeft (s ⊗ s'))).comp (hG.passRight (s ⊗ s'))
  set F : ∀ b, (s ⊗ s') ⊗ b ⟶ ((s ⊗ s') ⊗ (s ⊗ s')) ⊗ b := fun b =>
    ((ρ_ (s ⊗ s')).inv ▷ b ≫ (α_ (s ⊗ s') (𝟙_ C) b).hom ≫
      (s ⊗ s') ◁ (η ▷ b ≫ (α_ s s' b).hom ≫ s ◁ clasp true s' b ≫ (α_ s s' b).inv) ≫
        (α_ (s ⊗ s') (s ⊗ s') b).inv) ≫
      LinkedRings.passRight (s ⊗ s') (fun a => (((α_ s s' a).hom ≫ s ◁ clasp true s' a ≫
        (α_ s s' a).inv) ≫ ev ▷ a) ≫
          η ▷ a ≫ (α_ s s' a).hom ≫ s ◁ clasp false s' a ≫ (α_ s s' a).inv) b with hFdef
  have e : claspArcs η ev ≫ (cohookBand η s ⊗ₘ cohookBand η s') ⊗≫
      (s ⊗ s') ◁ (β_ s (s ⊗ s')).hom ▷ s' ⊗≫ 𝟙 (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) =
      (ρ_ (s ⊗ s')).inv ≫ (s ⊗ s') ◁ η ⊗≫ F s ▷ s' ⊗≫ 𝟙 _ := by
    obtain ⟨K, hK⟩ : ∃ K : (s ⊗ s') ⊗ s ⟶ (s ⊗ s') ⊗ s,
        K = 𝟙 _ ⊗≫ (s ◁ clasp true s' s ⊗≫ ev ▷ s) ⊗≫ cohookBand η s := ⟨_, rfl⟩
    calc _ = 𝟙 _ ⊗≫ (s ⊗ s') ◁ η ⊗≫
          ((s ◁ clasp true s' s ⊗≫ ev ▷ s) ▷ s' ≫ (𝟙_ C ⊗ s) ◁ cohookBand η s') ⊗≫
          cohookBand η s ▷ ((s ⊗ s') ⊗ s') ⊗≫
          (s ⊗ s') ◁ (β_ s (s ⊗ s')).hom ▷ s' ⊗≫ 𝟙 _ := by
          simp only [claspArcs, clasp, MonoidalCategory.tensorHom_def']; monoidal
      _ = 𝟙 _ ⊗≫ (s ⊗ s') ◁ (η ≫ s ◁ cohookBand η s') ⊗≫
          (s ⊗ s') ◁ ((β_ s (s ⊗ s')).hom ≫ (β_ s (s ⊗ s')).inv) ▷ s' ⊗≫
          K ▷ (s ⊗ s') ▷ s' ⊗≫ (s ⊗ s') ◁ (β_ s (s ⊗ s')).hom ▷ s' ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange, Iso.hom_inv_id, hK]; monoidal
      _ = 𝟙 _ ⊗≫ (s ⊗ s') ◁ (η ≫ s ◁ cohookBand η s' ⊗≫ (β_ s (s ⊗ s')).hom ▷ s') ⊗≫
          (s ⊗ s') ◁ (β_ s (s ⊗ s')).inv ▷ s' ⊗≫
          K ▷ (s ⊗ s') ▷ s' ⊗≫ (s ⊗ s') ◁ (β_ s (s ⊗ s')).hom ▷ s' ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
          rw [cup_cohookBand, hK, hFdef]
          simp only [LinkedRings.passRight, cohookBand]
          monoidal
  have h := ((((hF.claspHook η ev hpair s).whiskerRight s').comp_left
    ((ρ_ (s ⊗ s')).inv ≫ (s ⊗ s') ◁ η ≫ (α_ (s ⊗ s') s s').inv)).comp_right
      (α_ ((s ⊗ s') ⊗ (s ⊗ s')) s s').hom)
  refine (SlotEq.of_eq ?_).trans (h.trans (.of_eq ?_))
  · rw [e, ← cups_hookArcs]
    suffices key : ∀ {Y : C} (f : (s ⊗ s') ⊗ s ⟶ Y ⊗ s),
        ((ρ_ (s ⊗ s')).inv ≫ (s ⊗ s') ◁ η ⊗≫ f ▷ s' ⊗≫ 𝟙 (Y ⊗ (s ⊗ s'))) ≫
            Y ◁ (claspArcs η ev ≫ (ρ_ (s ⊗ s')).inv ≫ (s ⊗ s') ◁ η ≫ hookArcs ev) =
          (((ρ_ (s ⊗ s')).inv ≫ (s ⊗ s') ◁ η ≫ (α_ (s ⊗ s') s s').inv) ≫
            ((s ⊗ s') ◁ ((λ_ s).inv ≫ η ▷ s) ⊗≫ f ▷ (s' ⊗ s) ⊗≫
              Y ◁ (claspArcs η ev ▷ s ≫ hookBand ev s)) ▷ s') ≫ (α_ Y s s').hom by
      refine Eq.trans ?_ ((key (F s)).trans ?_) <;> monoidal
    intro Y f
    calc _ = 𝟙 _ ⊗≫ (s ⊗ s') ◁ η ⊗≫ f ▷ s' ⊗≫
          Y ◁ (claspArcs η ev ▷ 𝟙_ C ≫ (s ⊗ s') ◁ η) ⊗≫ Y ◁ hookBand ev s ▷ s' ⊗≫ 𝟙 _ := by
          simp only [hookArcs]; monoidal
      _ = 𝟙 _ ⊗≫ (s ⊗ s') ◁ η ⊗≫ (f ▷ (s' ⊗ 𝟙_ C) ≫ (Y ⊗ s) ◁ (s' ◁ η)) ⊗≫
          Y ◁ (claspArcs η ev ▷ s ≫ hookBand ev s) ▷ s' ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange (claspArcs η ev)]; monoidal
      _ = 𝟙 _ ⊗≫ (s ⊗ s') ◁ (η ▷ 𝟙_ C ≫ (s ⊗ s') ◁ η) ⊗≫ f ▷ (s' ⊗ (s ⊗ s')) ⊗≫
          Y ◁ (claspArcs η ev ▷ s ≫ hookBand ev s) ▷ s' ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by rw [← whisker_exchange η]; monoidal
  · rw [e]; monoidal

include hpair in
/-- **An arc under hooks on both legs, clasped, absorbs a hook and a clasp below it.** -/
theorem hooks_claspArcs_absorb :
    SlotEq Ψ
      (((s ⊗ s') ⊗ (s ⊗ s')) ◁ (bandGadget η ev ≫ claspArcs η ev) ≫
        (𝟙 _ ⊗≫ (s ⊗ s') ◁ (β_ s (s ⊗ s')).inv ▷ s' ⊗≫
          (hookBand ev s ⊗ₘ hookBand ev s') ≫ claspArcs η ev))
      (𝟙 (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) ⊗≫ (s ⊗ s') ◁ (β_ s (s ⊗ s')).inv ▷ s' ⊗≫
        (hookBand ev s ⊗ₘ hookBand ev s') ≫ claspArcs η ev) := by
  have hG := (isEventFamily_hookBelow η ev hpair false).comp (isEventFamily_hookFrom η ev hpair true)
  have hF := (hG.passRight (s ⊗ s')).comp ((((((isEventFamily_clasp η ev hpair false s).passRight
    s').comp (isEventFamily_whiskerRight (Ψ := Ψ) ev)).whiskerLeft (s ⊗ s'))).comp
      (isEventFamily_whiskerRight (Ψ := Ψ) (ρ_ (s ⊗ s')).hom))
  set F : ∀ b, ((s ⊗ s') ⊗ (s ⊗ s')) ⊗ b ⟶ (s ⊗ s') ⊗ b := fun b =>
    LinkedRings.passRight (s ⊗ s') (fun a => (((α_ s s' a).hom ≫ s ◁ clasp false s' a ≫
        (α_ s s' a).inv) ≫ ev ▷ a) ≫
          η ▷ a ≫ (α_ s s' a).hom ≫ s ◁ clasp true s' a ≫ (α_ s s' a).inv) b ≫
      ((α_ (s ⊗ s') (s ⊗ s') b).hom ≫
        (s ⊗ s') ◁ (LinkedRings.passRight s' (fun a => clasp false s a) b ≫ ev ▷ b) ≫
          (α_ (s ⊗ s') (𝟙_ C) b).inv) ≫ (ρ_ (s ⊗ s')).hom ▷ b with hFdef
  have e : 𝟙 (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) ⊗≫ (s ⊗ s') ◁ (β_ s (s ⊗ s')).inv ▷ s' ⊗≫
      (hookBand ev s ⊗ₘ hookBand ev s') ≫ claspArcs η ev =
      (α_ _ s s').inv ≫ F s ▷ s' ≫ (α_ (s ⊗ s') s s').hom ≫ (s ⊗ s') ◁ ev ≫ (ρ_ _).hom := by
    obtain ⟨K, hK⟩ : ∃ K : s ⟶ (s ⊗ s') ⊗ s,
        K = (λ_ s).inv ≫ η ▷ s ⊗≫ s ◁ clasp true s' s ⊗≫ 𝟙 _ := ⟨_, rfl⟩
    have hx : (β_ s (s ⊗ s')).inv ≫ crossHook ev s = 𝟙 _ ⊗≫ s ◁ (β_ s s').inv ⊗≫
        clasp false s s ▷ s' ⊗≫ s ◁ (β_ s s').hom ⊗≫ ev ▷ s ≫ (λ_ s).hom := by
      simp only [BraidedCategory.braiding_tensor_right_inv, crossHook, clasp]; monoidal
    calc _ = 𝟙 _ ⊗≫ (s ⊗ s') ◁ (β_ s (s ⊗ s')).inv ▷ s' ⊗≫
          hookBand ev s ▷ ((s ⊗ s') ⊗ s') ⊗≫ (s ◁ hookBand ev s' ≫ K ▷ s') ⊗≫
          (s ⊗ s') ◁ ev ⊗≫ 𝟙 _ := by
          rw [hK, claspArcs_eq, MonoidalCategory.tensorHom_def]; simp only [clasp]; monoidal
      _ = 𝟙 _ ⊗≫ (s ⊗ s') ◁ (β_ s (s ⊗ s')).inv ▷ s' ⊗≫
          hookBand ev s ▷ ((s ⊗ s') ⊗ s') ⊗≫ K ▷ ((s ⊗ s') ⊗ s') ⊗≫
          (s ⊗ s') ◁ ((s ◁ hookBand ev s') ≫ ev) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (s ⊗ s') ◁ (β_ s (s ⊗ s')).inv ▷ s' ⊗≫
          hookBand ev s ▷ ((s ⊗ s') ⊗ s') ⊗≫ K ▷ ((s ⊗ s') ⊗ s') ⊗≫
          (s ⊗ s') ◁ (((β_ s (s ⊗ s')).hom ≫ ((β_ s (s ⊗ s')).inv ≫ crossHook ev s)) ▷ s') ⊗≫
            (s ⊗ s') ◁ ev ⊗≫ 𝟙 _ := by
          rw [hookBand_cap, Iso.hom_inv_id_assoc]; monoidal
      _ = _ := by
          rw [hx, hK, hFdef]
          simp only [LinkedRings.passRight, hookBand]
          monoidal
  have h := (((hF.cohookClasp η ev hpair s).whiskerRight s').comp_right
    ((α_ (s ⊗ s') s s').hom ≫ (s ⊗ s') ◁ ev ≫ (ρ_ _).hom)).comp_left
      (α_ ((s ⊗ s') ⊗ (s ⊗ s')) s s').inv
  rw [e]
  refine (SlotEq.of_eq ?_).trans (h.trans (.of_eq ?_))
  · suffices key : ∀ {X : C} (f : X ⊗ s ⟶ (s ⊗ s') ⊗ s),
        X ◁ (bandGadget η ev ≫ claspArcs η ev) ≫ (α_ X s s').inv ≫ f ▷ s' ≫
            (α_ (s ⊗ s') s s').hom ≫ (s ⊗ s') ◁ ev ≫ (ρ_ _).hom =
          (α_ X s s').inv ≫ (X ◁ (cohookBand η s ≫ claspArcs η ev ▷ s) ⊗≫ f ▷ (s' ⊗ s) ⊗≫
            (s ⊗ s') ◁ (ev ▷ s ≫ (λ_ s).hom)) ▷ s' ≫
            (α_ (s ⊗ s') s s').hom ≫ (s ⊗ s') ◁ ev ≫ (ρ_ _).hom by
      refine Eq.trans ?_ ((key (F s)).trans ?_) <;> monoidal
    intro X f
    obtain ⟨M, hM⟩ : ∃ M : X ⊗ (s ⊗ s') ⟶ (s ⊗ s') ⊗ (s ⊗ s'),
        M = X ◁ claspArcs η ev ⊗≫ f ▷ s' ⊗≫ 𝟙 _ := ⟨_, rfl⟩
    calc _ = X ◁ (cohookBand η s ▷ s') ⊗≫ ((X ⊗ (s ⊗ s')) ◁ ev ≫ M ▷ 𝟙_ C) ⊗≫
          (s ⊗ s') ◁ ev ⊗≫ 𝟙 (s ⊗ s') := by
          simp only [bandGadget, hM]; monoidal
      _ = X ◁ (cohookBand η s ▷ s') ⊗≫ M ▷ (s ⊗ s') ⊗≫
          (s ⊗ s') ◁ (((s ⊗ s') ◁ ev) ≫ ev ▷ 𝟙_ C) ⊗≫ 𝟙 (s ⊗ s') := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [whisker_exchange ev, hM]; monoidal
  · simp

end FiniteTypeFoundations.LinkedRings

end
