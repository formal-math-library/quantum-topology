/-
Rings in the presented ribbon category.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkedRings.Contraction
import Canon.Lemmas.Tangle.Ribbon.TwistBlock

/-!
# Linked rings in the presented ribbon category

A loop is closed by the cup and the cap of one of the two orientations. A function of diagrams
that does not see an unknot twisted once, either way, with a cable of strands, whichever way the
unknot runs, replaces a ring framed `±1` by the opposite twist of what it surrounds, so it
replaces two linked unframed rings by the clasp of what they surround.

## Main results

* `FiniteTypeFoundations.LinkedRings.flip_monodromy`: a ring is turned to the other orientation.
* `FiniteTypeFoundations.LinkedRings.ribbon_ring`: a framed ring is a twist.
* `FiniteTypeFoundations.LinkedRings.ribbon_linkedPair`: two linked rings are a clasp.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

/-- Nothing is clasped with the unit object. -/
theorem clasp_unit (σ : Bool) (X : C) : clasp σ (𝟙_ C) X = 𝟙 _ := by
  cases σ <;> simp [clasp, Pivotal.monodromy]

/-- A loop around one object, drawn to its left: the clasp moves to the partner leg. -/
theorem closeLoop_eq_left (σ : Bool) (X : C) (ψ : s ⟶ s) :
    closeLoop η ev (clasp σ X s ≫ X ◁ ψ) =
      (λ_ X).inv ≫ (η ≫ ψ ▷ s') ▷ X ⊗≫ s ◁ clasp (!σ) s' X ⊗≫ ev ▷ X ≫ (λ_ X).hom := by
  have h := closeLoop_clasp_tensor η ev σ (𝟙_ C) X ψ
  have e : (λ_ X).inv ≫ closeLoop η ev (clasp σ (𝟙_ C ⊗ X) s ≫ (𝟙_ C ⊗ X) ◁ ψ) ≫ (λ_ X).hom =
      closeLoop η ev (clasp σ X s ≫ X ◁ ψ) := by
    have hn : (λ_ X).hom ▷ s ≫ clasp σ X s = clasp σ (𝟙_ C ⊗ X) s ≫ (λ_ X).hom ▷ s := by
      rw [← tensorHom_id, clasp_naturality]
    calc _ = (ρ_ X).inv ≫ X ◁ η ⊗≫ ((λ_ X).inv ▷ s ≫ clasp σ (𝟙_ C ⊗ X) s ≫
          (λ_ X).hom ▷ s ≫ X ◁ ψ) ▷ s' ⊗≫ X ◁ ev ≫ (ρ_ X).hom := by
          simp only [closeLoop]; monoidal
      _ = _ := by
          rw [← reassoc_of% hn, inv_hom_whiskerRight_assoc]
          simp only [closeLoop]
  rw [← e, h, clasp_unit]
  simp only [chain, MonoidalCategory.tensorHom_def]
  monoidal

/-- **A ring is turned over.** If the cup and the cap of the other orientation are the twisted
crossed ones, a ring clasped by its first leg is one clasped by its partner leg the other way. -/
theorem flip_monodromy {η' : 𝟙_ C ⟶ s' ⊗ s} {ev' : s' ⊗ s ⟶ 𝟙_ C}
    {θ : s ⟶ s} {θ' : s' ⟶ s'} (hη : η' = η ≫ θ ▷ s' ≫ (β_ s s').hom)
    (hev : ev' = θ' ▷ s ≫ (β_ s' s).hom ≫ ev)
    (hcup : η ≫ Pivotal.monodromy s s' ≫ (θ ⊗ₘ θ') = η) (X : C) :
    (λ_ X).inv ≫ η' ▷ X ⊗≫ s' ◁ Pivotal.monodromy s X ⊗≫ ev' ▷ X ≫ (λ_ X).hom =
      (λ_ X).inv ≫ η ▷ X ⊗≫ s ◁ clasp false s' X ⊗≫ ev ▷ X ≫ (λ_ X).hom := by
  have hmove : (λ_ X).inv ≫ η ▷ X ⊗≫ s ◁ clasp false s' X =
      (λ_ X).inv ≫ η ▷ X ⊗≫ s ◁ (β_ s' X).hom ⊗≫ Pivotal.monodromy s X ▷ s' ⊗≫
        s ◁ (β_ s' X).inv := @moveLeg C _ _ (reverseBraiding C) s s' η X
  have hconj : (β_ s' s).inv ▷ X ⊗≫ s' ◁ Pivotal.monodromy s X ⊗≫ (β_ s' s).hom ▷ X =
      𝟙 _ ⊗≫ s ◁ (β_ s' X).hom ⊗≫ Pivotal.monodromy s X ▷ s' ⊗≫ s ◁ (β_ s' X).inv ⊗≫ 𝟙 _ := by
    have hn : s' ◁ Pivotal.monodromy s X ≫ (β_ s' (s ⊗ X)).hom =
        (β_ s' (s ⊗ X)).hom ≫ Pivotal.monodromy s X ▷ s' :=
      BraidedCategory.braiding_naturality_right s' _
    calc _ = (β_ s' s).inv ▷ X ⊗≫ (s' ◁ Pivotal.monodromy s X ≫ (β_ s' (s ⊗ X)).hom) ⊗≫
          s ◁ (β_ s' X).inv ⊗≫ 𝟙 _ := by
          rw [BraidedCategory.braiding_tensor_right_hom]
          calc _ = (β_ s' s).inv ▷ X ⊗≫ s' ◁ Pivotal.monodromy s X ⊗≫ (β_ s' s).hom ▷ X ⊗≫
                s ◁ ((β_ s' X).hom ≫ (β_ s' X).inv) ⊗≫ 𝟙 _ := by
                rw [Iso.hom_inv_id]; monoidal
            _ = _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((β_ s' s).inv ≫ (β_ s' s).hom) ▷ X ⊗≫ s ◁ (β_ s' X).hom ⊗≫
          Pivotal.monodromy s X ▷ s' ⊗≫ s ◁ (β_ s' X).inv ⊗≫ 𝟙 _ := by
          rw [hn, BraidedCategory.braiding_tensor_right_hom]; monoidal
      _ = _ := by rw [Iso.inv_hom_id]; monoidal
  calc (λ_ X).inv ≫ η' ▷ X ⊗≫ s' ◁ Pivotal.monodromy s X ⊗≫ ev' ▷ X ≫ (λ_ X).hom
      = (λ_ X).inv ≫ (η ≫ θ ▷ s' ≫ (β_ s s').hom) ▷ X ⊗≫
          (s' ◁ Pivotal.monodromy s X ≫ θ' ▷ (s ⊗ X)) ⊗≫
          ((β_ s' s).hom ≫ ev) ▷ X ≫ (λ_ X).hom := by rw [hη, hev]; monoidal
    _ = (λ_ X).inv ≫ (η ≫ θ ▷ s' ≫ ((β_ s s').hom ≫ θ' ▷ s)) ▷ X ⊗≫
          s' ◁ Pivotal.monodromy s X ⊗≫ (β_ s' s).hom ▷ X ⊗≫ ev ▷ X ≫ (λ_ X).hom := by
        rw [whisker_exchange]; monoidal
    _ = (λ_ X).inv ≫ (η ≫ (θ ⊗ₘ θ') ≫ Pivotal.monodromy s s') ▷ X ⊗≫
          ((β_ s' s).inv ▷ X ⊗≫ s' ◁ Pivotal.monodromy s X ⊗≫ (β_ s' s).hom ▷ X) ⊗≫
            ev ▷ X ≫ (λ_ X).hom := by
        rw [← BraidedCategory.braiding_naturality_right s θ', MonoidalCategory.tensorHom_def]
        calc _ = (λ_ X).inv ≫ (η ≫ θ ▷ s' ≫ s ◁ θ' ≫ (β_ s s').hom ≫
              ((β_ s' s).hom ≫ (β_ s' s).inv)) ▷ X ⊗≫
              s' ◁ Pivotal.monodromy s X ⊗≫ (β_ s' s).hom ▷ X ⊗≫ ev ▷ X ≫ (λ_ X).hom := by
              rw [Iso.hom_inv_id]; monoidal
          _ = _ := by simp only [Pivotal.monodromy]; monoidal
    _ = (λ_ X).inv ≫ η ▷ X ⊗≫ s ◁ (β_ s' X).hom ⊗≫ Pivotal.monodromy s X ▷ s' ⊗≫
          s ◁ (β_ s' X).inv ⊗≫ ev ▷ X ≫ (λ_ X).hom := by
        rw [show (θ ⊗ₘ θ') ≫ Pivotal.monodromy s s' = Pivotal.monodromy s s' ≫ (θ ⊗ₘ θ') from
          clasp_naturality true θ θ', hcup, hconj]
        monoidal
    _ = ((λ_ X).inv ≫ η ▷ X ⊗≫ s ◁ clasp false s' X) ⊗≫ ev ▷ X ≫ (λ_ X).hom := by
        rw [hmove]; monoidal
    _ = _ := by monoidal

omit [BraidedCategory C] in
/-- An endomorphism of the object before a loop comes out of it. -/
theorem closeLoop_comp_whiskerRight {V : C} (f : V ⊗ s ⟶ V ⊗ s) (a : V ⟶ V) :
    closeLoop η ev (f ≫ a ▷ s) = closeLoop η ev f ≫ a := by
  calc closeLoop η ev (f ≫ a ▷ s)
      = (ρ_ V).inv ≫ V ◁ η ⊗≫ f ▷ s' ⊗≫ (a ▷ (s ⊗ s') ≫ V ◁ ev) ≫ (ρ_ V).hom := by
        simp only [closeLoop]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [closeLoop]; monoidal

open TangleB TangleB.RibbonCat

/-- The inverse twist of a strand is the negative curl. -/
theorem twist_inv_app_pt (b : Bool) : twist.inv.app (pt b) = (twistPt b).inv := by
  rw [← cancel_mono (twistPt b).hom, Iso.inv_hom_id, ← twistApp_pt, ← twist_hom_app]
  exact twist.inv_hom_id_app (pt b)

/-- A framing slides along a cup, either sign. -/
theorem cup_comp_twistSign (b e : Bool) :
    cup b ≫ twistSign twist e (pt b) ▷ pt (!b) = cup b ≫ pt b ◁ twistSign twist e (pt (!b)) := by
  cases e
  · simp only [twistSign, Bool.false_eq_true, if_false, twist_inv_app_pt]
    have h := cup_comp_twist_whiskerRight b
    rw [← cancel_mono (pt b ◁ (twistPt (!b)).hom), Category.assoc, ← whisker_exchange,
      ← reassoc_of% h]
    simp
  · simp only [twistSign, if_true, twist_hom_app, twistApp_pt]
    exact cup_comp_twist_whiskerRight b

/-- A ring of one orientation is the ring of the other orientation, clasped the other way. -/
theorem closeLoop_flip (b e : Bool) (X : RibbonCat) :
    closeLoop (cup b) (cap' b) (clasp true X (pt b) ≫ X ◁ twistSign twist e (pt b)) =
      closeLoop (cup' b) (cap b)
        (clasp false X (pt (!b)) ≫ X ◁ twistSign twist e (pt (!b))) := by
  have hcomm : (twistPt b).hom ≫ twistSign twist e (pt b) =
      twistSign twist e (pt b) ≫ (twistPt b).hom :=
    twistSign_naturality e _
  rw [closeLoop_eq_left, closeLoop_eq_left]
  refine (flip_monodromy (θ := (twistPt b).hom) (θ' := (twistPt (!b)).hom)
    (cup b ≫ twistSign twist e (pt b) ▷ pt (!b)) (cap' b) ?_ (cap_eq b) ?_ X).symm
  · rw [cup'_eq, Category.assoc, Category.assoc, ← BraidedCategory.braiding_naturality_right,
      ← whisker_exchange_assoc, ← reassoc_of% cup_comp_twistSign b e]
    simp [Category.assoc]
  · have hn : twistSign twist e (pt b) ▷ pt (!b) ≫ Pivotal.monodromy (pt b) (pt (!b)) ≫
        ((twistPt b).hom ⊗ₘ (twistPt (!b)).hom) =
        Pivotal.monodromy (pt b) (pt (!b)) ≫ ((twistPt b).hom ⊗ₘ (twistPt (!b)).hom) ≫
          twistSign twist e (pt b) ▷ pt (!b) := by
      rw [← Category.assoc, ← tensorHom_id]
      erw [clasp_naturality true (twistSign twist e (pt b)) (𝟙 (pt (!b)))]
      change (Pivotal.monodromy _ _ ≫ _) ≫ _ = _
      rw [Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hcomm]
      simp
    rw [Category.assoc, hn, reassoc_of% cup_comp_twist b]

variable {α : Type*} {v w : RibbonCat} {Ψ : (v ⟶ w) → α}
  (hcirc : ∀ (b e : Bool) (X : RibbonCat),
    SlotEq Ψ (closeLoop (cup b) (cap' b) (twistSign twist e (X ⊗ pt b))) (𝟙 X))

include hcirc in
/-- A framed ring whose clasp has the sign of its framing is the opposite twist. -/
theorem ribbon_ring_self (b e : Bool) (X : RibbonCat) :
    SlotEq Ψ (closeLoop (cup b) (cap' b) (clasp e X (pt b) ≫ X ◁ twistSign twist e (pt b)))
      (twistSign twist (!e) X) := by
  have h : clasp e X (pt b) ≫ X ◁ twistSign twist e (pt b) =
      twistSign twist e (X ⊗ pt b) ≫ twistSign twist (!e) X ▷ pt b := by
    rw [twistSign_tensor twistApp_tensor e, Category.assoc, ← tensorHom_id,
      tensorHom_comp_tensorHom, twistSign_comp_not, Category.comp_id, id_tensorHom]
  rw [h, closeLoop_comp_whiskerRight]
  exact ((hcirc b e X).comp_right _).trans (SlotEq.of_eq (Category.id_comp _))

include hcirc in
/-- **A framed ring is the opposite twist of what it surrounds**, whichever way it is clasped. -/
theorem ribbon_ring (b e σ : Bool) (X : RibbonCat) :
    SlotEq Ψ (closeLoop (cup b) (cap' b) (clasp σ X (pt b) ≫ X ◁ twistSign twist e (pt b)))
      (twistSign twist (!e) X) := by
  rcases Bool.eq_or_eq_not σ e with rfl | rfl
  · exact ribbon_ring_self hcirc b σ X
  · cases b <;> cases e
    · change SlotEq Ψ
        (closeLoop (cup false) (cap' false) (clasp true X (pt false) ≫ X ◁ _)) _
      rw [closeLoop_flip false false X]
      exact ribbon_ring_self hcirc true false X
    · change SlotEq Ψ
        (closeLoop (cup' true) (cap true)
          (clasp false X (pt (!true)) ≫ X ◁ twistSign twist true (pt (!true)))) _
      rw [← closeLoop_flip true true X]
      exact ribbon_ring_self hcirc true true X
    · change SlotEq Ψ
        (closeLoop (cup true) (cap' true) (clasp true X (pt true) ≫ X ◁ _)) _
      rw [closeLoop_flip true false X]
      exact ribbon_ring_self hcirc false false X
    · change SlotEq Ψ
        (closeLoop (cup' false) (cap false)
          (clasp false X (pt (!false)) ≫ X ◁ twistSign twist true (pt (!false)))) _
      rw [← closeLoop_flip false true X]
      exact ribbon_ring_self hcirc false true X

include hcirc in
/-- **Two linked rings are the clasp of what they surround.** -/
theorem ribbon_linkedPair (b σ : Bool) (B E : RibbonCat) :
    SlotEq Ψ (linkedPair (cup b) (cap' b) σ B E) (clasp σ B E) :=
  linkedPair_slotEq _ _ (θ := twist) twistApp_tensor (cup_comp_twistSign b)
    (ribbon_ring hcirc b) σ B E

end FiniteTypeFoundations.LinkedRings

end
