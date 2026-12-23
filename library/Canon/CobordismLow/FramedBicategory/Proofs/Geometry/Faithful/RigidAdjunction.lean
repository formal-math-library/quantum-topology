import Canon.Other.Proofs.Lemmas.Category.AdjunctionFrobenius
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Circles at a left adjoint without automorphisms

If a left adjoint `l` of `r` has no automorphisms, adjunctions between 1-morphisms isomorphic to
`l` and `r` have, along any isomorphisms, the units and counits of the given ones. Hence, if `l`
is also right adjoint to `r`, pastings of such units and counits with any isomorphisms, on circles
`(L ≫ w) ≫ ev` isomorphic to `l ≫ r`, are the operations of `l ≫ r`.

## Main results

* `CobordismLow.unit_eq_of_rigid`, `CobordismLow.counit_eq_of_rigid` and their mirrors.
* `CobordismLow.circleMul_of_rigid`, `circleOne_of_rigid`, `circleCounit_of_rigid`,
  `circlePair_of_rigid`: the operations on circles.
-/

universe w v u

open CategoryTheory Bicategory

namespace CobordismLow

variable {B : Type u} [Bicategory.{w, v} B]

section Conjugate

variable {c d : B} {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : r₁ ⟶ r₂)

/-- A unit followed by a conjugate is the other unit followed by the 2-morphism. -/
theorem unit_conjugateEquiv_symm :
    adj₂.unit ≫ (conjugateEquiv adj₁ adj₂).symm α ▷ r₂ = adj₁.unit ≫ l₁ ◁ α := by
  rw [conjugateEquiv_symm_apply']
  calc _ = 𝟙 _ ⊗≫ (𝟙 c ◁ adj₂.unit ≫ adj₁.unit ▷ (l₂ ≫ r₂)) ⊗≫ l₁ ◁ α ▷ (l₂ ≫ r₂) ⊗≫
        l₁ ◁ adj₂.counit ▷ r₂ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ adj₁.unit ⊗≫ l₁ ◁ (r₁ ◁ adj₂.unit ≫ α ▷ (l₂ ≫ r₂)) ⊗≫
        l₁ ◁ adj₂.counit ▷ r₂ ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ adj₁.unit ⊗≫ l₁ ◁ α ⊗≫ l₁ ◁ rightZigzag adj₂.unit adj₂.counit ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; dsimp [rightZigzag]; bicategory
    _ = _ := by rw [adj₂.right_triangle]; bicategory

/-- A conjugate followed by a counit is the 2-morphism followed by the other counit. -/
theorem counit_conjugateEquiv_symm :
    r₁ ◁ (conjugateEquiv adj₁ adj₂).symm α ≫ adj₁.counit = α ▷ l₂ ≫ adj₂.counit := by
  rw [conjugateEquiv_symm_apply']
  calc _ = 𝟙 _ ⊗≫ r₁ ◁ adj₁.unit ▷ l₂ ⊗≫
        ((r₁ ≫ l₁) ◁ (α ▷ l₂ ≫ adj₂.counit) ≫ adj₁.counit ▷ 𝟙 d) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ rightZigzag adj₁.unit adj₁.counit ▷ l₂ ⊗≫ (α ▷ l₂ ≫ adj₂.counit) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; dsimp [rightZigzag]; bicategory
    _ = _ := by rw [adj₁.right_triangle]; bicategory

end Conjugate

variable {o P : B} {l : o ⟶ P} {r : P ⟶ o}

/-- Isomorphisms onto a 1-morphism without automorphisms are equal. -/
theorem hom_eq_of_rigid (hl : ∀ t : l ⟶ l, IsIso t → t = 𝟙 l) {X : o ⟶ P} (f g : X ⟶ l)
    [IsIso f] [IsIso g] : f = g := by
  rw [← IsIso.hom_inv_id_assoc f g, hl (inv f ≫ g) inferInstance, Category.comp_id]

variable (adj : l ⊣ r) (adj' : r ⊣ l) (hl : ∀ t : l ⟶ l, IsIso t → t = 𝟙 l)
  {L R : o ⟶ P} {ev : P ⟶ o} (adjL : L ⊣ ev) (adjR : ev ⊣ R) (κ : ev ≅ r)

include hl in
/-- The unit at isomorphic 1-morphisms is the unit. -/
theorem unit_eq_of_rigid (a : L ≅ l) :
    adjL.unit ≫ a.hom ▷ ev ≫ l ◁ κ.hom = adj.unit := by
  rw [← whisker_exchange, ← reassoc_of% unit_conjugateEquiv_symm adjL adj κ.hom,
    ← comp_whiskerRight, hl ((conjugateEquiv adjL adj).symm κ.hom ≫ a.hom) inferInstance,
    id_whiskerRight, Category.comp_id]

include hl in
/-- The counit at isomorphic 1-morphisms is the counit. -/
theorem counit_eq_of_rigid (a : L ≅ l) :
    adjL.counit = κ.hom ▷ L ≫ r ◁ a.hom ≫ adj.counit := by
  have h : (conjugateEquiv adjL adj).symm κ.hom = a.inv := by
    rw [← cancel_mono a.hom, Iso.inv_hom_id,
      hl ((conjugateEquiv adjL adj).symm κ.hom ≫ a.hom) inferInstance]
  rw [← whisker_exchange_assoc, ← counit_conjugateEquiv_symm adjL adj κ.hom, h,
    ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]

include hl in
/-- Conjugation takes an isomorphism to the only one onto the rigid 1-morphism. -/
theorem conjugateEquiv_symm_hom_eq_inv (b : R ≅ l) :
    (conjugateEquiv adjR adj').symm b.hom = κ.inv := by
  rw [Equiv.symm_apply_eq]
  exact hom_eq_of_rigid hl _ _

include hl in
/-- The unit of a right adjoint at isomorphic 1-morphisms is the unit. -/
theorem unit_eq_of_rigid' (b : R ≅ l) :
    adjR.unit = adj'.unit ≫ r ◁ b.inv ≫ κ.inv ▷ R := by
  rw [whisker_exchange, ← conjugateEquiv_symm_hom_eq_inv adj' hl adjR κ b,
    reassoc_of% unit_conjugateEquiv_symm adjR adj' b.hom, ← whiskerLeft_comp, Iso.hom_inv_id,
    whiskerLeft_id, Category.comp_id]

include hl in
/-- The counit of a right adjoint at isomorphic 1-morphisms is the counit. -/
theorem counit_eq_of_rigid' (b : R ≅ l) :
    adjR.counit = b.hom ▷ ev ≫ l ◁ κ.hom ≫ adj'.counit := by
  rw [← whisker_exchange_assoc, ← counit_conjugateEquiv_symm adjR adj' b.hom,
    conjugateEquiv_symm_hom_eq_inv adj' hl adjR κ b, ← whiskerLeft_comp_assoc, Iso.hom_inv_id,
    whiskerLeft_id, Category.id_comp]

variable {w₀ wp wq ws wm : P ⟶ P}

include hl in
/-- A birth of a circle is the unit. -/
theorem circleOne_of_rigid (i : L ≅ L ≫ w₀) (a : L ≫ w₀ ≅ l) :
    (adjL.unit ≫ i.hom ▷ ev) ≫ a.hom ▷ ev ≫ l ◁ κ.hom = adj.monObj.one := by
  rw [Category.assoc, ← comp_whiskerRight_assoc]
  exact unit_eq_of_rigid adj hl adjL κ (i ≪≫ a)

include hl in
/-- A death of a circle is the counit. -/
theorem circleCounit_of_rigid (e : L ≫ w₀ ≅ R) (a : L ≫ w₀ ≅ l) :
    (l ◁ κ.inv ≫ a.inv ▷ ev) ≫ e.hom ▷ ev ≫ adjR.counit = adj'.comonObj_o.counit := by
  rw [counit_eq_of_rigid' adj' hl adjR κ (e.symm ≪≫ a), ← comp_whiskerRight_assoc,
    Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc, Category.assoc, inv_hom_whiskerRight_assoc,
    whiskerLeft_inv_hom_assoc]
  rfl

include hl in
/-- A merging of two circles is the product. -/
theorem circleMul_of_rigid (a₀ : L ≅ l) (ap : L ≫ wp ≅ l) (aq : L ≫ wq ≅ l) (aS : L ≫ ws ≅ l)
    (Pq : wq ≅ 𝟙 P) (A : (L ≫ wp) ≫ wq ≅ L ≫ ws) :
    ((l ◁ κ.inv ≫ ap.inv ▷ ev) ▷ (l ≫ r) ≫
        ((L ≫ wp) ≫ ev) ◁ (l ◁ κ.inv ≫ aq.inv ▷ ev)) ≫
      ((α_ (L ≫ wp) ev ((L ≫ wq) ≫ ev)).hom ≫ (L ≫ wp) ◁ ((α_ ev (L ≫ wq) ev).inv ≫
        ((α_ ev L wq).inv ≫ adjL.counit ▷ wq ≫ (λ_ wq).hom) ▷ ev) ≫
        (α_ (L ≫ wp) wq ev).inv ≫ A.hom ▷ ev) ≫ aS.hom ▷ ev ≫ l ◁ κ.hom =
      adj.monObj.mul := by
  let cp := whiskerRightIso ap ev ≪≫ whiskerLeftIso l κ
  let cq := whiskerRightIso aq ev ≪≫ whiskerLeftIso l κ
  change (cp.inv ▷ (l ≫ r) ≫ ((L ≫ wp) ≫ ev) ◁ cq.inv) ≫ _ = _
  rw [← whisker_exchange, Category.assoc, show (l ≫ r) ◁ cq.inv = inv ((l ≫ r) ◁ cq.hom) by simp,
    IsIso.inv_comp_eq, show cp.inv ▷ ((L ≫ wq) ≫ ev) = inv (cp.hom ▷ ((L ≫ wq) ≫ ev)) by simp,
    IsIso.inv_comp_eq]
  simp only [cp, cq, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  have hA : A.hom ≫ aS.hom = ap.hom ▷ wq ≫ l ◁ Pq.hom ≫ (ρ_ l).hom :=
    hom_eq_of_rigid hl _ _
  have hq : aq.hom = L ◁ Pq.hom ≫ (ρ_ L).hom ≫ a₀.hom := hom_eq_of_rigid hl _ _
  have hA' : ((L ≫ wp) ≫ wq) ◁ 𝟙 ev ≫ A.hom ▷ ev ≫ aS.hom ▷ ev =
      (ap.hom ▷ wq ≫ l ◁ Pq.hom ≫ (ρ_ l).hom) ▷ ev := by
    rw [← comp_whiskerRight, hA, whiskerLeft_id, Category.id_comp]
  rw [counit_eq_of_rigid adj hl adjL κ a₀, hq]
  calc _ = 𝟙 _ ⊗≫ (L ≫ wp) ◁ (κ.hom ▷ L ≫ r ◁ a₀.hom ≫ adj.counit) ▷ wq ▷ ev ⊗≫
        (((L ≫ wp) ≫ wq) ◁ 𝟙 ev ≫ A.hom ▷ ev ≫ aS.hom ▷ ev) ⊗≫ l ◁ κ.hom := by bicategory
    _ = 𝟙 _ ⊗≫ ((L ≫ wp) ◁ (κ.hom ▷ L ≫ r ◁ a₀.hom ≫ adj.counit) ▷ wq ≫
          ap.hom ▷ (𝟙 P ≫ wq)) ▷ ev ⊗≫ l ◁ Pq.hom ▷ ev ⊗≫ l ◁ κ.hom := by
      rw [hA']; bicategory
    _ = 𝟙 _ ⊗≫ ap.hom ▷ (ev ≫ L ≫ wq ≫ ev) ⊗≫
        l ◁ ((κ.hom ▷ L ≫ r ◁ a₀.hom ≫ adj.counit) ▷ (wq ≫ ev) ≫
          𝟙 P ◁ (Pq.hom ▷ ev ⊗≫ κ.hom)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ap.hom ▷ (ev ≫ L ≫ wq ≫ ev) ⊗≫
        l ◁ ((ev ◁ L ◁ (Pq.hom ▷ ev ⊗≫ κ.hom)) ≫ κ.hom ▷ (L ≫ r)) ⊗≫
        l ◁ r ◁ a₀.hom ▷ r ⊗≫ l ◁ adj.counit ▷ r ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ap.hom ▷ (ev ≫ L ≫ wq ≫ ev) ⊗≫ l ◁ κ.hom ▷ (L ≫ wq ≫ ev) ⊗≫
        l ◁ r ◁ (L ◁ Pq.hom ▷ ev ⊗≫ (L ◁ κ.hom ≫ a₀.hom ▷ r)) ⊗≫
        l ◁ adj.counit ▷ r ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = (ap.hom ▷ ev ≫ l ◁ κ.hom) ▷ ((L ≫ wq) ≫ ev) ≫
        (l ≫ r) ◁ ((L ◁ Pq.hom ≫ (ρ_ L).hom ≫ a₀.hom) ▷ ev ≫ l ◁ κ.hom) ≫
          (𝟙 ((l ≫ r) ≫ l ≫ r) ⊗≫ l ◁ adj.counit ▷ r ⊗≫ 𝟙 (l ≫ r)) := by
      rw [whisker_exchange]; bicategory
    _ = _ := rfl

include hl in
/-- A birth of two circles is the coproduct of the unit. -/
theorem circlePair_of_rigid (a₂ : L ≫ w₀ ≅ l) (ap : L ≫ wp ≅ l) (aq : L ≫ wq ≅ l)
    (Pm : wm ≅ 𝟙 P) (i : L ≅ (L ≫ wp) ≫ wm) (e : L ≫ w₀ ≅ R)
    (j : (L ≫ w₀) ≫ wm ≅ L ≫ wq) :
    (adjL.unit ≫ i.hom ▷ ev ≫ (α_ (L ≫ wp) wm ev).hom ≫
        (L ≫ wp) ◁ ((λ_ (wm ≫ ev)).inv ≫ (adjR.unit ≫ ev ◁ e.inv) ▷ (wm ≫ ev) ≫
          (α_ ev (L ≫ w₀) (wm ≫ ev)).hom ≫
            ev ◁ ((α_ (L ≫ w₀) wm ev).inv ≫ j.hom ▷ ev)) ≫
        (α_ (L ≫ wp) ev ((L ≫ wq) ≫ ev)).inv) ≫
      (ap.hom ▷ ev ≫ l ◁ κ.hom) ▷ ((L ≫ wq) ≫ ev) ≫
        (l ≫ r) ◁ (aq.hom ▷ ev ≫ l ◁ κ.hom) =
      adj.monObj.one ≫ adj'.comonObj_o.comul := by
  have hi : i.hom ≫ ap.hom ▷ wm ≫ l ◁ Pm.hom ≫ (ρ_ l).hom = (i ≪≫ whiskerRightIso ap wm ≪≫
      whiskerLeftIso l Pm ≪≫ ρ_ l).hom := rfl
  have hj : a₂.inv ▷ wm ≫ j.hom ≫ aq.hom = l ◁ Pm.hom ≫ (ρ_ l).hom := hom_eq_of_rigid hl _ _
  have hb : adjR.unit ≫ ev ◁ e.inv =
      adj'.unit ≫ r ◁ a₂.inv ≫ κ.inv ▷ (L ≫ w₀) := by
    rw [unit_eq_of_rigid' adj' hl adjR κ (e.symm ≪≫ a₂), Category.assoc, Category.assoc,
      ← whisker_exchange, Iso.trans_inv, whiskerLeft_comp_assoc, Iso.symm_inv,
      ← whiskerLeft_comp_assoc r e.hom, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
  rw [hb]
  calc _ = 𝟙 _ ⊗≫ adjL.unit ⊗≫ i.hom ▷ ev ⊗≫
        ((L ≫ wp) ◁ ((λ_ (wm ≫ ev)).inv ≫ adj'.unit ▷ (wm ≫ ev) ⊗≫
            r ◁ a₂.inv ▷ (wm ≫ ev) ⊗≫ (κ.inv ▷ ((L ≫ w₀) ≫ wm ≫ ev) ≫
              ev ◁ ((α_ (L ≫ w₀) wm ev).inv ≫ j.hom ▷ ev))) ≫
          ap.hom ▷ (ev ≫ (L ≫ wq) ≫ ev)) ⊗≫
        l ◁ κ.hom ▷ ((L ≫ wq) ≫ ev) ⊗≫ l ◁ r ◁ (aq.hom ▷ ev ≫ l ◁ κ.hom) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ adjL.unit ⊗≫ (i.hom ≫ ap.hom ▷ wm) ▷ ev ⊗≫
        l ◁ ((λ_ (wm ≫ ev)).inv ≫ adj'.unit ▷ (wm ≫ ev) ⊗≫
          r ◁ a₂.inv ▷ (wm ≫ ev) ⊗≫ (κ.inv ▷ ((L ≫ w₀) ≫ wm ≫ ev) ≫
            ev ◁ ((α_ (L ≫ w₀) wm ev).inv ≫ j.hom ▷ ev)) ⊗≫ κ.hom ▷ ((L ≫ wq) ≫ ev) ⊗≫
              r ◁ (aq.hom ▷ ev ≫ l ◁ κ.hom)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ adjL.unit ⊗≫ (i.hom ≫ ap.hom ▷ wm) ▷ ev ⊗≫
        l ◁ ((λ_ (wm ≫ ev)).inv ≫ adj'.unit ▷ (wm ≫ ev) ⊗≫
          r ◁ (a₂.inv ▷ wm ≫ j.hom) ▷ ev ⊗≫ (κ.inv ≫ κ.hom) ▷ ((L ≫ wq) ≫ ev) ⊗≫
            r ◁ (aq.hom ▷ ev ≫ l ◁ κ.hom)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ adjL.unit ⊗≫ (i.hom ≫ ap.hom ▷ wm) ▷ ev ⊗≫
        l ◁ ((λ_ (wm ≫ ev)).inv ≫ adj'.unit ▷ (wm ≫ ev) ⊗≫
          r ◁ (a₂.inv ▷ wm ≫ j.hom ≫ aq.hom) ▷ ev ⊗≫ r ◁ l ◁ κ.hom) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ adjL.unit ⊗≫ (i.hom ≫ ap.hom ▷ wm) ▷ ev ⊗≫
        l ◁ (adj'.unit ▷ (wm ≫ ev) ≫ (r ≫ l) ◁ (Pm.hom ▷ ev ⊗≫ κ.hom)) ⊗≫ 𝟙 _ := by
      rw [hj]; bicategory
    _ = 𝟙 _ ⊗≫ (adjL.unit ≫ (i.hom ≫ ap.hom ▷ wm ≫ l ◁ Pm.hom ≫ (ρ_ l).hom) ▷ ev ≫
          l ◁ κ.hom) ⊗≫ l ◁ adj'.unit ▷ r ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by
      rw [hi, unit_eq_of_rigid adj hl adjL κ]
      change _ = adj.unit ≫ (𝟙 (l ≫ r) ⊗≫ l ◁ adj'.unit ▷ r ⊗≫ 𝟙 ((l ≫ r) ≫ l ≫ r))
      bicategory

end CobordismLow
