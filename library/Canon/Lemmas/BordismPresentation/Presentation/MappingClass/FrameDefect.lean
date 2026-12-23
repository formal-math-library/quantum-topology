/-
The slide of a unit at the second input is carried without defect.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.FrameLinear
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.RightUnitAssoc
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The slide of the unit has no defect

The defect with which the unit followed by the product is carried by the slide of the unit and
the associator is the failure of the right unitor to be compatible with the associator, hence
trivial.

## Main results

* `BordismPresentation.MappingClass.frameDefect_eq_refl`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

section Deduction

variable {B : Type*} [Bicategory B] {V W X X' X'' Y Z : B}

/-- The right unitor of a product being that of its second factor through
the associator, a unit at the second input is carried. -/
theorem unit_carried {E₁ : W ⟶ X} {e₂ : X ⟶ Y} {a' : Y ⟶ Z} {a : Z ⟶ Y} {n : Z ⟶ W} {m : W ⟶ V}
    {n' : Y ⟶ W} {a₁' : X ⟶ X'} {a₁ : X' ⟶ X} {f : X' ⟶ Z} {g : X' ⟶ X''} {v : X'' ⟶ W}
    {r : X'' ⟶ V} {r' : V ⟶ X''} {rW : X' ⟶ W} {rW' : W ⟶ X'} {R₁ : X ⟶ W}
    (α : n ≫ m ≅ a ≫ n' ≫ m) (cnt : a' ≫ a ≅ 𝟙 Y) (na : e₂ ≫ a' ≅ a₁' ≫ f)
    (σ : f ≫ n ≅ g ≫ v) (q : v ≫ m ≅ r) (N : g ≫ r ≅ rW ≫ m) (nr : rW' ≫ g ≅ m ≫ r')
    (rit : E₁ ≫ a₁' ≅ rW') (cr : r' ≫ r ≅ 𝟙 V) (crW : rW' ≫ rW ≅ 𝟙 W)
    (nat : f ≫ a ≅ a₁ ≫ e₂) (c : e₂ ≫ n' ≅ R₁) (rho : a₁ ≫ R₁ ≅ rW)
    (cnt₁ : a₁' ≫ a₁ ≅ 𝟙 X) (εX : E₁ ≫ R₁ ≅ 𝟙 W)
    (hK : f ◁ α.hom ⊗≫ nat.hom ▷ (n' ≫ m) ⊗≫ a₁ ◁ c.hom ▷ m ⊗≫ rho.hom ▷ m ⊗≫ 𝟙 (rW ≫ m) =
      𝟙 _ ⊗≫ σ.hom ▷ m ⊗≫ g ◁ q.hom ⊗≫ N.hom)
    (h₁ : 𝟙 (e₂ ≫ a' ≫ a) ⊗≫ na.hom ▷ a ⊗≫ a₁' ◁ nat.hom ⊗≫ cnt₁.hom ▷ e₂ ⊗≫ 𝟙 e₂ =
      𝟙 _ ⊗≫ e₂ ◁ cnt.hom ⊗≫ 𝟙 _)
    (h₂ : 𝟙 (E₁ ≫ a₁' ≫ a₁ ≫ R₁) ⊗≫ (E₁ ≫ a₁') ◁ rho.hom ⊗≫ rit.hom ▷ rW ⊗≫ crW.hom =
      𝟙 _ ⊗≫ E₁ ◁ cnt₁.hom ▷ R₁ ⊗≫ εX.hom)
    (h₃ : 𝟙 (rW' ≫ g ≫ r) ⊗≫ nr.hom ▷ r ⊗≫ m ◁ cr.hom ⊗≫ 𝟙 m =
      𝟙 _ ⊗≫ rW' ◁ N.hom ⊗≫ crW.hom ▷ m ⊗≫ 𝟙 _) :
    𝟙 ((E₁ ≫ e₂) ≫ n' ≫ m) ⊗≫ (E₁ ≫ e₂) ◁ cnt.inv ▷ (n' ≫ m) ⊗≫
        (E₁ ≫ e₂ ≫ a') ◁ α.inv ⊗≫ E₁ ◁ na.hom ▷ (n ≫ m) ⊗≫ (E₁ ≫ a₁') ◁ σ.hom ▷ m ⊗≫
        rit.hom ▷ (g ≫ v ≫ m) ⊗≫ nr.hom ▷ (v ≫ m) ⊗≫ m ◁ r' ◁ q.hom ⊗≫ m ◁ cr.hom ⊗≫ 𝟙 m =
      𝟙 _ ⊗≫ E₁ ◁ c.hom ▷ m ⊗≫ εX.hom ▷ m ⊗≫ 𝟙 m := by
  calc _ = 𝟙 _ ⊗≫ (E₁ ≫ e₂) ◁ cnt.inv ▷ (n' ≫ m) ⊗≫
        (E₁ ≫ e₂ ≫ a') ◁ α.inv ⊗≫ E₁ ◁ na.hom ▷ (n ≫ m) ⊗≫ (E₁ ≫ a₁') ◁ σ.hom ▷ m ⊗≫
        rit.hom ▷ (g ≫ v ≫ m) ⊗≫ (nr.hom ▷ (v ≫ m) ≫ (m ≫ r') ◁ q.hom) ⊗≫ m ◁ cr.hom ⊗≫ 𝟙 m := by
        bicategory
    _ = 𝟙 _ ⊗≫ (E₁ ≫ e₂) ◁ cnt.inv ▷ (n' ≫ m) ⊗≫
        (E₁ ≫ e₂ ≫ a') ◁ α.inv ⊗≫ E₁ ◁ na.hom ▷ (n ≫ m) ⊗≫ (E₁ ≫ a₁') ◁ σ.hom ▷ m ⊗≫
        (rit.hom ▷ (g ≫ v ≫ m) ≫ rW' ◁ g ◁ q.hom) ⊗≫
        (𝟙 (rW' ≫ g ≫ r) ⊗≫ nr.hom ▷ r ⊗≫ m ◁ cr.hom ⊗≫ 𝟙 m) := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (E₁ ≫ e₂) ◁ cnt.inv ▷ (n' ≫ m) ⊗≫
        (E₁ ≫ e₂ ≫ a') ◁ α.inv ⊗≫ E₁ ◁ na.hom ▷ (n ≫ m) ⊗≫ (E₁ ≫ a₁') ◁ σ.hom ▷ m ⊗≫
        (E₁ ≫ a₁') ◁ g ◁ q.hom ⊗≫
        (rit.hom ▷ (g ≫ r) ≫ rW' ◁ N.hom) ⊗≫ crW.hom ▷ m ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, h₃]; bicategory
    _ = 𝟙 _ ⊗≫ (E₁ ≫ e₂) ◁ cnt.inv ▷ (n' ≫ m) ⊗≫
        (E₁ ≫ e₂ ≫ a') ◁ α.inv ⊗≫ E₁ ◁ na.hom ▷ (n ≫ m) ⊗≫
        (E₁ ≫ a₁') ◁ (𝟙 ((f ≫ n) ≫ m) ⊗≫ (𝟙 _ ⊗≫ σ.hom ▷ m ⊗≫ g ◁ q.hom ⊗≫ N.hom :
          f ≫ n ≫ m ⟶ rW ≫ m)) ⊗≫
        rit.hom ▷ (rW ≫ m) ⊗≫ crW.hom ▷ m ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (E₁ ≫ e₂) ◁ cnt.inv ▷ (n' ≫ m) ⊗≫
        E₁ ◁ ((e₂ ≫ a') ◁ α.inv ≫ na.hom ▷ (n ≫ m)) ⊗≫ (E₁ ≫ a₁' ≫ f) ◁ α.hom ⊗≫
        E₁ ◁ a₁' ◁ nat.hom ▷ (n' ≫ m) ⊗≫ E₁ ◁ a₁' ◁ a₁ ◁ c.hom ▷ m ⊗≫
        (𝟙 (E₁ ≫ a₁' ≫ a₁ ≫ R₁) ⊗≫ (E₁ ≫ a₁') ◁ rho.hom ⊗≫ rit.hom ▷ rW ⊗≫ crW.hom) ▷ m ⊗≫
        𝟙 _ := by
        rw [← hK]; bicategory
    _ = 𝟙 _ ⊗≫ (E₁ ≫ e₂) ◁ cnt.inv ▷ (n' ≫ m) ⊗≫
        E₁ ◁ na.hom ▷ (a ≫ n' ≫ m) ⊗≫ (E₁ ≫ a₁' ≫ f) ◁ (α.inv ≫ α.hom) ⊗≫
        E₁ ◁ a₁' ◁ nat.hom ▷ (n' ≫ m) ⊗≫
        E₁ ◁ ((a₁' ≫ a₁) ◁ (c.hom ▷ m) ≫ cnt₁.hom ▷ (R₁ ≫ m)) ⊗≫ εX.hom ▷ m ⊗≫ 𝟙 _ := by
        rw [h₂, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (E₁ ≫ e₂) ◁ cnt.inv ▷ (n' ≫ m) ⊗≫
        E₁ ◁ (𝟙 (e₂ ≫ a' ≫ a) ⊗≫ na.hom ▷ a ⊗≫ a₁' ◁ nat.hom ⊗≫ cnt₁.hom ▷ e₂ ⊗≫ 𝟙 e₂) ▷
          (n' ≫ m) ⊗≫ E₁ ◁ c.hom ▷ m ⊗≫ εX.hom ▷ m ⊗≫ 𝟙 _ := by
        rw [α.inv_hom_id, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (E₁ ≫ e₂) ◁ (cnt.inv ≫ cnt.hom) ▷ (n' ≫ m) ⊗≫ E₁ ◁ c.hom ▷ m ⊗≫
        εX.hom ▷ m ⊗≫ 𝟙 _ := by rw [h₁]; bicategory
    _ = _ := by rw [cnt.inv_hom_id]; bicategory


variable {B : Type*} [Bicategory B] {W X X' V : B}

/-- The shift of an inverse right unitor against the right unitor. -/
theorem unitShift_cancel {E₁ : W ⟶ X} {a₁' : X ⟶ X'} {a₁ : X' ⟶ X} {R₁ : X ⟶ W} {rW : X' ⟶ W}
    {rW' : W ⟶ X'} (cnt₁ : a₁' ≫ a₁ ≅ 𝟙 X) (εX : E₁ ≫ R₁ ≅ 𝟙 W) (ηR : 𝟙 X' ≅ rW ≫ rW')
    (crW : rW' ≫ rW ≅ 𝟙 W) (ρ' : rW ≅ a₁ ≫ R₁)
    (h : leftZigzag ηR.hom crW.hom = (λ_ rW).hom ≫ (ρ_ rW).inv) :
    𝟙 (E₁ ≫ a₁' ≫ a₁ ≫ R₁) ⊗≫ (E₁ ≫ a₁') ◁ ρ'.inv ⊗≫
        (whiskerLeftIso E₁ ((ρ_ _).symm ≪≫ whiskerLeftIso a₁' (ηR ≪≫
            whiskerRightIso ρ' rW' ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso cnt₁ _ ≪≫ λ_ _) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso εX _ ≪≫ λ_ _).hom ▷ rW ⊗≫ crW.hom =
      𝟙 _ ⊗≫ E₁ ◁ cnt₁.hom ▷ R₁ ⊗≫ εX.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ (E₁ ≫ a₁') ◁ ρ'.inv ⊗≫ (E₁ ≫ a₁') ◁ ηR.hom ▷ rW ⊗≫
        (E₁ ≫ a₁') ◁ ρ'.hom ▷ (rW' ≫ rW) ⊗≫ E₁ ◁ cnt₁.hom ▷ (R₁ ≫ rW' ≫ rW) ⊗≫
        (εX.hom ▷ (rW' ≫ rW) ≫ 𝟙 W ◁ crW.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (E₁ ≫ a₁') ◁ ρ'.inv ⊗≫ (E₁ ≫ a₁') ◁ ηR.hom ▷ rW ⊗≫
        (E₁ ≫ a₁') ◁ ρ'.hom ▷ (rW' ≫ rW) ⊗≫
        E₁ ◁ (cnt₁.hom ▷ (R₁ ≫ rW' ≫ rW) ≫ 𝟙 X ◁ R₁ ◁ crW.hom) ⊗≫ εX.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (E₁ ≫ a₁') ◁ ρ'.inv ⊗≫ (E₁ ≫ a₁') ◁ ηR.hom ▷ rW ⊗≫
        (E₁ ≫ a₁') ◁ (ρ'.hom ▷ (rW' ≫ rW) ≫ (a₁ ≫ R₁) ◁ crW.hom) ⊗≫
        E₁ ◁ cnt₁.hom ▷ R₁ ⊗≫ εX.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (E₁ ≫ a₁') ◁ ρ'.inv ⊗≫ (E₁ ≫ a₁') ◁ leftZigzag ηR.hom crW.hom ⊗≫
        (E₁ ≫ a₁') ◁ ρ'.hom ⊗≫ E₁ ◁ cnt₁.hom ▷ R₁ ⊗≫ εX.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, leftZigzag]; bicategory
    _ = 𝟙 _ ⊗≫ (E₁ ≫ a₁') ◁ (ρ'.inv ≫ ρ'.hom) ⊗≫ E₁ ◁ cnt₁.hom ▷ R₁ ⊗≫ εX.hom := by
        rw [h]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The naturality of a counit, with an inverse square. -/
theorem naturality_square_inv {x y : B} {g : x ⟶ y} {r : y ⟶ V} {m : W ⟶ V} {r' : V ⟶ y}
    {rW : x ⟶ W} {rW' : W ⟶ x} (nr : rW' ≫ g ≅ m ≫ r') (N : g ≫ r ≅ rW ≫ m)
    (cr : r' ≫ r ≅ 𝟙 V) (crW : rW' ≫ rW ≅ 𝟙 W)
    (h : m ◁ cr.hom ≫ (ρ_ m).hom ≫ (λ_ m).inv =
      ((α_ m r' r).inv ≫ nr.inv ▷ r ≫ (α_ rW' g r).hom ≫ rW' ◁ N.hom ≫ (α_ rW' rW m).inv) ≫
        crW.hom ▷ m) :
    𝟙 (rW' ≫ g ≫ r) ⊗≫ nr.hom ▷ r ⊗≫ m ◁ cr.hom ⊗≫ 𝟙 m =
      𝟙 _ ⊗≫ rW' ◁ N.hom ⊗≫ crW.hom ▷ m ⊗≫ 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ nr.hom ▷ r ⊗≫ (m ◁ cr.hom ≫ (ρ_ m).hom ≫ (λ_ m).inv) ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ (nr.hom ≫ nr.inv) ▷ r ⊗≫ rW' ◁ N.hom ⊗≫ crW.hom ▷ m ⊗≫ 𝟙 _ := by
        rw [h]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The naturality of a counit, with both squares. -/
theorem counit_square {x y z : B} {e₂ : X ⟶ y} {a' : y ⟶ z} {a : z ⟶ y} {f : x ⟶ z}
    {a₁' : X ⟶ x} {a₁ : x ⟶ X} (na : e₂ ≫ a' ≅ a₁' ≫ f) (nat : f ≫ a ≅ a₁ ≫ e₂)
    (cnt : a' ≫ a ≅ 𝟙 y) (cnt₁ : a₁' ≫ a₁ ≅ 𝟙 X)
    (h : e₂ ◁ cnt.hom ≫ (ρ_ e₂).hom ≫ (λ_ e₂).inv =
      ((α_ e₂ a' a).inv ≫ na.hom ▷ a ≫ (α_ a₁' f a).hom ≫ a₁' ◁ nat.hom ≫ (α_ a₁' a₁ e₂).inv) ≫
        cnt₁.hom ▷ e₂) :
    𝟙 (e₂ ≫ a' ≫ a) ⊗≫ na.hom ▷ a ⊗≫ a₁' ◁ nat.hom ⊗≫ cnt₁.hom ▷ e₂ ⊗≫ 𝟙 e₂ =
      𝟙 _ ⊗≫ e₂ ◁ cnt.hom ⊗≫ 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ (((α_ e₂ a' a).inv ≫ na.hom ▷ a ≫ (α_ a₁' f a).hom ≫ a₁' ◁ nat.hom ≫
        (α_ a₁' a₁ e₂).inv) ≫ cnt₁.hom ▷ e₂) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← h]; bicategory

/-- A composite through a pseudofunctor. -/
theorem mapped_contractUnit {E : Type*} [Bicategory E] (T : B ⥤ᵖ E) {p : W ⟶ X} {e : X ⟶ X'}
    {n : X' ⟶ W} {r : X ⟶ W} (q : e ≫ n ≅ r) (c : p ≫ r ≅ 𝟙 W) :
    (T.mapComp (p ≫ e) n).hom ≫ (T.mapComp p e).hom ▷ T.map n ≫ (α_ _ _ _).hom ≫
        T.map p ◁ ((T.mapComp e n).inv ≫ T.map₂ q.hom) ≫
        (T.mapComp p r).inv ≫ T.map₂ c.hom ≫ (T.mapId W).hom =
      T.map₂ (α_ p e n ≪≫ whiskerLeftIso p q ≪≫ c).hom ≫ (T.mapId W).hom := by
  simp

/-- The two sides of the carrying of a contraction, expanded. -/
theorem carried_expand {Y Z X'' : B} {R : W ⟶ Y} {P : W ⟶ W} {E₁ : W ⟶ X} {e₂ : X ⟶ Y}
    {a' : Y ⟶ Z} {a : Z ⟶ Y} {n : Z ⟶ W} {m : W ⟶ V} {n' : Y ⟶ W} {a₁' : X ⟶ X'} {f : X' ⟶ Z}
    {g : X' ⟶ X''} {v : X'' ⟶ W} {r : X'' ⟶ V} {r' : V ⟶ X''} {rW' : W ⟶ X'} {R₁ : X ⟶ W}
    (C₁ : P ≅ R ≫ n') (C₂ : R ≅ E₁ ≫ e₂)
    (α : n ≫ m ≅ a ≫ n' ≫ m) (cnt : a' ≫ a ≅ 𝟙 Y) (na : e₂ ≫ a' ≅ a₁' ≫ f)
    (σ : f ≫ n ≅ g ≫ v) (q : v ≫ m ≅ r) (nr : rW' ≫ g ≅ m ≫ r') (rit : E₁ ≫ a₁' ≅ rW')
    (cr : r' ≫ r ≅ 𝟙 V) (c : e₂ ≫ n' ≅ R₁) (εX : E₁ ≫ R₁ ≅ 𝟙 W) (T : P ⟶ 𝟙 W)
    (H : 𝟙 ((E₁ ≫ e₂) ≫ n' ≫ m) ⊗≫ (E₁ ≫ e₂) ◁ cnt.inv ▷ (n' ≫ m) ⊗≫
        (E₁ ≫ e₂ ≫ a') ◁ α.inv ⊗≫ E₁ ◁ na.hom ▷ (n ≫ m) ⊗≫ (E₁ ≫ a₁') ◁ σ.hom ▷ m ⊗≫
        rit.hom ▷ (g ≫ v ≫ m) ⊗≫ nr.hom ▷ (v ≫ m) ⊗≫ m ◁ r' ◁ q.hom ⊗≫ m ◁ cr.hom ⊗≫ 𝟙 m =
      𝟙 _ ⊗≫ E₁ ◁ c.hom ▷ m ⊗≫ εX.hom ▷ m ⊗≫ 𝟙 m)
    (hE : C₁.hom ≫ C₂.hom ▷ n' ≫ (α_ E₁ e₂ n').hom ≫ E₁ ◁ c.hom ≫ εX.hom = T) :
    (whiskerRightIso C₁ m ≪≫ α_ R n' m ≪≫ whiskerLeftIso R (invAssoc cnt α).symm ≪≫
          (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerRightIso C₂ (a' ≫ n) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso E₁ ((α_ _ _ _).symm ≪≫ whiskerRightIso na n ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso a₁' σ ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso rit g ≪≫ nr) v ≪≫ α_ _ _ _) m ≪≫
        α_ _ _ _).hom ≫ m ◁ (α_ r' v m ≪≫ whiskerLeftIso r' q ≪≫ cr).hom ≫ (ρ_ m).hom =
      T ▷ m ≫ (λ_ m).hom := by
  rw [← hE]
  simp only [invAssoc, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  calc _ = C₁.hom ▷ m ⊗≫ (R ◁ (𝟙 (n' ≫ m) ⊗≫ cnt.inv ▷ (n' ≫ m) ⊗≫ a' ◁ α.inv) ≫
        C₂.hom ▷ (a' ≫ n ≫ m)) ⊗≫ E₁ ◁ na.hom ▷ (n ≫ m) ⊗≫ (E₁ ≫ a₁') ◁ σ.hom ▷ m ⊗≫
        rit.hom ▷ (g ≫ v ≫ m) ⊗≫ nr.hom ▷ (v ≫ m) ⊗≫ m ◁ r' ◁ q.hom ⊗≫ m ◁ cr.hom ⊗≫ 𝟙 m := by
        bicategory
    _ = C₁.hom ▷ m ⊗≫ C₂.hom ▷ (n' ≫ m) ⊗≫
        (𝟙 ((E₁ ≫ e₂) ≫ n' ≫ m) ⊗≫ (E₁ ≫ e₂) ◁ cnt.inv ▷ (n' ≫ m) ⊗≫
        (E₁ ≫ e₂ ≫ a') ◁ α.inv ⊗≫ E₁ ◁ na.hom ▷ (n ≫ m) ⊗≫ (E₁ ≫ a₁') ◁ σ.hom ▷ m ⊗≫
        rit.hom ▷ (g ≫ v ≫ m) ⊗≫ nr.hom ▷ (v ≫ m) ⊗≫ m ◁ r' ◁ q.hom ⊗≫ m ◁ cr.hom ⊗≫ 𝟙 m) := by
        rw [whisker_exchange]; bicategory
    _ = _ := by rw [H]; bicategory

end Deduction

/-- An interchange at the identity of a product, as a tensored square. -/
theorem passSquare_eq {M : Type*} [Bicategory M] (C : MonoidalBicategory M) {A : M}
    (u : C.tensorUnit.unit ⟶ A) (m : C.tensorObj A A ⟶ A) :
    passSquare C u m = whiskerRightIso (C.tensorHomIso (C.tensorIdIso A A) (Iso.refl u)) _ ≪≫
      (C.tensorInterchange m u).symm := by
  ext
  simp [TensorAssociator.tensorNat, TensorAssociator.tensorInterchange,
    TensorAssociator.tensorHomIso, idNat, tensorator]
  rw [show ((C.tensorIdIso A A).hom ▷ m ≫ (λ_ m).hom ≫ (ρ_ m).inv ×ₘ
      (ρ_ u).hom ≫ (λ_ u).inv) =
      (show (C.tensorHom (𝟙 A) (𝟙 A) ×ₘ u) ⟶ (𝟙 (C.tensorObj A A) ×ₘ u) from
        (C.tensorIdIso A A).hom ×ₘ 𝟙 u) ▷ (m ×ₘ 𝟙 A) ≫
      ((λ_ m).hom ≫ (ρ_ m).inv ×ₘ (ρ_ u).hom ≫ (λ_ u).inv) from Prod.ext (by simp) (by simp)]
  erw [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right]
  simp

variable {N : SymMonBicat.{w, v, u}}

/-- A contraction tensored on the left. -/
theorem leftTensor_contractUnit (D : ModularObjectData N) {W X X' : N.carrier} (p : W ⟶ X)
    (e : X ⟶ X') (n : X' ⟶ W) {r : X ⟶ W} (q : e ≫ n ≅ r) (c : p ≫ r ≅ 𝟙 W) :
    (N.monoidal.tensorCompLeft D.obj (p ≫ e) n).hom ≫
        (N.monoidal.tensorCompLeft D.obj p e).hom ▷ N.monoidal.tensorHom (𝟙 D.obj) n ≫
        (α_ _ _ _).hom ≫
        N.monoidal.tensorHom (𝟙 D.obj) p ◁ (tensorator N.monoidal.tensor _ _ _ _ ≪≫
          N.monoidal.tensorHomIso (λ_ (𝟙 D.obj)) q).hom ≫
        (N.monoidal.tensorCompLeft D.obj p r).inv ≫
          (N.monoidal.tensorHomIso (Iso.refl _) c ≪≫ N.monoidal.tensorIdIso D.obj W).hom =
      (N.monoidal.tensorHomIso (Iso.refl _) (α_ p e n ≪≫ whiskerLeftIso p q ≪≫ c) ≪≫
        N.monoidal.tensorIdIso D.obj W).hom := by
  let T := N.monoidal.tensor
  have hT := mapped_contractUnit T (p := (𝟙 D.obj ×ₘ p)) (e := (𝟙 D.obj ×ₘ e))
    (n := (𝟙 D.obj ×ₘ n)) (r := (𝟙 D.obj ×ₘ r)) (Iso.prod (λ_ (𝟙 D.obj)) q)
    (Iso.prod (λ_ (𝟙 D.obj)) c)
  have hn : ∀ {Y : _} (η : (𝟙 D.obj ×ₘ p ≫ e : ((_, _) : N.carrier × N.carrier) ⟶ (_, _)) ⟶
        (𝟙 D.obj ×ₘ p) ≫ (𝟙 D.obj ×ₘ e))
      (Z : T.map ((𝟙 D.obj ×ₘ p) ≫ (𝟙 D.obj ×ₘ e)) ≫ T.map (𝟙 D.obj ×ₘ n) ⟶ Y),
      (T.mapComp (𝟙 D.obj ×ₘ p ≫ e) (𝟙 D.obj ×ₘ n)).hom ≫ T.map₂ η ▷ T.map (𝟙 D.obj ×ₘ n) ≫ Z =
        T.map₂ (η ▷ (𝟙 D.obj ×ₘ n)) ≫ (T.mapComp _ _).hom ≫ Z := by
    intros; simp
  simp only [TensorAssociator.tensorHomIso, TensorAssociator.tensorIdIso, Iso.prod_hom,
    TensorAssociator.tensorCompLeft, tensorator, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, comp_whiskerRight, Category.assoc, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv] at hT ⊢
  simp [T] at hT ⊢
  erw [hn]
  erw [← PrelaxFunctor.map₂_comp_assoc]
  conv_lhs => simp only [← PrelaxFunctor.map₂_comp_assoc N.monoidal.tensor.toPrelaxFunctor]
  rw [show ((ρ_ (𝟙 D.obj)).hom ×ₘ 𝟙 (p ≫ r)) ≫ (𝟙 (𝟙 D.obj) ×ₘ c.hom) =
    ((ρ_ (𝟙 D.obj)).hom ×ₘ c.hom) from Prod.ext (by simp) (by simp)]
  erw [hT, ← PrelaxFunctor.map₂_comp_assoc]
  congr 1
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- **The slide of a unit at the second input is carried without defect.** -/
theorem frameDefect_eq_refl (D : ModularObjectData N) (h : D.IsRibbon) :
    Planar.carryDefect (unitSecondSlide D) (Planar.leftAssoc D).symm (unitSecondMul D) =
      Iso.refl _ := by
  let S := N.monoidal.toTensorAssociator
  let U := N.monoidal.tensorUnit
  let f := S.tensorHom (S.tensorHom (𝟙 D.obj) (𝟙 D.obj)) D.unit
  let σ : f ≫ S.tensorHom D.mul (𝟙 D.obj) ≅ _ :=
    whiskerRightIso (S.tensorHomIso (S.tensorIdIso D.obj D.obj) (Iso.refl D.unit)) _ ≪≫
      (S.tensorInterchange D.mul D.unit).symm
  let c : S.tensorHom (𝟙 D.obj) (S.tensorHom (𝟙 D.obj) D.unit) ≫ S.tensorHom (𝟙 D.obj) D.mul ≅
      S.tensorHom (𝟙 D.obj) (U.rApp D.obj) :=
    tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (λ_ (𝟙 D.obj)) D.rightUnit
  have hK := rightUnit_assoc N.monoidal D.unit D.mul D.assoc D.leftUnit D.rightUnit
      (pentagonLaw_of_isRibbon h)
    (triangleLaw_of_isRibbon h)
  rw [passSquare_eq] at hK
  have H := unit_carried D.assoc (S.assocCounitIso D.obj D.obj D.obj)
    (S.assocInvNat (𝟙 D.obj) (𝟙 D.obj) D.unit) σ D.rightUnit (U.rNat D.mul)
    (U.rightUnitor.inv.naturality D.mul).symm (rightUnitorInvTensor D.obj D.obj)
    (rightUnitorCounitApp D.obj) (rightUnitorCounitApp (S.tensorObj D.obj D.obj))
    (S.assocNat (𝟙 D.obj) (𝟙 D.obj) D.unit) c (N.monoidal.twoUnitors.rightApp D.obj D.obj)
    (S.assocCounitIso D.obj D.obj U.unit)
    ((S.tensorCompLeft D.obj _ _).symm ≪≫
      S.tensorHomIso (Iso.refl _) (rightUnitorCounitApp D.obj) ≪≫ S.tensorIdIso D.obj D.obj)
    (by simp [bicategoricalComp, σ, c] at hK ⊢; exact hK)
    (counit_square _ _ _ _
      (S.associator.counit.hom.as.naturality ((𝟙 D.obj ×ₘ 𝟙 D.obj) ×ₘ D.unit)))
    (unitShift_cancel _ _ (rightUnitorUnitApp (S.tensorObj D.obj D.obj)) _
      (N.monoidal.twoUnitors.rho D.obj D.obj)
      (U.rightUnitor.appAdjunction (S.tensorObj D.obj D.obj)).left_triangle)
    (naturality_square_inv _ _ _ _
      (U.rightUnitor.counit.hom.as.naturality D.mul))
  have E : (S.tensorCompLeft D.obj (unitSecond D) D.mul).hom ≫
      (S.tensorCompLeft D.obj _ _).hom ▷ S.tensorHom (𝟙 D.obj) D.mul ≫ (α_ _ _ _).hom ≫
        S.tensorHom (𝟙 D.obj) (U.rightUnitor.inv.app D.obj) ◁ c.hom ≫
        (S.tensorCompLeft D.obj _ _).inv ≫
          (S.tensorHomIso (Iso.refl _) (rightUnitorCounitApp D.obj) ≪≫
            S.tensorIdIso D.obj D.obj).hom =
      (S.tensorHomIso (Iso.refl _) (unitSecondMul D) ≪≫ S.tensorIdIso D.obj D.obj).hom := by
    exact leftTensor_contractUnit D _ _ _ D.rightUnit (rightUnitorCounitApp D.obj)
  have key : (carryComp (unitSecondSlide D) (leftAssoc D).symm).hom ≫
      D.mul ◁ (unitSecondMul D).hom ≫ (ρ_ D.mul).hom =
      (S.tensorHomIso (Iso.refl _) (unitSecondMul D) ≪≫ S.tensorIdIso D.obj D.obj).hom ▷ D.mul ≫
        (λ_ D.mul).hom := by
    exact carried_expand (S.tensorCompLeft D.obj _ _) (S.tensorCompLeft D.obj _ _) D.assoc
      (S.assocCounitIso D.obj D.obj D.obj) (S.assocInvNat (𝟙 D.obj) (𝟙 D.obj) D.unit) σ
      D.rightUnit (U.rightUnitor.inv.naturality D.mul).symm (rightUnitorInvTensor D.obj D.obj)
      (rightUnitorCounitApp D.obj) c
      ((S.tensorCompLeft D.obj _ _).symm ≪≫
        S.tensorHomIso (Iso.refl _) (rightUnitorCounitApp D.obj) ≪≫ S.tensorIdIso D.obj D.obj)
      _ H E
  ext
  simp only [carryDefect, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom]
  rw [Iso.inv_comp_eq]
  simpa using key.symm

end BordismPresentation.MappingClass
