/-
Arcs hooking bands from above.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.InsertionMany

/-!
# Hooks from above

Arcs from below whose right legs are clasped with bands may be moved along the clasps with further
arcs: they become arcs from above which hook the bands.  So what the bands carry may be given to
arcs clasped with such hooks, whichever side these come from.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.cohookBand`, `cohookMany`, `capsMany`.

## Main results

* `FiniteTypeFoundations.LinkedRings.claspHookMany_eq_cohookMany`: the hooks are moved.
* `FiniteTypeFoundations.LinkedRings.IsEventFamilyEach.cohookClaspMany`: bands hooked from below
  take the places of first legs.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

/-- An arc from below which hooks the band `P` on its right. -/
def cohookBand (P : C) : P ⟶ (s ⊗ s') ⊗ P :=
  (λ_ P).inv ≫ η ▷ P ⊗≫ s ◁ clasp false s' P ⊗≫ 𝟙 ((s ⊗ s') ⊗ P)

/-- Arcs from below hooking bands in their natural order. -/
def cohookMany : ∀ P : List C, prodList P ⟶ arcsObj s s' P.length ⊗ prodList P
  | [] => (λ_ (𝟙_ C)).inv
  | a :: P =>
    show a ⊗ prodList P ⟶ ((s ⊗ s') ⊗ arcsObj s s' P.length) ⊗ (a ⊗ prodList P) from
    (cohookBand η a ⊗ₘ cohookMany P) ⊗≫ (s ⊗ s') ◁ (β_ a (arcsObj s s' P.length)).hom ▷ prodList P
      ⊗≫ 𝟙 _

/-- Arcs from above side by side. -/
def capsMany : ∀ m, arcsObj s s' m ⟶ 𝟙_ C
  | 0 => 𝟙 _
  | m + 1 => (ev ⊗ₘ capsMany m) ≫ (λ_ (𝟙_ C)).hom

/-- A hook from below, clasped, is a loop about its band. -/
theorem cohookBand_claspArcs (a : C) :
    cohookBand η a ≫ claspArcs η ev ▷ a = (λ_ a).inv ≫ η ▷ a ⊗≫
      s ◁ chain η ev (Pivotal.monodromy s' s) (clasp false s' a) ⊗≫ 𝟙 ((s ⊗ s') ⊗ a) := by
  calc cohookBand η a ≫ claspArcs η ev ▷ a
      = ((λ_ a).inv ≫ η ▷ a ⊗≫ s ◁ clasp false s' a) ⊗≫
          (η ▷ (s ⊗ (s' ⊗ a))) ⊗≫ s ◁ (Pivotal.monodromy s' s ▷ (s' ⊗ a)) ⊗≫
            (s ⊗ s') ◁ (ev ▷ a) ⊗≫ 𝟙 ((s ⊗ s') ⊗ a) := by
        simp only [cohookBand, claspArcs_eq]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ ((λ_ a).inv ≫ η ▷ a ⊗≫ s ◁ clasp false s' a) ≫ η ▷ (s ⊗ (s' ⊗ a))) ⊗≫
          s ◁ (Pivotal.monodromy s' s ▷ (s' ⊗ a)) ⊗≫ (s ⊗ s') ◁ (ev ▷ a) ⊗≫
            𝟙 ((s ⊗ s') ⊗ a) := by monoidal
    _ = _ := by
        rw [whisker_exchange, chain, tensorHom_def']
        monoidal

/-- A clasp closed by a hook from above is a loop about its band. -/
theorem claspArcs_hookBand (a : C) :
    claspArcs η ev ▷ a ≫ hookBand ev a = 𝟙 _ ⊗≫
      s ◁ chain η ev (Pivotal.monodromy s' s) (clasp false s' a) ⊗≫
        (ev ▷ a ≫ (λ_ a).hom) := by
  calc claspArcs η ev ▷ a ≫ hookBand ev a
      = 𝟙 _ ⊗≫ s ◁ s' ◁ (η ▷ a) ⊗≫ s ◁ (Pivotal.monodromy s' s ▷ (s' ⊗ a)) ⊗≫
          (ev ▷ ((s ⊗ s') ⊗ a) ≫ 𝟙_ C ◁ hookBand ev a) ⊗≫ 𝟙 a := by
        simp only [claspArcs]; monoidal
    _ = _ := by
        rw [← whisker_exchange ev]
        simp only [chain, hookBand, tensorHom_def]
        monoidal

/-- One band split off: the first hook is moved. -/
private theorem move_first {X Y T : C} (a : C) (f : (X ⊗ s) ⊗ T ⟶ (Y ⊗ s) ⊗ T) :
    X ◁ ((λ_ a).inv ≫ η ▷ a) ▷ T ⊗≫ (X ⊗ s) ◁ (β_ (s' ⊗ a) T).hom ⊗≫ f ▷ (s' ⊗ a) ⊗≫
      (Y ⊗ s) ◁ (β_ (s' ⊗ a) T).inv ⊗≫ Y ◁ (claspArcs η ev ▷ a ≫ hookBand ev a) ▷ T =
    X ◁ (cohookBand η a ≫ claspArcs η ev ▷ a) ▷ T ⊗≫ (X ⊗ s) ◁ (β_ (s' ⊗ a) T).hom ⊗≫
      f ▷ (s' ⊗ a) ⊗≫ (Y ⊗ s) ◁ (β_ (s' ⊗ a) T).inv ⊗≫
        Y ◁ (ev ▷ a ≫ (λ_ a).hom) ▷ T := by
  rw [cohookBand_claspArcs, claspArcs_hookBand]
  generalize chain η ev (Pivotal.monodromy s' s) (clasp false s' a) = g
  calc _ = X ◁ ((λ_ a).inv ≫ η ▷ a) ▷ T ⊗≫ (X ⊗ s) ◁ (β_ (s' ⊗ a) T).hom ⊗≫ f ▷ (s' ⊗ a) ⊗≫
        (Y ⊗ s) ◁ ((β_ (s' ⊗ a) T).inv ≫ g ▷ T) ⊗≫ Y ◁ (ev ▷ a ≫ (λ_ a).hom) ▷ T := by monoidal
    _ = X ◁ ((λ_ a).inv ≫ η ▷ a) ▷ T ⊗≫ (X ⊗ s) ◁ (β_ (s' ⊗ a) T).hom ⊗≫
        (f ▷ (s' ⊗ a) ≫ ((Y ⊗ s) ⊗ T) ◁ g) ⊗≫
        (Y ⊗ s) ◁ (β_ (s' ⊗ a) T).inv ⊗≫ Y ◁ (ev ▷ a ≫ (λ_ a).hom) ▷ T := by
      rw [← BraidedCategory.braiding_inv_naturality_right]; monoidal
    _ = X ◁ ((λ_ a).inv ≫ η ▷ a) ▷ T ⊗≫
        (X ⊗ s) ◁ ((β_ (s' ⊗ a) T).hom ≫ T ◁ g) ⊗≫ f ▷ (s' ⊗ a) ⊗≫
        (Y ⊗ s) ◁ (β_ (s' ⊗ a) T).inv ⊗≫ Y ◁ (ev ▷ a ≫ (λ_ a).hom) ▷ T := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← BraidedCategory.braiding_naturality_left]; monoidal

/-- One band split off: the algebra of the hooks from below. -/
private theorem cohookMany_step {X Y A T : C} (a : C) (κ : T ⟶ A ⊗ T) (χ : A ⟶ A)
    (c : A ⟶ 𝟙_ C) (u : (X ⊗ s) ⊗ A ⟶ (Y ⊗ s) ⊗ A) :
    X ◁ (((cohookBand η a ⊗ₘ κ) ⊗≫ (s ⊗ s') ◁ (β_ a A).hom ▷ T ⊗≫
        𝟙 (((s ⊗ s') ⊗ A) ⊗ (a ⊗ T))) ≫ (claspArcs η ev ⊗ₘ χ) ▷ (a ⊗ T)) ⊗≫
      (X ◁ ((α_ s s' A).hom ≫ s ◁ (β_ s' A).hom) ⊗≫ u ▷ s' ⊗≫
        Y ◁ (s ◁ (β_ s' A).inv ≫ (α_ s s' A).inv)) ▷ (a ⊗ T) ⊗≫
      Y ◁ (((ev ⊗ₘ c) ≫ (λ_ (𝟙_ C)).hom) ▷ (a ⊗ T) ≫ (λ_ (a ⊗ T)).hom) =
    X ◁ (cohookBand η a ≫ claspArcs η ev ▷ a) ▷ T ⊗≫ (X ⊗ s) ◁ (β_ (s' ⊗ a) T).hom ⊗≫
      ((X ⊗ s) ◁ (κ ≫ χ ▷ T) ⊗≫ u ▷ T ⊗≫ (Y ⊗ s) ◁ (c ▷ T ≫ (λ_ T).hom)) ▷ (s' ⊗ a) ⊗≫
      (Y ⊗ s) ◁ (β_ (s' ⊗ a) T).inv ⊗≫ Y ◁ (ev ▷ a ≫ (λ_ a).hom) ▷ T := by
  have hc : (β_ s' A).inv ≫ s' ◁ c = c ▷ s' ≫ (λ_ s').hom ≫ (ρ_ s').inv := by
    rw [← BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right]
  obtain ⟨g, hg⟩ : ∃ g : a ⟶ (s ⊗ s') ⊗ a, g = cohookBand η a ≫ claspArcs η ev ▷ a := ⟨_, rfl⟩
  calc _ = X ◁ (cohookBand η a ▷ T ⊗≫ ((s ⊗ s') ⊗ a) ◁ κ ⊗≫
        ((s ⊗ s') ◁ ((β_ a A).hom ≫ χ ▷ a) ≫ claspArcs η ev ▷ (A ⊗ a)) ▷ T) ⊗≫
        (X ⊗ s) ◁ (β_ s' A).hom ▷ (a ⊗ T) ⊗≫ u ▷ (s' ⊗ (a ⊗ T)) ⊗≫
        Y ◁ s ◁ ((β_ s' A).inv ≫ s' ◁ c) ▷ (a ⊗ T) ⊗≫ Y ◁ ev ▷ (a ⊗ T) ⊗≫ 𝟙 (Y ⊗ (a ⊗ T)) := by
        rw [tensorHom_def' (claspArcs η ev) χ, tensorHom_def' ev c]
        simp only [tensorHom_def]; monoidal
    _ = X ◁ (cohookBand η a ▷ T ⊗≫ (((s ⊗ s') ⊗ a) ◁ κ ≫ claspArcs η ev ▷ a ▷ (A ⊗ T)) ⊗≫
        (s ⊗ s') ◁ ((β_ a A).hom ≫ χ ▷ a) ▷ T) ⊗≫
        (X ⊗ s) ◁ (β_ s' A).hom ▷ (a ⊗ T) ⊗≫ u ▷ (s' ⊗ (a ⊗ T)) ⊗≫
        Y ◁ s ◁ c ▷ s' ▷ (a ⊗ T) ⊗≫ Y ◁ ev ▷ (a ⊗ T) ⊗≫ 𝟙 (Y ⊗ (a ⊗ T)) := by
        rw [hc, whisker_exchange]; monoidal
    _ = X ◁ g ▷ T ⊗≫ (X ⊗ s) ◁ ((s' ⊗ a) ◁ (κ ≫ χ ▷ T) ⊗≫ (β_ (s' ⊗ a) A).hom ▷ T) ⊗≫
        (u ≫ (Y ⊗ s) ◁ c) ▷ (s' ⊗ (a ⊗ T)) ⊗≫
        Y ◁ ev ▷ (a ⊗ T) ⊗≫ 𝟙 (Y ⊗ (a ⊗ T)) := by
        rw [whisker_exchange, ← BraidedCategory.braiding_naturality_right,
          BraidedCategory.braiding_tensor_left_hom, hg]
        monoidal
    _ = X ◁ g ▷ T ⊗≫ (X ⊗ s) ◁ ((s' ⊗ a) ◁ (κ ≫ χ ▷ T) ⊗≫ (β_ (s' ⊗ a) A).hom ▷ T) ⊗≫
        ((u ≫ (Y ⊗ s) ◁ c) ▷ ((s' ⊗ a) ⊗ T) ≫
          ((Y ⊗ s) ⊗ 𝟙_ C) ◁ (β_ (s' ⊗ a) T).hom) ⊗≫
        (Y ⊗ s) ◁ (β_ (s' ⊗ a) T).inv ⊗≫ Y ◁ (ev ▷ a ≫ (λ_ a).hom) ▷ T := by
        calc _ = X ◁ g ▷ T ⊗≫ (X ⊗ s) ◁ ((s' ⊗ a) ◁ (κ ≫ χ ▷ T) ⊗≫
              (β_ (s' ⊗ a) A).hom ▷ T) ⊗≫ (u ≫ (Y ⊗ s) ◁ c) ▷ ((s' ⊗ a) ⊗ T) ⊗≫
              ((Y ⊗ s) ⊗ 𝟙_ C) ◁ ((β_ (s' ⊗ a) T).hom ≫ (β_ (s' ⊗ a) T).inv) ⊗≫
              Y ◁ (ev ▷ a ≫ (λ_ a).hom) ▷ T := by rw [Iso.hom_inv_id]; monoidal
          _ = _ := by monoidal
    _ = X ◁ g ▷ T ⊗≫ (X ⊗ s) ◁ ((s' ⊗ a) ◁ (κ ≫ χ ▷ T) ≫ (β_ (s' ⊗ a) (A ⊗ T)).hom) ⊗≫
        (u ≫ (Y ⊗ s) ◁ c) ▷ (T ⊗ (s' ⊗ a)) ⊗≫
        (Y ⊗ s) ◁ (β_ (s' ⊗ a) T).inv ⊗≫ Y ◁ (ev ▷ a ≫ (λ_ a).hom) ▷ T := by
        rw [← whisker_exchange, BraidedCategory.braiding_tensor_right_hom]; monoidal
    _ = _ := by rw [BraidedCategory.braiding_naturality_right, hg]; monoidal

/-- **Hooks from above, clasped, are hooks from below.** -/
theorem claspHookMany_eq_cohookMany : ∀ (P : List C) {X Y : C}
    (u : X ⊗ prodList (List.replicate P.length s) ⟶ Y ⊗ prodList (List.replicate P.length s)),
    X ◁ ((λ_ (prodList P)).inv ≫ cupsMany η P.length ▷ prodList P) ⊗≫
        legsMap s s' P.length u ▷ prodList P ⊗≫
        Y ◁ (claspMany η ev P.length ▷ prodList P ≫ hookMany ev P) =
      X ◁ (cohookMany η P ≫ claspMany η ev P.length ▷ prodList P) ⊗≫
        legsMap s s' P.length u ▷ prodList P ⊗≫
        Y ◁ (capsMany ev P.length ▷ prodList P ≫ (λ_ (prodList P)).hom)
  | [], X, Y, u => by
    simp only [List.length_nil, cupsMany, legsMap, claspMany, hookMany, cohookMany, capsMany,
      prodList]
    monoidal
  | a :: P, X, Y, u => by
    have ih := claspHookMany_eq_cohookMany P ((α_ X s (prodList (List.replicate P.length s))).hom ≫
      u ≫ (α_ Y s (prodList (List.replicate P.length s))).inv)
    show X ◁ ((λ_ (a ⊗ prodList P)).inv ≫
        ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ cupsMany η P.length)) ▷ (a ⊗ prodList P)) ⊗≫
      (X ◁ ((α_ s s' (arcsObj s s' P.length)).hom ≫
          s ◁ (β_ s' (arcsObj s s' P.length)).hom) ⊗≫
          legsMap s s' P.length ((α_ X s (prodList (List.replicate P.length s))).hom ≫
            u ≫ (α_ Y s (prodList (List.replicate P.length s))).inv) ▷ s' ⊗≫
        Y ◁ (s ◁ (β_ s' (arcsObj s s' P.length)).inv ≫
          (α_ s s' (arcsObj s s' P.length)).inv)) ▷ (a ⊗ prodList P) ⊗≫
      Y ◁ ((claspArcs η ev ⊗ₘ claspMany η ev P.length) ▷ (a ⊗ prodList P) ≫
        (𝟙 _ ⊗≫ (s ⊗ s') ◁ (β_ a (arcsObj s s' P.length)).inv ▷ prodList P ⊗≫
          (hookBand ev a ⊗ₘ hookMany ev P))) =
      X ◁ (((cohookBand η a ⊗ₘ cohookMany η P) ⊗≫
          (s ⊗ s') ◁ (β_ a (arcsObj s s' P.length)).hom ▷ prodList P ⊗≫ 𝟙 _) ≫
        (claspArcs η ev ⊗ₘ claspMany η ev P.length) ▷ (a ⊗ prodList P)) ⊗≫
      (X ◁ ((α_ s s' (arcsObj s s' P.length)).hom ≫
          s ◁ (β_ s' (arcsObj s s' P.length)).hom) ⊗≫
          legsMap s s' P.length ((α_ X s (prodList (List.replicate P.length s))).hom ≫
            u ≫ (α_ Y s (prodList (List.replicate P.length s))).inv) ▷ s' ⊗≫
        Y ◁ (s ◁ (β_ s' (arcsObj s s' P.length)).inv ≫
          (α_ s s' (arcsObj s s' P.length)).inv)) ▷ (a ⊗ prodList P) ⊗≫
      Y ◁ (((ev ⊗ₘ capsMany ev P.length) ≫ (λ_ (𝟙_ C)).hom) ▷ (a ⊗ prodList P) ≫
        (λ_ (a ⊗ prodList P)).hom)
    refine (claspHookMany_step η ev a (cupsMany η P.length) (claspMany η ev P.length)
      (hookMany ev P) _).trans ?_
    refine Eq.trans ?_ (cohookMany_step η ev a (cohookMany η P) (claspMany η ev P.length)
      (capsMany ev P.length) _).symm
    refine Eq.trans ?_ (move_first η ev a _)
    exact congrArg (fun f : (X ⊗ s) ⊗ prodList P ⟶ (Y ⊗ s) ⊗ prodList P =>
      X ◁ ((λ_ a).inv ≫ η ▷ a) ▷ prodList P ⊗≫ (X ⊗ s) ◁ (β_ (s' ⊗ a) (prodList P)).hom ⊗≫
        f ▷ (s' ⊗ a) ⊗≫ (Y ⊗ s) ◁ (β_ (s' ⊗ a) (prodList P)).inv ⊗≫
          Y ◁ (claspArcs η ev ▷ a ≫ hookBand ev a) ▷ prodList P)
      ((Eq.trans (by monoidal) ih).trans (by monoidal))

variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- **Bands hooked from below take the places of the first legs of clasped arcs.** -/
theorem IsEventFamilyEach.cohookClaspMany (P : List C) {X Y : C}
    {F : ∀ L : List C, X ⊗ prodList L ⟶ Y ⊗ prodList L} (hF : IsEventFamilyEach Ψ P.length F) :
    SlotEq Ψ (X ◁ (cohookMany η P ≫ claspMany η ev P.length ▷ prodList P) ⊗≫
      legsMap s s' P.length (F (List.replicate P.length s)) ▷ prodList P ⊗≫
      Y ◁ (capsMany ev P.length ▷ prodList P ≫ (λ_ (prodList P)).hom)) (F P) := by
  rw [← claspHookMany_eq_cohookMany]
  exact hF.claspHookMany η ev hpair P

end FiniteTypeFoundations.LinkedRings

end
