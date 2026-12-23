/-
Any number of clasped arcs insert what their first legs carry.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.CrossList

/-!
# Insertion on any number of bands

Arcs side by side, whose first legs run through an event family and which are clasped with arcs
hooking bands, may be removed with these arcs, up to replacement, and the family evaluated at the
bands.  A pure word of crossings on the first legs so goes to the bands, whatever they are: two
parallel strands for a doubled strand, none for a deleted one.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.arcsObj`, `cupsMany`, `claspMany`, `hookMany`, `legsMap`.

## Main results

* `FiniteTypeFoundations.LinkedRings.IsEventFamilyEach.claspHookMany`.
* `FiniteTypeFoundations.LinkedRings.wordArcs_claspHookMany`.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The legs of `m` arcs side by side. -/
def arcsObj (s s' : C) : ℕ → C
  | 0 => 𝟙_ C
  | m + 1 => (s ⊗ s') ⊗ arcsObj s s' m

variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

/-- Arcs side by side. -/
def cupsMany : ∀ m, 𝟙_ C ⟶ arcsObj s s' m
  | 0 => 𝟙 _
  | m + 1 => (λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ cupsMany m)

/-- Each arc clasped with a further one. -/
def claspMany : ∀ m, arcsObj s s' m ⟶ arcsObj s s' m
  | 0 => 𝟙 _
  | m + 1 => claspArcs η ev ⊗ₘ claspMany m

/-- Hooks on bands in their natural order: the earlier bands cross the later arcs to the left. -/
def hookMany : ∀ P : List C, arcsObj s s' P.length ⊗ prodList P ⟶ prodList P
  | [] => (λ_ (𝟙_ C)).hom
  | a :: P =>
    show ((s ⊗ s') ⊗ arcsObj s s' P.length) ⊗ (a ⊗ prodList P) ⟶ a ⊗ prodList P from
    𝟙 _ ⊗≫ (s ⊗ s') ◁ (β_ a (arcsObj s s' P.length)).inv ▷ prodList P ⊗≫
      (hookBand ev a ⊗ₘ hookMany P)

/-- A morphism of the gathered first legs, read on the arcs. -/
def legsMap (s s' : C) : ∀ (m : ℕ) {X Y : C},
    (X ⊗ prodList (List.replicate m s) ⟶ Y ⊗ prodList (List.replicate m s)) →
      (X ⊗ arcsObj s s' m ⟶ Y ⊗ arcsObj s s' m)
  | 0, _, _, f => f
  | m + 1, X, Y, f =>
    show X ⊗ ((s ⊗ s') ⊗ arcsObj s s' m) ⟶ Y ⊗ ((s ⊗ s') ⊗ arcsObj s s' m) from
    X ◁ ((α_ s s' (arcsObj s s' m)).hom ≫ s ◁ (β_ s' (arcsObj s s' m)).hom) ⊗≫
      legsMap s s' m ((α_ X s (prodList (List.replicate m s))).hom ≫ f ≫
        (α_ Y s (prodList (List.replicate m s))).inv) ▷ s' ⊗≫
      Y ◁ (s ◁ (β_ s' (arcsObj s s' m)).inv ≫ (α_ s s' (arcsObj s s' m)).inv)

/-- What passes a pair after it passed one of the factors. -/
private theorem braid_past {A T Q : C} (h : A ⊗ T ⟶ T) :
    (β_ Q A).inv ▷ T ≫ (α_ Q A T).hom ≫ Q ◁ h =
      𝟙 ((A ⊗ Q) ⊗ T) ⊗≫ A ◁ (β_ Q T).hom ⊗≫ h ▷ Q ≫ (β_ Q T).inv := by
  rw [BraidedCategory.braiding_inv_naturality_left, BraidedCategory.braiding_tensor_right_inv]
  calc _ = 𝟙 _ ⊗≫ A ◁ ((β_ Q T).hom ≫ (β_ Q T).inv) ⊗≫ (β_ Q A).inv ▷ T ⊗≫ Q ◁ h := by
        rw [Iso.hom_inv_id]; monoidal
    _ = _ := by monoidal

variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

/-- The first band split off from the others: the algebra of one step of `claspHookMany`. -/
theorem claspHookMany_step {X Y A T : C} (a : C) (κ : 𝟙_ C ⟶ A) (χ : A ⟶ A)
    (h : A ⊗ T ⟶ T) (u : (X ⊗ s) ⊗ A ⟶ (Y ⊗ s) ⊗ A) :
    X ◁ ((λ_ (a ⊗ T)).inv ≫
        ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ κ)) ▷ (a ⊗ T)) ⊗≫
      (X ◁ ((α_ s s' (A)).hom ≫
          s ◁ (β_ s' A).hom) ⊗≫ u ▷ s' ⊗≫
        Y ◁ (s ◁ (β_ s' A).inv ≫
          (α_ s s' (A)).inv)) ▷ (a ⊗ T) ⊗≫
      Y ◁ ((claspArcs η ev ⊗ₘ χ) ▷ (a ⊗ T) ≫
        (𝟙 (((s ⊗ s') ⊗ A) ⊗ (a ⊗ T)) ⊗≫
          (s ⊗ s') ◁ (β_ a A).inv ▷ T ⊗≫
            (hookBand ev a ⊗ₘ h))) =
    X ◁ ((λ_ a).inv ≫ η ▷ a) ▷ T ⊗≫
      (X ⊗ s) ◁ (β_ (s' ⊗ a) T).hom ⊗≫
      ((X ⊗ s) ◁ ((λ_ (T)).inv ≫ κ ▷ T) ⊗≫
          u ▷ T ⊗≫
          (Y ⊗ s) ◁ (χ ▷ T ≫ h)) ▷ (s' ⊗ a) ⊗≫
      (Y ⊗ s) ◁ (β_ (s' ⊗ a) T).inv ⊗≫
      Y ◁ (claspArcs η ev ▷ a ≫ hookBand ev a) ▷ T := by
  have hκ : s' ◁ κ ≫ (β_ s' A).hom = (ρ_ s').hom ≫ (λ_ s').inv ≫ κ ▷ s' := by
    rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
    simp
  have hχ : (β_ s' A).inv ≫ s' ◁ χ = χ ▷ s' ≫ (β_ s' A).inv :=
    (BraidedCategory.braiding_inv_naturality_left χ s').symm
  calc _ = X ◁ ((λ_ (a ⊗ T)).inv ≫ η ▷ (a ⊗ T)) ⊗≫ (X ⊗ s) ◁ (s' ◁ κ ≫ (β_ s' A).hom) ▷ (a ⊗ T) ⊗≫
        u ▷ (s' ⊗ (a ⊗ T)) ⊗≫ (Y ⊗ s) ◁ ((β_ s' A).inv ≫ s' ◁ χ) ▷ (a ⊗ T) ⊗≫
        Y ◁ (claspArcs η ev ▷ (A ⊗ (a ⊗ T)) ≫ (s ⊗ s') ◁ ((α_ A a T).inv ≫
          (β_ a A).inv ▷ T ≫ (α_ a A T).hom)) ⊗≫
        Y ◁ (hookBand ev a ⊗ₘ h) ⊗≫ 𝟙 (Y ⊗ (a ⊗ T)) := by
        rw [tensorHom_def η κ, tensorHom_def' (claspArcs η ev) χ]; monoidal
    _ = X ◁ ((λ_ (a ⊗ T)).inv ≫ η ▷ (a ⊗ T)) ⊗≫ (X ⊗ s) ◁ (κ ▷ (s' ⊗ (a ⊗ T))) ⊗≫
        u ▷ (s' ⊗ (a ⊗ T)) ⊗≫ (Y ⊗ s) ◁ χ ▷ (s' ⊗ (a ⊗ T)) ⊗≫
        (Y ⊗ s) ◁ (β_ s' A).inv ▷ (a ⊗ T) ⊗≫ Y ◁ (s ⊗ s') ◁ ((β_ a A).inv ▷ T) ⊗≫
        Y ◁ (claspArcs η ev ▷ (a ⊗ (A ⊗ T)) ≫ (s ⊗ s') ◁ a ◁ h) ⊗≫
        Y ◁ hookBand ev a ▷ T ⊗≫ 𝟙 (Y ⊗ (a ⊗ T)) := by
        rw [hκ, hχ, ← whisker_exchange (claspArcs η ev)]
        simp only [tensorHom_def']; monoidal
    _ = X ◁ ((λ_ (a ⊗ T)).inv ≫ η ▷ (a ⊗ T)) ⊗≫ (X ⊗ s) ◁ (κ ▷ (s' ⊗ (a ⊗ T))) ⊗≫
        u ▷ (s' ⊗ (a ⊗ T)) ⊗≫ (Y ⊗ s) ◁ χ ▷ (s' ⊗ (a ⊗ T)) ⊗≫
        (Y ⊗ s) ◁ ((β_ (s' ⊗ a) A).inv ▷ T ≫ (α_ (s' ⊗ a) A T).hom ≫
          (s' ⊗ a) ◁ h) ⊗≫
        Y ◁ (claspArcs η ev ▷ a ≫ hookBand ev a) ▷ T ⊗≫ 𝟙 (Y ⊗ (a ⊗ T)) := by
        rw [← whisker_exchange (claspArcs η ev), BraidedCategory.braiding_tensor_left_inv]
        monoidal
    _ = X ◁ ((λ_ (a ⊗ T)).inv ≫ η ▷ (a ⊗ T)) ⊗≫ (X ⊗ s) ◁ (κ ▷ ((s' ⊗ a) ⊗ T)) ⊗≫
        u ▷ ((s' ⊗ a) ⊗ T) ⊗≫ ((Y ⊗ s) ◁ χ ▷ ((s' ⊗ a) ⊗ T) ≫
          (Y ⊗ s) ◁ A ◁ (β_ (s' ⊗ a) T).hom) ⊗≫
        (Y ⊗ s) ◁ (h ▷ (s' ⊗ a) ≫ (β_ (s' ⊗ a) T).inv) ⊗≫
        Y ◁ (claspArcs η ev ▷ a ≫ hookBand ev a) ▷ T ⊗≫ 𝟙 (Y ⊗ (a ⊗ T)) := by
        rw [braid_past]; monoidal
    _ = X ◁ ((λ_ (a ⊗ T)).inv ≫ η ▷ (a ⊗ T)) ⊗≫ (X ⊗ s) ◁ (κ ▷ ((s' ⊗ a) ⊗ T)) ⊗≫
        (u ▷ ((s' ⊗ a) ⊗ T) ≫ ((Y ⊗ s) ⊗ A) ◁ (β_ (s' ⊗ a) T).hom) ⊗≫
        (Y ⊗ s) ◁ χ ▷ (T ⊗ (s' ⊗ a)) ⊗≫
        (Y ⊗ s) ◁ (h ▷ (s' ⊗ a) ≫ (β_ (s' ⊗ a) T).inv) ⊗≫
        Y ◁ (claspArcs η ev ▷ a ≫ hookBand ev a) ▷ T ⊗≫ 𝟙 (Y ⊗ (a ⊗ T)) := by
        rw [← MonoidalCategory.whiskerLeft_comp, ← whisker_exchange χ]; monoidal
    _ = X ◁ ((λ_ (a ⊗ T)).inv ≫ η ▷ (a ⊗ T)) ⊗≫
        ((X ⊗ s) ◁ (κ ▷ ((s' ⊗ a) ⊗ T) ≫ A ◁ (β_ (s' ⊗ a) T).hom)) ⊗≫
        u ▷ (T ⊗ (s' ⊗ a)) ⊗≫
        (Y ⊗ s) ◁ χ ▷ (T ⊗ (s' ⊗ a)) ⊗≫
        (Y ⊗ s) ◁ (h ▷ (s' ⊗ a) ≫ (β_ (s' ⊗ a) T).inv) ⊗≫
        Y ◁ (claspArcs η ev ▷ a ≫ hookBand ev a) ▷ T ⊗≫ 𝟙 (Y ⊗ (a ⊗ T)) := by
        rw [← whisker_exchange u]; monoidal
    _ = _ := by
        rw [← whisker_exchange κ]; monoidal

include hpair in
/-- **Hooked bands take the places of the first legs of arcs clasped with the hooks.** -/
theorem IsEventFamilyEach.claspHookMany : ∀ (P : List C) {X Y : C}
    {F : ∀ L : List C, X ⊗ prodList L ⟶ Y ⊗ prodList L}, IsEventFamilyEach Ψ P.length F →
    SlotEq Ψ (X ◁ ((λ_ (prodList P)).inv ≫ cupsMany η P.length ▷ prodList P) ⊗≫
      legsMap s s' P.length (F (List.replicate P.length s)) ▷ prodList P ⊗≫
      Y ◁ (claspMany η ev P.length ▷ prodList P ≫ hookMany ev P)) (F P)
  | [], X, Y, F, _ => .of_eq (by
      have h : ∀ f : X ⊗ 𝟙_ C ⟶ Y ⊗ 𝟙_ C, X ◁ ((λ_ (𝟙_ C)).inv ≫ 𝟙 (𝟙_ C) ▷ 𝟙_ C) ⊗≫
          f ▷ 𝟙_ C ⊗≫ Y ◁ (𝟙 (𝟙_ C) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) = f := fun f => by monoidal
      exact h (F []))
  | a :: P, X, Y, F, hF => by
    have hcons : IsEventFamilyEach Ψ P.length fun L : List C =>
        (α_ X s (prodList L)).hom ≫ F (s :: L) ≫ (α_ Y s (prodList L)).inv := fun l r hm => by
      refine (((isEventFamily_whiskerRight (Ψ := Ψ) (α_ X s (prodList (l ++ r))).hom).comp
        (hF (s :: l) r (by simp only [List.length_cons]; omega))).comp
          (isEventFamily_whiskerRight (Ψ := Ψ) (α_ Y s (prodList (l ++ r))).inv)).congr fun b => ?_
      simp only [bandAt, List.cons_append, prodList, Iso.trans_hom, Iso.trans_inv,
        whiskerLeftIso_hom, whiskerLeftIso_inv]
      monoidal
    have ih := IsEventFamilyEach.claspHookMany P hcons
    -- the band `a` as the variable
    let H : ∀ b, (X ⊗ prodList P) ⊗ b ⟶ (Y ⊗ prodList P) ⊗ b := fun b =>
      (α_ X (prodList P) b).hom ≫ X ◁ (β_ b (prodList P)).inv ≫ F (b :: P) ≫
        Y ◁ (β_ b (prodList P)).hom ≫ (α_ Y (prodList P) b).inv
    have hH : IsEventFamily Ψ H :=
      ((((isEventFamily_clasp η ev hpair false (prodList P)).whiskerLeft X).comp
        (hF [] P (by simp))).comp
          ((isEventFamily_clasp η ev hpair true (prodList P)).whiskerLeft Y)).congr fun b => by
        simp only [H, bandAt, List.nil_append, clasp, Pivotal.monodromy]
        simp
        erw [whiskerLeft_inv_hom_assoc, whiskerLeft_inv_hom_assoc]
        rfl
    show SlotEq Ψ (X ◁ ((λ_ (a ⊗ prodList P)).inv ≫
        ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ cupsMany η P.length)) ▷ (a ⊗ prodList P)) ⊗≫
      (X ◁ ((α_ s s' (arcsObj s s' P.length)).hom ≫
          s ◁ (β_ s' (arcsObj s s' P.length)).hom) ⊗≫
          legsMap s s' P.length ((α_ X s (prodList (List.replicate P.length s))).hom ≫
            F (s :: List.replicate P.length s) ≫
            (α_ Y s (prodList (List.replicate P.length s))).inv) ▷ s' ⊗≫
        Y ◁ (s ◁ (β_ s' (arcsObj s s' P.length)).inv ≫
          (α_ s s' (arcsObj s s' P.length)).inv)) ▷ (a ⊗ prodList P) ⊗≫
      Y ◁ ((claspArcs η ev ⊗ₘ claspMany η ev P.length) ▷ (a ⊗ prodList P) ≫
        (𝟙 _ ⊗≫ (s ⊗ s') ◁ (β_ a (arcsObj s s' P.length)).inv ▷ prodList P ⊗≫
          (hookBand ev a ⊗ₘ hookMany ev P)))) (F (a :: P))
    let M : ((X ⊗ s) ⊗ prodList P ⟶ (Y ⊗ s) ⊗ prodList P) →
        (X ⊗ (a ⊗ prodList P) ⟶ Y ⊗ (a ⊗ prodList P)) := fun f =>
      X ◁ ((λ_ a).inv ≫ η ▷ a) ▷ prodList P ⊗≫
        (X ⊗ s) ◁ (β_ (s' ⊗ a) (prodList P)).hom ⊗≫ f ▷ (s' ⊗ a) ⊗≫
        (Y ⊗ s) ◁ (β_ (s' ⊗ a) (prodList P)).inv ⊗≫
        Y ◁ (claspArcs η ev ▷ a ≫ hookBand ev a) ▷ prodList P
    have hM : ∀ {f f'}, SlotEq Ψ f f' → SlotEq Ψ (M f) (M f') := fun {f f'} hf => by
      have key : ∀ f, M f = (X ◁ ((λ_ a).inv ≫ η ▷ a) ▷ prodList P ⊗≫
          (X ⊗ s) ◁ (β_ (s' ⊗ a) (prodList P)).hom ⊗≫
            𝟙 ((𝟙_ C ⊗ ((X ⊗ s) ⊗ prodList P)) ⊗ (s' ⊗ a))) ≫ (𝟙_ C ◁ f) ▷ (s' ⊗ a) ≫
          (𝟙 _ ⊗≫ (Y ⊗ s) ◁ (β_ (s' ⊗ a) (prodList P)).inv ⊗≫
            Y ◁ (claspArcs η ev ▷ a ≫ hookBand ev a) ▷ prodList P) := fun f => by
        simp only [M]; monoidal
      rw [key, key]
      exact hf.frame _ _ _ _
    refine ((SlotEq.of_eq ?_).trans (hM ih)).trans ?_
    · refine Eq.trans ?_ ((claspHookMany_step η ev (X := X) (Y := Y) a (cupsMany η P.length)
        (claspMany η ev P.length) (hookMany ev P)
        (legsMap s s' P.length ((α_ X s (prodList (List.replicate P.length s))).hom ≫
          F (s :: List.replicate P.length s) ≫
          (α_ Y s (prodList (List.replicate P.length s))).inv))).trans ?_)
      · monoidal
      · simp only [M]
        monoidal
    -- the band takes the place of the first leg
    let N : ((X ⊗ prodList P) ⊗ a ⟶ (Y ⊗ prodList P) ⊗ a) →
        (X ⊗ (a ⊗ prodList P) ⟶ Y ⊗ (a ⊗ prodList P)) := fun f =>
      X ◁ (β_ a (prodList P)).hom ⊗≫ f ⊗≫ Y ◁ (β_ a (prodList P)).inv
    have hN : ∀ {f f'}, SlotEq Ψ f f' → SlotEq Ψ (N f) (N f') := fun {f f'} hf => by
      have key : ∀ f, N f = (X ◁ (β_ a (prodList P)).hom ⊗≫
          𝟙 ((𝟙_ C ⊗ ((X ⊗ prodList P) ⊗ a)) ⊗ 𝟙_ C)) ≫ (𝟙_ C ◁ f) ▷ 𝟙_ C ≫
            (𝟙 _ ⊗≫ Y ◁ (β_ a (prodList P)).inv) := fun f => by
        simp only [N]; monoidal
      rw [key, key]
      exact hf.frame _ _ _ _
    refine ((SlotEq.of_eq ?_).trans (hN (hH.claspHook η ev hpair a))).trans (.of_eq ?_)
    · -- both are the family at the first leg
      have h : ∀ f : X ⊗ (s ⊗ prodList P) ⟶ Y ⊗ (s ⊗ prodList P),
          M ((α_ X s (prodList P)).hom ≫ f ≫ (α_ Y s (prodList P)).inv) =
            N ((X ⊗ prodList P) ◁ ((λ_ a).inv ≫ η ▷ a) ⊗≫
              ((α_ X (prodList P) s).hom ≫ X ◁ (β_ s (prodList P)).inv ≫ f ≫
                Y ◁ (β_ s (prodList P)).hom ≫ (α_ Y (prodList P) s).inv) ▷ (s' ⊗ a) ⊗≫
              (Y ⊗ prodList P) ◁ (claspArcs η ev ▷ a ≫ hookBand ev a)) := fun f => by
        simp only [M, N]
        symm
        calc _ = X ◁ ((β_ a (prodList P)).hom ≫
              prodList P ◁ ((λ_ a).inv ≫ η ▷ a ≫ (α_ s s' a).hom)) ⊗≫
              X ◁ (β_ s (prodList P)).inv ▷ (s' ⊗ a) ⊗≫ f ▷ (s' ⊗ a) ⊗≫
              Y ◁ (β_ s (prodList P)).hom ▷ (s' ⊗ a) ⊗≫
              Y ◁ (prodList P ◁ ((α_ s s' a).inv ≫ claspArcs η ev ▷ a ≫ hookBand ev a) ≫
                (β_ a (prodList P)).inv) := by monoidal
          _ = X ◁ ((λ_ a).inv ≫ η ▷ a) ▷ prodList P ⊗≫
              (X ⊗ s) ◁ (β_ (s' ⊗ a) (prodList P)).hom ⊗≫
              X ◁ ((β_ s (prodList P)).hom ≫ (β_ s (prodList P)).inv) ▷ (s' ⊗ a) ⊗≫
              f ▷ (s' ⊗ a) ⊗≫
              Y ◁ ((β_ s (prodList P)).hom ≫ (β_ s (prodList P)).inv) ▷ (s' ⊗ a) ⊗≫
              (Y ⊗ s) ◁ (β_ (s' ⊗ a) (prodList P)).inv ⊗≫
              Y ◁ (claspArcs η ev ▷ a ≫ hookBand ev a) ▷ prodList P := by
            rw [← BraidedCategory.braiding_naturality_left,
              BraidedCategory.braiding_inv_naturality_right,
              BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_left_inv]
            monoidal
          _ = _ := by rw [Iso.hom_inv_id]; monoidal
      refine (h (F (s :: P))).trans (congrArg N ?_)
      simp only [H]
      monoidal
    · have h : ∀ f : X ⊗ (a ⊗ prodList P) ⟶ Y ⊗ (a ⊗ prodList P),
          N ((α_ X (prodList P) a).hom ≫ X ◁ (β_ a (prodList P)).inv ≫ f ≫
            Y ◁ (β_ a (prodList P)).hom ≫ (α_ Y (prodList P) a).inv) = f := fun f => by
        simp only [N]
        calc _ = X ◁ ((β_ a (prodList P)).hom ≫ (β_ a (prodList P)).inv) ≫ f ≫
              Y ◁ ((β_ a (prodList P)).hom ≫ (β_ a (prodList P)).inv) := by monoidal
          _ = f := by simp
      exact h (F (a :: P))

include hpair in
/-- **A pure word on the first legs goes to the bands.** -/
theorem wordArcs_claspHookMany {ws : List (ℕ × Bool)} (P : List C)
    (hw : permuteBy ws (List.range P.length) = List.range P.length) :
    SlotEq Ψ ((λ_ (prodList P)).inv ≫
      (cupsMany η P.length ≫ (λ_ _).inv ≫
        legsMap s s' P.length (𝟙_ C ◁ wordMap ws (List.replicate P.length s)) ≫
          (λ_ _).hom ≫ claspMany η ev P.length) ▷ prodList P ≫ hookMany ev P)
      (wordMap ws P) := by
  have h := ((isEventFamilyEach_wordMap η ev hpair (𝟙_ C) hw).claspHookMany η ev hpair P).comp_left
    (λ_ (prodList P)).inv |>.comp_right (λ_ (prodList P)).hom
  exact ((SlotEq.of_eq (by monoidal)).trans h).trans (.of_eq (by simp))

end FiniteTypeFoundations.LinkedRings

end
