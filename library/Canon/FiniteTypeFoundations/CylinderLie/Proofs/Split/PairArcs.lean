/-
Arcs side by side paired with further arcs.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.LegsMap
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.Mirror

/-!
# Pairs of arcs side by side

Two rows of arcs are paired arc by arc by passing the arcs of the second row under those of the
first.  A row of hooks on the first legs of a second row then acts pair by pair.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.tensorMany`, `pairArcs`, `hookStrands`, `hookArcs`.

## Main results

* `FiniteTypeFoundations.LinkedRings.legsMap_hookStrands`: hooks act pair by pair.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- One morphism of arcs on each arc of a row. -/
def tensorMany {a a' b b' : C} (f : a ⊗ a' ⟶ b ⊗ b') : ∀ m, arcsObj a a' m ⟶ arcsObj b b' m
  | 0 => 𝟙 _
  | m + 1 => f ⊗ₘ tensorMany f m

/-- Morphisms on each arc compose arc by arc. -/
theorem tensorMany_comp {a a' b b' c c' : C} (f : a ⊗ a' ⟶ b ⊗ b') (g : b ⊗ b' ⟶ c ⊗ c') :
    ∀ m, tensorMany f m ≫ tensorMany g m = tensorMany (f ≫ g) m
  | 0 => Category.id_comp _
  | m + 1 => (tensorHom_comp_tensorHom _ _ _ _).trans
      (congrArg _ (tensorMany_comp f g m))

variable [BraidedCategory C] {s s' : C}

/-- One step of the naturality of a pairing. -/
private theorem pair_step {P Q R T A B A' B' M M' : C} (f : P ⟶ R) (g : Q ⟶ T) (a : A ⟶ A')
    (b : B ⟶ B') (π : A ⊗ B ⟶ M) (π' : A' ⊗ B' ⟶ M') (c : M ⟶ M')
    (h : (a ⊗ₘ b) ≫ π' = π ≫ c) :
    ((f ⊗ₘ a) ⊗ₘ (g ⊗ₘ b)) ≫ ((α_ R A' (T ⊗ B')).hom ≫
        R ◁ ((α_ A' T B').inv ≫ (β_ T A').inv ▷ B' ≫ (α_ T A' B').hom) ≫
          (α_ R T (A' ⊗ B')).inv ≫ (R ⊗ T) ◁ π') =
      ((α_ P A (Q ⊗ B)).hom ≫ P ◁ ((α_ A Q B).inv ≫ (β_ Q A).inv ▷ B ≫ (α_ Q A B).hom) ≫
          (α_ P Q (A ⊗ B)).inv ≫ (P ⊗ Q) ◁ π) ≫ ((f ⊗ₘ g) ⊗ₘ c) := by
  have hn : (a ▷ Q ≫ A' ◁ g) ≫ (β_ T A').inv = (β_ Q A).inv ≫ g ▷ A ≫ T ◁ a := by
    rw [Category.assoc, BraidedCategory.braiding_inv_naturality_right,
      reassoc_of% (BraidedCategory.braiding_inv_naturality_left a Q), whisker_exchange]
  calc _ = 𝟙 _ ⊗≫ f ▷ ((A ⊗ Q) ⊗ B) ⊗≫ R ◁ (a ▷ Q ≫ A' ◁ g) ▷ B ⊗≫
        R ◁ ((A' ⊗ T) ◁ b ≫ (β_ T A').inv ▷ B') ⊗≫ (R ⊗ T) ◁ π' := by
        simp only [tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ f ▷ ((A ⊗ Q) ⊗ B) ⊗≫ R ◁ ((a ▷ Q ≫ A' ◁ g) ≫ (β_ T A').inv) ▷ B ⊗≫
        R ◁ ((T ⊗ A') ◁ b) ⊗≫ (R ⊗ T) ◁ π' := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ ((A ⊗ Q) ⊗ B) ≫ R ◁ ((β_ Q A).inv ▷ B)) ⊗≫ R ◁ g ▷ (A ⊗ B) ⊗≫
        (R ⊗ T) ◁ ((a ▷ B ≫ A' ◁ b) ≫ π') := by
        rw [hn]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q A).inv ▷ B ⊗≫ ((f ⊗ₘ g) ▷ (A ⊗ B) ≫ (R ⊗ T) ◁ π) ⊗≫
        (R ⊗ T) ◁ c := by
        rw [← tensorHom_def a b, h, ← whisker_exchange]
        simp only [tensorHom_def]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [tensorHom_def]; monoidal

/-- Two rows of arcs paired arc by arc. -/
def pairArcs (p p' q q' : C) :
    ∀ m, arcsObj p p' m ⊗ arcsObj q q' m ⟶ arcsObj (p ⊗ p') (q ⊗ q') m
  | 0 => (λ_ (𝟙_ C)).hom
  | m + 1 =>
    show ((p ⊗ p') ⊗ arcsObj p p' m) ⊗ ((q ⊗ q') ⊗ arcsObj q q' m) ⟶
        ((p ⊗ p') ⊗ (q ⊗ q')) ⊗ arcsObj (p ⊗ p') (q ⊗ q') m from
    (α_ _ _ _).hom ≫ (p ⊗ p') ◁ ((α_ _ _ _).inv ≫
        (β_ (q ⊗ q') (arcsObj p p' m)).inv ▷ arcsObj q q' m ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv ≫ ((p ⊗ p') ⊗ (q ⊗ q')) ◁ pairArcs p p' q q' m

/-- Morphisms on each arc of both rows pass the pairing. -/
theorem tensorHom_pairArcs {p p' q q' r r' t t' : C} (f : p ⊗ p' ⟶ r ⊗ r')
    (g : q ⊗ q' ⟶ t ⊗ t') : ∀ m,
    (tensorMany f m ⊗ₘ tensorMany g m) ≫ pairArcs r r' t t' m =
      pairArcs p p' q q' m ≫ tensorMany (f ⊗ₘ g) m
  | 0 => by
    show (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ 𝟙 _
    simp
  | m + 1 => pair_step f g (tensorMany f m) (tensorMany g m) (pairArcs p p' q q' m)
      (pairArcs r r' t t' m) _ (tensorHom_pairArcs f g m)

/-- Hooks on bands which are copies of one. -/
def hookStrands (ev : s ⊗ s' ⟶ 𝟙_ C) (a : C) : ∀ m,
    arcsObj s s' m ⊗ prodList (List.replicate m a) ⟶ prodList (List.replicate m a)
  | 0 => (λ_ (𝟙_ C)).hom
  | m + 1 =>
    show ((s ⊗ s') ⊗ arcsObj s s' m) ⊗ (a ⊗ prodList (List.replicate m a)) ⟶
        a ⊗ prodList (List.replicate m a) from
    (α_ _ _ _).hom ≫ (s ⊗ s') ◁ ((α_ _ _ _).inv ≫
        (β_ a (arcsObj s s' m)).inv ▷ prodList (List.replicate m a) ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv ≫ (hookBand ev a ⊗ₘ hookStrands ev a m)

/-- A hook on the first leg of an arc. -/
def hookArcs (ev : s ⊗ s' ⟶ 𝟙_ C) : (s ⊗ s') ⊗ (s ⊗ s') ⟶ s ⊗ s' :=
  (α_ (s ⊗ s') s s').inv ≫ hookBand ev s ▷ s'

/-- A morphism beside what carries the legs stays there. -/
theorem legsMap_whiskerLeft : ∀ (m : ℕ) (Z : C) {X Y : C}
    (g : X ⊗ prodList (List.replicate m s) ⟶ Y ⊗ prodList (List.replicate m s)),
    legsMap s s' m ((α_ Z X (prodList (List.replicate m s))).hom ≫ Z ◁ g ≫
        (α_ Z Y (prodList (List.replicate m s))).inv) =
      (α_ Z X (arcsObj s s' m)).hom ≫ Z ◁ legsMap s s' m g ≫ (α_ Z Y (arcsObj s s' m)).inv
  | 0, _, _, _, _ => rfl
  | m + 1, Z, X, Y, g => by
    obtain ⟨g', hg⟩ : ∃ g' : (X ⊗ s) ⊗ prodList (List.replicate m s) ⟶
        (Y ⊗ s) ⊗ prodList (List.replicate m s), g' = (α_ X s _).hom ≫ g ≫ (α_ Y s _).inv :=
      ⟨_, rfl⟩
    have key : ∀ {Q : C} (k : X ⊗ (s ⊗ Q) ⟶ Y ⊗ (s ⊗ Q)),
        (α_ (Z ⊗ X) s Q).hom ≫ ((α_ Z X (s ⊗ Q)).hom ≫ Z ◁ k ≫ (α_ Z Y (s ⊗ Q)).inv) ≫
          (α_ (Z ⊗ Y) s Q).inv =
        (α_ Z X s).hom ▷ Q ≫ ((α_ Z (X ⊗ s) Q).hom ≫
          Z ◁ ((α_ X s Q).hom ≫ k ≫ (α_ Y s Q).inv) ≫ (α_ Z (Y ⊗ s) Q).inv) ≫
            (α_ Z Y s).inv ▷ Q := by
      intros
      monoidal
    have e : (α_ (Z ⊗ X) s (prodList (List.replicate m s))).hom ≫
        ((α_ Z X (s ⊗ prodList (List.replicate m s))).hom ≫ Z ◁ g ≫
          (α_ Z Y (s ⊗ prodList (List.replicate m s))).inv) ≫
        (α_ (Z ⊗ Y) s (prodList (List.replicate m s))).inv =
      (α_ Z X s).hom ▷ prodList (List.replicate m s) ≫
        ((α_ Z (X ⊗ s) (prodList (List.replicate m s))).hom ≫ Z ◁ g' ≫
          (α_ Z (Y ⊗ s) (prodList (List.replicate m s))).inv) ≫
        (α_ Z Y s).inv ▷ prodList (List.replicate m s) := by
      rw [hg]
      exact key g
    rw [legsMap_succ, legsMap_succ]
    erw [e]
    rw [legsMap_whiskerRight_comp, legsMap_comp_whiskerRight, legsMap_whiskerLeft m Z g', ← hg]
    monoidal

/-- **A row of hooks on first legs acts pair by pair.** -/
theorem legsMap_hookStrands (ev : s ⊗ s' ⟶ 𝟙_ C) : ∀ m,
    legsMap s s' m (hookStrands ev s m ≫ (λ_ (prodList (List.replicate m s))).inv) =
      (pairArcs s s' s s' m ≫ tensorMany (hookArcs ev) m) ≫ (λ_ (arcsObj s s' m)).inv
  | 0 => by
    show (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv = ((λ_ (𝟙_ C)).hom ≫ 𝟙 _) ≫ (λ_ (𝟙_ C)).inv
    simp
  | m + 1 => by
    have ih := legsMap_hookStrands ev m
    obtain ⟨T, hT⟩ : ∃ T : arcsObj s s' m ⊗ arcsObj s s' m ⟶ arcsObj s s' m,
        T = pairArcs s s' s s' m ≫ tensorMany (hookArcs ev) m := ⟨_, rfl⟩
    obtain ⟨κ, hκ⟩ : ∃ κ : ((s ⊗ s') ⊗ arcsObj s s' m) ⊗ s ⟶ s ⊗ arcsObj s s' m,
        κ = 𝟙 _ ⊗≫ (s ⊗ s') ◁ (β_ s (arcsObj s s' m)).inv ⊗≫
          hookBand ev s ▷ arcsObj s s' m := ⟨_, rfl⟩
    have key : ∀ {Q : C} (h : arcsObj s s' m ⊗ Q ⟶ Q),
        (α_ ((s ⊗ s') ⊗ arcsObj s s' m) s Q).hom ≫
          (((α_ _ _ _).hom ≫ (s ⊗ s') ◁ ((α_ _ _ _).inv ≫
              (β_ s (arcsObj s s' m)).inv ▷ Q ≫ (α_ _ _ _).hom) ≫
            (α_ _ _ _).inv ≫ (hookBand ev s ⊗ₘ h)) ≫
            (λ_ (s ⊗ Q)).inv) ≫ (α_ (𝟙_ C) s Q).inv =
        κ ▷ Q ≫ ((α_ s (arcsObj s s' m) Q).hom ≫ s ◁ (h ≫ (λ_ Q).inv) ≫
          (α_ s (𝟙_ C) Q).inv) ≫ ((ρ_ s).hom ≫ (λ_ s).inv) ▷ Q := by
      intro Q h
      rw [hκ, tensorHom_def]
      monoidal
    rw [legsMap_succ]
    erw [key (hookStrands ev s m)]
    erw [legsMap_whiskerRight_comp, legsMap_comp_whiskerRight, legsMap_whiskerLeft]
    rw [ih, ← hT]
    have hn : T ▷ s' ≫ (β_ s' (arcsObj s s' m)).inv =
        (β_ s' (arcsObj s s' m ⊗ arcsObj s s' m)).inv ≫ s' ◁ T :=
      BraidedCategory.braiding_inv_naturality_left T s'
    show _ = (((α_ _ _ _).hom ≫ (s ⊗ s') ◁ ((α_ _ _ _).inv ≫
          (β_ (s ⊗ s') (arcsObj s s' m)).inv ▷ arcsObj s s' m ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ ((s ⊗ s') ⊗ (s ⊗ s')) ◁ pairArcs s s' s s' m) ≫
        (hookArcs ev ⊗ₘ tensorMany (hookArcs ev) m)) ≫ (λ_ ((s ⊗ s') ⊗ arcsObj s s' m)).inv
    symm
    calc _ = 𝟙 _ ⊗≫ (s ⊗ s') ◁ (β_ (s ⊗ s') (arcsObj s s' m)).inv ▷ arcsObj s s' m ⊗≫
          hookArcs ev ▷ (arcsObj s s' m ⊗ arcsObj s s' m) ⊗≫ (s ⊗ s') ◁ T ⊗≫ 𝟙 _ := by
          rw [hT, tensorHom_def]; simp only [Category.assoc]; rw [whisker_exchange_assoc]; monoidal
      _ = 𝟙 _ ⊗≫ (s ⊗ s') ◁ (β_ s (arcsObj s s' m)).inv ▷ (s' ⊗ arcsObj s s' m) ⊗≫
          (((s ⊗ s') ⊗ s) ◁ (β_ s' (arcsObj s s' m)).inv ▷ arcsObj s s' m ≫
            hookBand ev s ▷ ((s' ⊗ arcsObj s s' m) ⊗ arcsObj s s' m)) ⊗≫
          s ◁ s' ◁ T ⊗≫ 𝟙 _ := by
          rw [BraidedCategory.braiding_tensor_left_inv]; simp only [hookArcs]; monoidal
      _ = 𝟙 _ ⊗≫ (s ⊗ s') ◁ (β_ s (arcsObj s s' m)).inv ▷ (s' ⊗ arcsObj s s' m) ⊗≫
          hookBand ev s ▷ (arcsObj s s' m ⊗ (s' ⊗ arcsObj s s' m)) ⊗≫
          s ◁ ((β_ s' (arcsObj s s' m)).inv ▷ arcsObj s s' m ≫
            (α_ _ _ _).hom ≫ s' ◁ T) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (s ⊗ s') ◁ (β_ s (arcsObj s s' m)).inv ▷ (s' ⊗ arcsObj s s' m) ⊗≫
          hookBand ev s ▷ (arcsObj s s' m ⊗ (s' ⊗ arcsObj s s' m)) ⊗≫
          s ◁ (arcsObj s s' m ◁ ((β_ s' (arcsObj s s' m)).hom ≫ (β_ s' (arcsObj s s' m)).inv) ⊗≫
            (β_ s' (arcsObj s s' m)).inv ▷ arcsObj s s' m ⊗≫ s' ◁ T) ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; monoidal
      _ = 𝟙 _ ⊗≫ (s ⊗ s') ◁ (β_ s (arcsObj s s' m)).inv ▷ (s' ⊗ arcsObj s s' m) ⊗≫
          (hookBand ev s ▷ (arcsObj s s' m ⊗ (s' ⊗ arcsObj s s' m)) ≫
            s ◁ arcsObj s s' m ◁ (β_ s' (arcsObj s s' m)).hom) ⊗≫
          s ◁ (T ▷ s' ≫ (β_ s' (arcsObj s s' m)).inv) ⊗≫ 𝟙 _ := by
          rw [hn, BraidedCategory.braiding_tensor_right_inv]; monoidal
      _ = 𝟙 _ ⊗≫ (s ⊗ s') ◁ ((β_ s (arcsObj s s' m)).inv ▷ (s' ⊗ arcsObj s s' m) ≫
            (s ⊗ arcsObj s s' m) ◁ (β_ s' (arcsObj s s' m)).hom) ⊗≫
          hookBand ev s ▷ (arcsObj s s' m ⊗ (arcsObj s s' m ⊗ s')) ⊗≫
          s ◁ (T ▷ s' ≫ (β_ s' (arcsObj s s' m)).inv) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by rw [← whisker_exchange, hκ]; monoidal

end FiniteTypeFoundations.LinkedRings

end
