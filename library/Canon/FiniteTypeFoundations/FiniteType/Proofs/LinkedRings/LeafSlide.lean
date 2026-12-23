/-
A band linked with a leaf goes into the slot of the leaf.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.CrossList
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkedRings.RingPass
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkedRings.BandSubstitution

/-!
# A band linked with a leaf

A leaf is clasped with a loop whose first leg runs in a slot.  A band which is linked with the
leaf by the sign of that clasp may be taken into the slot instead: the clasp of the two with the
leaf is replaced by two rings, and the first of these is a hook of the band and the second.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.leafFamily`, `slideFamily`.

## Main results

* `FiniteTypeFoundations.LinkedRings.slideFamily_slotEq`: the band goes into the slot.
* `FiniteTypeFoundations.LinkedRings.slide_chain_slotEq`: so does a family linked with the leaf.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A clasp with two objects side by side. -/
theorem clasp_pair (σ : Bool) (A B V : C) :
    (α_ A V B).inv ≫ clasp σ A V ▷ B ≫ (α_ A V B).hom ≫ A ◁ clasp σ V B =
      A ◁ (crossPair (!σ) V B) ≫ (α_ A B V).inv ≫ clasp σ (A ⊗ B) V ≫ (α_ A B V).hom ≫
        A ◁ (crossPair σ B V) := by
  cases σ
  · simp only [clasp, crossPair, Bool.not_false, if_true, Bool.false_eq_true, if_false,
      BraidedCategory.braiding_tensor_left_inv, BraidedCategory.braiding_tensor_right_inv]
    symm
    calc _ = A ◁ ((β_ V B).hom ≫ (β_ V B).inv) ⊗≫ (β_ V A).inv ▷ B ⊗≫ (β_ A V).inv ▷ B ⊗≫
          A ◁ ((β_ B V).inv ≫ (β_ V B).inv) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [Iso.hom_inv_id]; monoidal
  · simp only [clasp, Pivotal.monodromy, crossPair, Bool.not_true, if_true, Bool.false_eq_true,
      if_false, BraidedCategory.braiding_tensor_left_hom,
      BraidedCategory.braiding_tensor_right_hom]
    symm
    calc _ = A ◁ ((β_ B V).inv ≫ (β_ B V).hom) ⊗≫ (β_ A V).hom ▷ B ⊗≫ (β_ V A).hom ▷ B ⊗≫
          A ◁ ((β_ V B).hom ≫ (β_ B V).hom) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [Iso.inv_hom_id]; monoidal

variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)
variable {X : C}

/-- A leaf clasped with a loop whose first leg runs in a slot. -/
def leafFamily (σ : Bool) (F : ∀ a, X ⊗ a ⟶ X ⊗ a) (l : C) : X ⊗ l ⟶ X ⊗ l :=
  chain η ev (F s) (clasp σ s' l)

/-- The leaf with a band in the slot. -/
def slideFamily (σ : Bool) (F : ∀ a, X ⊗ a ⟶ X ⊗ a) (l a : C) :
    (X ⊗ l) ⊗ a ⟶ (X ⊗ l) ⊗ a :=
  (α_ X l a).hom ≫ X ◁ crossPair (!σ) l a ≫ (α_ X a l).inv ≫
    chain η ev ((α_ X a s).hom ≫ F (a ⊗ s) ≫ (α_ X a s).inv) (clasp σ s' l) ≫
      (α_ X a l).hom ≫ X ◁ crossPair σ a l ≫ (α_ X l a).inv

omit [BraidedCategory C] in
/-- A chain passes a morphism beside its second leg. -/
theorem chain_whiskerLeft {A E E' : C} (f : A ⊗ s ⟶ A ⊗ s) (κ : E ⟶ E') (κ' : E' ⟶ E)
    (m : s' ⊗ E' ⟶ s' ⊗ E') :
    chain η ev f (s' ◁ κ ≫ m ≫ s' ◁ κ') = A ◁ κ ≫ chain η ev f m ≫ A ◁ κ' := by
  calc _ = A ◁ ((λ_ E).inv ≫ η ▷ E) ⊗≫ (f ▷ (s' ⊗ E) ≫ (A ⊗ s) ◁ (s' ◁ κ)) ⊗≫
        (A ⊗ s) ◁ m ⊗≫ A ◁ ((s ⊗ s') ◁ κ' ≫ ev ▷ E) ⊗≫ 𝟙 (A ⊗ E) := by
        simp only [chain, MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (η ▷ E ≫ (s ⊗ s') ◁ κ) ⊗≫ f ▷ (s' ⊗ E') ⊗≫
        (A ⊗ s) ◁ m ⊗≫ A ◁ ((s ⊗ s') ◁ κ' ≫ ev ▷ E) ⊗≫ 𝟙 (A ⊗ E) := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by
        rw [← whisker_exchange η, whisker_exchange ev]
        simp only [chain, MonoidalCategory.tensorHom_def]; monoidal

omit [BraidedCategory C] in
/-- A chain passes a morphism beside its first leg. -/
theorem chain_whiskerRight {A A' E : C} (κ : A ⟶ A') (κ' : A' ⟶ A) (f : A' ⊗ s ⟶ A' ⊗ s)
    (g : s' ⊗ E ⟶ s' ⊗ E) :
    chain η ev (κ ▷ s ≫ f ≫ κ' ▷ s) g = κ ▷ E ≫ chain η ev f g ≫ κ' ▷ E := by
  calc _ = (A ◁ ((λ_ E).inv ≫ η ▷ E) ≫ κ ▷ ((s ⊗ s') ⊗ E)) ⊗≫ f ▷ (s' ⊗ E) ⊗≫
        (κ' ▷ s ▷ (s' ⊗ E) ≫ (A ⊗ s) ◁ g) ⊗≫ A ◁ (ev ▷ E ≫ (λ_ E).hom) := by
        simp only [chain, MonoidalCategory.tensorHom_def]; monoidal
    _ = κ ▷ E ⊗≫ A' ◁ ((λ_ E).inv ≫ η ▷ E) ⊗≫ f ▷ (s' ⊗ E) ⊗≫ (A' ⊗ s) ◁ g ⊗≫
        (κ' ▷ ((s ⊗ s') ⊗ E) ≫ A ◁ (ev ▷ E ≫ (λ_ E).hom)) := by
        rw [whisker_exchange, ← whisker_exchange (κ' ▷ s)]; monoidal
    _ = _ := by
        rw [← whisker_exchange κ']
        simp only [chain, MonoidalCategory.tensorHom_def]; monoidal

omit [BraidedCategory C] in
/-- A loop beside an object passes a morphism of it. -/
theorem closeLoop_conj {A B : C} (φ : A ⟶ B) (φ' : B ⟶ A) (f : B ⊗ s ⟶ B ⊗ s) :
    closeLoop η ev (φ ▷ s ≫ f ≫ φ' ▷ s) = φ ≫ closeLoop η ev f ≫ φ' := by
  calc _ = (ρ_ A).inv ≫ (A ◁ η ≫ φ ▷ (s ⊗ s')) ⊗≫ f ▷ s' ⊗≫
        (φ' ▷ (s ⊗ s') ≫ A ◁ ev) ≫ (ρ_ A).hom := by
        simp only [closeLoop]; monoidal
    _ = _ := by
        rw [whisker_exchange, ← whisker_exchange φ']; simp only [closeLoop]; monoidal

omit [BraidedCategory C] in
/-- A chain inside the second object of a chain. -/
theorem chain_chain {A B E : C} (f : A ⊗ s ⟶ A ⊗ s) (V : s' ⊗ (B ⊗ s) ⟶ s' ⊗ (B ⊗ s))
    (h : s' ⊗ E ⟶ s' ⊗ E) :
    chain η ev f ((α_ s' B E).inv ≫ chain η ev ((α_ s' B s).hom ≫ V ≫ (α_ s' B s).inv) h ≫
        (α_ s' B E).hom) =
      (α_ A B E).inv ≫ chain η ev ((α_ A B s).hom ≫ chain η ev f V ≫ (α_ A B s).inv) h ≫
        (α_ A B E).hom := by
  let u : B ⊗ E ⟶ B ⊗ (s ⊗ (s' ⊗ E)) :=
    B ◁ ((λ_ E).inv ≫ η ▷ E ≫ (α_ s s' E).hom)
  let d : B ⊗ (s ⊗ (s' ⊗ E)) ⟶ B ⊗ E :=
    B ◁ (s ◁ h) ≫ B ◁ ((α_ s s' E).inv ≫ ev ▷ E ≫ (λ_ E).hom)
  have hV : (α_ s' B E).inv ≫ chain η ev ((α_ s' B s).hom ≫ V ≫ (α_ s' B s).inv) h ≫
      (α_ s' B E).hom =
      s' ◁ u ≫ (𝟙 (s' ⊗ (B ⊗ (s ⊗ (s' ⊗ E)))) ⊗≫ V ▷ (s' ⊗ E) ⊗≫
        𝟙 (s' ⊗ (B ⊗ (s ⊗ (s' ⊗ E))))) ≫ s' ◁ d := by
    simp only [chain, u, d, MonoidalCategory.tensorHom_def]; monoidal
  rw [hV, chain_whiskerLeft]
  simp only [chain, u, d, MonoidalCategory.tensorHom_def]
  monoidal

variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- A chain with two rings puts the band in the place of the leg. -/
theorem IsEventFamily.chain_clasp {F : ∀ a, X ⊗ a ⟶ X ⊗ a} (hF : IsEventFamily Ψ F)
    (σ : Bool) (P : C) :
    SlotEq Ψ (chain η ev (F s) (chain η ev (clasp σ s' s) (clasp (!σ) s' P))) (F P) := by
  cases σ
  · exact hF.substitute η ev hpair P
  · refine (SlotEq.of_eq ?_).trans (hF.claspHook η ev hpair P)
    calc chain η ev (F s) (chain η ev (clasp true s' s) (clasp false s' P))
        = X ◁ ((λ_ P).inv ≫ η ▷ P) ⊗≫ F s ▷ (s' ⊗ P) ⊗≫ (X ⊗ s) ◁
            chain η ev (clasp true s' s) (clasp false s' P) ⊗≫
              X ◁ (ev ▷ P ≫ (λ_ P).hom) := by
          simp only [chain, tensorHom_def]; monoidal
      _ = X ◁ ((λ_ P).inv ≫ η ▷ P) ⊗≫ F s ▷ (s' ⊗ P) ⊗≫
          (X ⊗ s) ◁ (𝟙 (s' ⊗ P) ⊗≫ s' ◁ (η ▷ P) ⊗≫ Pivotal.monodromy s' s ▷ (s' ⊗ P)) ⊗≫
            X ◁ ((s ⊗ s') ◁ hookBand ev P ≫ ev ▷ P) ⊗≫ 𝟙 (X ⊗ P) := by
          simp only [chain, tensorHom_def, hookBand, clasp]; monoidal
      _ = _ := by rw [whisker_exchange]; simp only [claspArcs]; monoidal

include hpair in
/-- **A band linked with a leaf goes into the slot.** -/
theorem slideFamily_slotEq {F : ∀ a, X ⊗ a ⟶ X ⊗ a} (hF : IsEventFamily Ψ F) (σ : Bool)
    (l a : C) :
    SlotEq Ψ (slideFamily η ev σ F l a)
      (leafFamily η ev σ F l ▷ a ≫ (α_ X l a).hom ≫ X ◁ clasp σ l a ≫ (α_ X l a).inv) := by
  have h₁ : leafFamily η ev σ F l ▷ a ≫ (α_ X l a).hom ≫ X ◁ clasp σ l a ≫ (α_ X l a).inv =
      (α_ X l a).hom ≫ chain η ev (F s)
        (s' ◁ crossPair (!σ) l a ≫ (α_ s' a l).inv ≫ clasp σ (s' ⊗ a) l ≫ (α_ s' a l).hom ≫
          s' ◁ crossPair σ a l) ≫ (α_ X l a).inv := by
    rw [← clasp_pair]
    calc _ = (α_ X l a).hom ≫ (X ◁ ((λ_ (l ⊗ a)).inv ≫ η ▷ (l ⊗ a)) ⊗≫ F s ▷ (s' ⊗ (l ⊗ a)) ⊗≫
          (X ⊗ s) ◁ (clasp σ s' l ▷ a) ⊗≫
            X ◁ (ev ▷ (l ⊗ a) ≫ 𝟙_ C ◁ clasp σ l a) ⊗≫ 𝟙 (X ⊗ (l ⊗ a))) ≫
              (α_ X l a).inv := by
          simp only [leafFamily, chain, tensorHom_def]; monoidal
      _ = _ := by rw [← whisker_exchange]; simp only [chain, tensorHom_def]; monoidal
  have h₂ : ∀ (f : X ⊗ s ⟶ X ⊗ s) (κ : l ⊗ a ⟶ a ⊗ l) (κ' : a ⊗ l ⟶ l ⊗ a)
      (m : s' ⊗ (a ⊗ l) ⟶ s' ⊗ (a ⊗ l)),
      chain η ev f (s' ◁ κ ≫ m ≫ s' ◁ κ') = X ◁ κ ≫ chain η ev f m ≫ X ◁ κ' := by
    intro f κ κ' m
    exact chain_whiskerLeft η ev f κ κ' m
  have h₃ : linkedPair η ev σ (s' ⊗ a) l =
      chain η ev ((α_ s' a s).hom ≫ chain η ev (clasp σ s' s) (clasp (!σ) s' (a ⊗ s)) ≫
        (α_ s' a s).inv) (clasp σ s' l) := by
    rw [linkedPair, ← chain_assoc]
    refine congrArg (chain η ev · _) ?_
    have h := closeLoop_clasp_tensor η ev σ s' (a ⊗ s) (𝟙 s)
    have h' := closeLoop_clasp_tensor η ev σ (s' ⊗ a) s (𝟙 s)
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id] at h h'
    simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id] at h h'
    rw [← h, ← h']
    have hn := clasp_naturality σ (α_ s' a s).hom (𝟙 s)
    rw [tensorHom_id] at hn
    have e : clasp σ ((s' ⊗ a) ⊗ s) s = (α_ s' a s).hom ▷ s ≫ clasp σ (s' ⊗ (a ⊗ s)) s ≫
        (α_ s' a s).inv ▷ s := by
      rw [reassoc_of% hn, hom_inv_whiskerRight, Category.comp_id]
    rw [e, closeLoop_conj]
  refine SlotEq.symm ((SlotEq.of_eq (h₁.trans (congrArg (fun m => (α_ X l a).hom ≫ m ≫
    (α_ X l a).inv) ((congrArg (chain η ev (F s)) (by simp only [Category.assoc])).trans (h₂ (F s)
      (crossPair (!σ) l a) (crossPair σ a l)
      ((α_ s' a l).inv ≫ clasp σ (s' ⊗ a) l ≫ (α_ s' a l).hom)))))).trans (SlotEq.trans
      ((((SlotEq.chain_right η ev _ ((((hpair σ (s' ⊗ a) l).symm.trans (.of_eq h₃)).comp_right
        _).comp_left _)).comp_right _).comp_left _).comp_right _ |>.comp_left _) ?_))
  rw [chain_chain]
  have key : SlotEq Ψ
      (chain η ev ((α_ X a s).hom ≫ chain η ev (F s)
        (chain η ev (clasp σ s' s) (clasp (!σ) s' (a ⊗ s))) ≫ (α_ X a s).inv) (clasp σ s' l))
      (chain η ev ((α_ X a s).hom ≫ F (a ⊗ s) ≫ (α_ X a s).inv) (clasp σ s' l)) :=
    SlotEq.chain_left η ev (((hF.chain_clasp η ev hpair σ _).comp_right _).comp_left _) _
  refine ((((((key.comp_right _).comp_left _).comp_right _).comp_left _).comp_right _).comp_left
    _).trans (.of_eq ?_)
  simp only [slideFamily, Category.assoc]

include hpair in
/-- The leaf with a band in the slot is an event family in the band. -/
theorem isEventFamily_slideFamily {F : ∀ a, X ⊗ a ⟶ X ⊗ a} (hF : IsEventFamily Ψ F) (σ : Bool)
    (l : C) : IsEventFamily Ψ (slideFamily η ev σ F l) := by
  obtain ⟨Q', Q, U, c, h⟩ :=
    (isEventFamily_whiskerRight (Ψ := Ψ) (leafFamily η ev σ F l)).comp
      ((isEventFamily_clasp η ev hpair σ l).whiskerLeft X)
  exact ⟨Q', Q, U, c, fun a => (slideFamily_slotEq η ev hpair hF σ l a).trans (h a)⟩

/-- A leaf passes a slot behind other objects. -/
theorem leaf_slotBehind {l Y Z B : C} (K : X ⊗ l ⟶ X ⊗ l) (u : Y ⟶ Z ⊗ B)
    (m : l ⊗ B ⟶ l ⊗ B) (v : Z ⊗ B ⟶ Y) :
    slotBehind (X ⊗ l) u (K ▷ B ≫ (α_ X l B).hom ≫ X ◁ m ≫ (α_ X l B).inv) v =
      K ▷ Y ≫ (α_ X l Y).hom ≫ X ◁ slotBehind l u m v ≫ (α_ X l Y).inv := by
  have hK : (β_ Z (X ⊗ l)).inv ≫ Z ◁ K = K ▷ Z ≫ (β_ Z (X ⊗ l)).inv :=
    (BraidedCategory.braiding_inv_naturality_left K Z).symm
  calc _ = (X ⊗ l) ◁ u ⊗≫ ((β_ Z (X ⊗ l)).inv ≫ Z ◁ K) ▷ B ⊗≫ Z ◁ X ◁ m ⊗≫
        (β_ Z (X ⊗ l)).hom ▷ B ⊗≫ (X ⊗ l) ◁ v := by
        simp only [slotBehind]; monoidal
    _ = ((X ⊗ l) ◁ u ≫ K ▷ (Z ⊗ B)) ⊗≫ X ◁ (β_ Z l).inv ▷ B ⊗≫
        ((β_ Z X).inv ▷ (l ⊗ B) ≫ (Z ⊗ X) ◁ m) ⊗≫
        (β_ Z X).hom ▷ (l ⊗ B) ⊗≫ X ◁ (β_ Z l).hom ▷ B ⊗≫ (X ⊗ l) ◁ v := by
        rw [hK]
        simp only [BraidedCategory.braiding_tensor_right_hom,
          BraidedCategory.braiding_tensor_right_inv]
        monoidal
    _ = K ▷ Y ⊗≫ X ◁ l ◁ u ⊗≫ X ◁ (β_ Z l).inv ▷ B ⊗≫ X ◁ Z ◁ m ⊗≫
        ((β_ Z X).inv ≫ (β_ Z X).hom) ▷ (l ⊗ B) ⊗≫ X ◁ (β_ Z l).hom ▷ B ⊗≫
        (X ⊗ l) ◁ v := by
        rw [whisker_exchange, ← whisker_exchange (β_ Z X).inv]; monoidal
    _ = _ := by rw [Iso.inv_hom_id]; simp only [slotBehind]; monoidal

include hpair in
/-- **A loop in the slot of a leaf with a band is the family linked with the leaf.** -/
theorem slide_chain_slotEq {F : ∀ a, X ⊗ a ⟶ X ⊗ a} (hF : IsEventFamily Ψ F) (σ : Bool)
    {l Y : C} (W : ∀ a, a ⊗ Y ⟶ a ⊗ Y)
    (hW : IsEventFamily Ψ fun a => (β_ Y a).hom ≫ W a ≫ (β_ Y a).inv) :
    SlotEq Ψ (chain η ev (slideFamily η ev σ F l s) (chain η ev (clasp (!σ) s' s) (W s')))
      (leafFamily η ev σ F l ▷ Y ≫ (α_ X l Y).hom ≫ X ◁ W l ≫ (α_ X l Y).inv) := by
  obtain ⟨Z, R, u, v, hform⟩ : ∃ (Z R : C) (u : Y ⟶ Z ⊗ R) (v : Z ⊗ R ⟶ Y),
      ∀ a, SlotEq Ψ (W a) (slotBehind a u (clasp σ a R) v) := by
    obtain ⟨Q', R, U, c, hU⟩ := hW
    have e : ∀ a, (β_ Y a).inv ≫ ((β_ Y a).hom ≫ W a ≫ (β_ Y a).inv) ≫ (β_ Y a).hom = W a :=
      fun a => by simp
    cases σ
    · exact ⟨_, _, _, _, fun a => (SlotEq.of_eq (e a).symm).trans
        ((((hU a).trans (.of_eq (eventForm_eq_negative U c a))).comp_right _).comp_left _ |>.trans
          (.of_eq (event_slotBehind false _ _ a)))⟩
    · exact ⟨_, _, _, _, fun a => (SlotEq.of_eq (e a).symm).trans
        ((((hU a).comp_right _).comp_left _).trans (.of_eq (event_slotBehind true U c a)))⟩
  have hslot : ∀ {A : C} {m m' : A ⊗ R ⟶ A ⊗ R}, SlotEq Ψ m m' →
      SlotEq Ψ (slotBehind A u m v) (slotBehind A u m' v) := fun {A m m'} h => by
    have key : ∀ m : A ⊗ R ⟶ A ⊗ R, slotBehind A u m v =
        (A ◁ u ⊗≫ (β_ Z A).inv ▷ R ⊗≫ 𝟙 ((Z ⊗ (A ⊗ R)) ⊗ 𝟙_ C)) ≫ (Z ◁ m) ▷ 𝟙_ C ≫
          (𝟙 ((Z ⊗ (A ⊗ R)) ⊗ 𝟙_ C) ⊗≫ (β_ Z A).hom ▷ R ⊗≫ A ◁ v) := fun m => by
      simp only [slotBehind]; monoidal
    rw [key, key]
    exact h.frame _ _ _ _
  refine (SlotEq.chain_right η ev _ (SlotEq.chain_right η ev _ (hform s'))).trans ?_
  rw [chain_slot, chain_slot]
  have hH := (isEventFamily_slideFamily η ev hpair hF σ l).chain_clasp η ev hpair (!σ) R
  rw [Bool.not_not] at hH
  refine ((hslot (hH.trans (slideFamily_slotEq η ev hpair hF σ l R))).trans
    (.of_eq (leaf_slotBehind _ u _ v))).trans ?_
  exact ((((hform l).symm.whiskerLeft X).comp_right _).comp_left _).comp_left _

end FiniteTypeFoundations.LinkedRings

end
