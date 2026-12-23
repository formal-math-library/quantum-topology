/-
Standard cells from handles on the first components and motions.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.NormalForms
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.StandardSteps

/-!
# Handles at the front

A motion is a twist of a component or an exchange of two neighbouring components, behind any
number of further components.  A standard handle behind a component is, by the naturality of the
braiding of endomorphisms of the unit object, the same handle on the first components between
exchanges.  So composites of standard cells are composites of handles on the first components
and motions.

## Main definitions

* `Push.swapCell`: the exchange of the first two components.
* `Push.IsMotionCell`: the motions.
* `Push.IsFrontCell`: the six handles on the first components, and the motions.

## Main results

* `Push.IsStandardCell.isComposite_front`: a standard cell is a composite of front cells.
* `Push.IsComposite.front`: so is a composite of standard cells.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open BordismPresentation.MappingClass

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Braiding

open Canon.SymmetricMonoidalBicategory Canon.SymmetricMonoidalBicategoryData

variable {B : Type u} [Bicategory.{w, v} B] [Canon.SymmetricMonoidalBicategory B]
  (g p q : (unit : B) ⟶ unit)

/-- Two braidings cancel. -/
theorem endUnitBraiding_cancel :
    (endUnitBraiding g p).hom ≫ (endUnitBraiding p g).hom = 𝟙 _ := by
  rw [endUnitBraiding_symmetry g p, Iso.symm_hom, Iso.inv_hom_id]

/-- The braiding with a composite in the second variable. -/
theorem endUnitBraiding_comp_right :
    (endUnitBraiding g (p ≫ q)).hom =
      (α_ g p q).inv ≫ (endUnitBraiding g p).hom ▷ q ≫ (α_ p g q).hom ≫
        p ◁ (endUnitBraiding g q).hom ≫ (α_ p q g).inv := by
  rw [endUnitBraiding_symmetry g (p ≫ q), Iso.symm_hom, endUnitBraiding_symmetry g p,
    endUnitBraiding_symmetry g q]
  refine Iso.inv_ext ?_
  rw [endUnitBraiding_comp_left]
  simp

variable {p q}

/-- A cell behind `g` is the cell before `g`, between braidings. -/
theorem whiskerLeft_whiskerRight_braiding (k : p ⟶ q)
    (C : (unit : B) ⟶ unit) :
    g ◁ (k ▷ C) = (α_ g p C).inv ≫ (endUnitBraiding g p).hom ▷ C ≫ (k ▷ g) ▷ C ≫
      (endUnitBraiding q g).hom ▷ C ≫ (α_ g q C).hom := by
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    ← endUnitBraiding_naturality_right g k, Category.assoc, endUnitBraiding_cancel,
    Category.comp_id]
  simp

/-- The braiding with the unit in the second variable. -/
theorem endUnitBraiding_unit_right :
    (endUnitBraiding g (𝟙 (unit : B))).hom = (ρ_ g).hom ≫ (λ_ g).inv :=
  braiding_tensorUnit_right (C := (unit : B) ⟶ unit) g

/-- The braiding with the unit in the first variable. -/
theorem endUnitBraiding_unit_left :
    (endUnitBraiding (𝟙 (unit : B)) g).hom = (λ_ g).hom ≫ (ρ_ g).inv :=
  braiding_tensorUnit_left (C := (unit : B) ⟶ unit) g

end Braiding

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) (h : D.IsRibbon)

/-- The exchange of the first two components. -/
abbrev swapCell (a b : ℕ) (hs : List ℕ) :
    StandardHandle.closed D (a :: b :: hs) ⟶ StandardHandle.closed D (b :: a :: hs) :=
  (α_ _ _ _).inv ≫
    (Canon.SymmetricMonoidalBicategory.endUnitBraiding (surface D a) (surface D b)).hom ▷
      StandardHandle.closed D hs ≫ (α_ _ _ _).hom

/-- The motions: twists and exchanges, behind any number of components. -/
inductive IsMotionCell : ∀ hs hs' : List ℕ,
    (StandardHandle.closed D hs ⟶ StandardHandle.closed D hs') → Prop
  /-- A twist of the first component. -/
  | twist (g : ℕ) (hs : List ℕ) {x : Aut (surface D g)} :
      x ∈ componentTwists D h g →
        IsMotionCell (g :: hs) (g :: hs) (x.hom ▷ StandardHandle.closed D hs)
  /-- The first two components exchanged. -/
  | swap (a b : ℕ) (hs : List ℕ) : IsMotionCell (a :: b :: hs) (b :: a :: hs) (swapCell D a b hs)
  /-- A motion behind a further component. -/
  | behind (g : ℕ) {hs hs' : List ℕ}
      {z : StandardHandle.closed D hs ⟶ StandardHandle.closed D hs'} :
      IsMotionCell hs hs' z → IsMotionCell (g :: hs) (g :: hs') (surface D g ◁ z)

/-- The six standard handles on the first components, and the motions. -/
inductive IsFrontCell : ∀ hs hs' : List ℕ,
    (StandardHandle.closed D hs ⟶ StandardHandle.closed D hs') → Prop
  /-- A component added. -/
  | birth (hs : List ℕ) : IsFrontCell hs (0 :: hs) (StandardHandle.birth D hs)
  /-- A component removed. -/
  | death (hs : List ℕ) : IsFrontCell (0 :: hs) hs (StandardHandle.death D hs)
  /-- A handle inserted. -/
  | genus (a : ℕ) (hs : List ℕ) : IsFrontCell (a :: hs) ((a + 1) :: hs)
      (StandardHandle.genus D a ▷ StandardHandle.closed D hs)
  /-- A handle removed. -/
  | lower (a : ℕ) (hs : List ℕ) : IsFrontCell ((a + 1) :: hs) (a :: hs)
      (StandardHandle.lower D a ▷ StandardHandle.closed D hs)
  /-- Two components joined. -/
  | join (a b : ℕ) (hs : List ℕ) : IsFrontCell (a :: b :: hs) ((b + a) :: hs)
      (StandardHandle.joinFirst D a b hs)
  /-- A component split. -/
  | split (a b : ℕ) (hs : List ℕ) : IsFrontCell ((b + a) :: hs) (a :: b :: hs)
      (StandardHandle.splitFirst D a b hs)
  /-- A motion. -/
  | motion {hs hs' : List ℕ} {z : StandardHandle.closed D hs ⟶ StandardHandle.closed D hs'} :
      IsMotionCell D h hs hs' z → IsFrontCell hs hs' z

/-- A handle on one component behind a further component. -/
theorem whiskerLeft_oneHandle (g : ℕ) {a a' : ℕ} (k : surface D a ⟶ surface D a') (hs : List ℕ) :
    surface D g ◁ (k ▷ StandardHandle.closed D hs) =
      swapCell D g a hs ≫ k ▷ StandardHandle.closed D (g :: hs) ≫ swapCell D a' g hs := by
  refine (whiskerLeft_whiskerRight_braiding _ k _).trans ?_
  simp only [swapCell, StandardHandle.closed]
  simp

/-- Two components joined behind a further component. -/
theorem whiskerLeft_twoToOne (g : ℕ) {a b n : ℕ}
    (k : surface D a ≫ surface D b ⟶ surface D n) (hs : List ℕ) :
    surface D g ◁ ((α_ _ _ _).inv ≫ k ▷ StandardHandle.closed D hs) =
      swapCell D g a (b :: hs) ≫ surface D a ◁ swapCell D g b hs ≫
        ((α_ _ _ _).inv ≫ k ▷ StandardHandle.closed D (g :: hs)) ≫ swapCell D n g hs := by
  rw [whiskerLeft_comp]
  refine (congrArg (_ ≫ ·) (whiskerLeft_whiskerRight_braiding _ k _)).trans ?_
  refine (congrArg (fun t => _ ≫ _ ≫ t ▷ _ ≫ _) (endUnitBraiding_comp_right _ _ _)).trans ?_
  simp only [swapCell, StandardHandle.closed]
  bicategory

/-- A component split behind a further component. -/
theorem whiskerLeft_oneToTwo (g : ℕ) {a b n : ℕ}
    (k : surface D n ⟶ surface D a ≫ surface D b) (hs : List ℕ) :
    surface D g ◁ (k ▷ StandardHandle.closed D hs ≫ (α_ _ _ _).hom) =
      swapCell D g n hs ≫ (k ▷ StandardHandle.closed D (g :: hs) ≫ (α_ _ _ _).hom) ≫
        surface D a ◁ swapCell D b g hs ≫ swapCell D a g (b :: hs) := by
  rw [whiskerLeft_comp]
  refine (congrArg (· ≫ _) (whiskerLeft_whiskerRight_braiding _ k _)).trans ?_
  refine (congrArg (fun t => (_ ≫ _ ≫ _ ≫ t ▷ _ ≫ _) ≫ _)
    (Canon.SymmetricMonoidalBicategory.endUnitBraiding_comp_left _ _ _)).trans ?_
  simp only [swapCell, StandardHandle.closed]
  bicategory

/-- A component born behind a further component. -/
theorem whiskerLeft_zeroToOne (g : ℕ) {n : ℕ} (k : 𝟙 _ ⟶ surface D n) (hs : List ℕ) :
    surface D g ◁ ((λ_ _).inv ≫ k ▷ StandardHandle.closed D hs) =
      ((λ_ _).inv ≫ k ▷ StandardHandle.closed D (g :: hs)) ≫ swapCell D n g hs := by
  rw [whiskerLeft_comp]
  refine (congrArg (_ ≫ ·) (whiskerLeft_whiskerRight_braiding _ k _)).trans ?_
  refine (congrArg (fun t => _ ≫ _ ≫ t ▷ _ ≫ _) (endUnitBraiding_unit_right _)).trans ?_
  simp only [swapCell, StandardHandle.closed]
  bicategory

/-- A component removed behind a further component. -/
theorem whiskerLeft_oneToZero (g : ℕ) {n : ℕ} (k : surface D n ⟶ 𝟙 _) (hs : List ℕ) :
    surface D g ◁ (k ▷ StandardHandle.closed D hs ≫ (λ_ _).hom) =
      swapCell D g n hs ≫ (k ▷ StandardHandle.closed D (g :: hs) ≫ (λ_ _).hom) := by
  rw [whiskerLeft_comp]
  refine (congrArg (· ≫ _) (whiskerLeft_whiskerRight_braiding _ k _)).trans ?_
  refine (congrArg (fun t => (_ ≫ _ ≫ _ ≫ t ▷ _ ≫ _) ≫ _) (endUnitBraiding_unit_left _)).trans ?_
  simp only [swapCell, StandardHandle.closed]
  bicategory

variable {D h}

/-- One cell is a composite. -/
theorem IsComposite.single {S₀ : ∀ hs hs' : List ℕ,
      (StandardHandle.closed D hs ⟶ StandardHandle.closed D hs') → Prop} {hs hs' : List ℕ}
    {c : StandardHandle.closed D hs ⟶ StandardHandle.closed D hs'} (hc : S₀ hs hs' c) :
    IsComposite D S₀ c := by
  simpa using (IsComposite.id hs).append hc

/-- A front cell behind a further component is a composite of front cells. -/
theorem IsFrontCell.behind (g : ℕ) {hs hs' : List ℕ}
    {z : StandardHandle.closed D hs ⟶ StandardHandle.closed D hs'}
    (hz : IsFrontCell D h hs hs' z) :
    IsComposite D (IsFrontCell D h) (hs := g :: hs) (hs' := g :: hs') (surface D g ◁ z) := by
  have sw : ∀ a b hs, IsComposite D (IsFrontCell D h) (swapCell D a b hs) := fun a b hs =>
    .single (.motion (.swap a b hs))
  have sw' : ∀ a b c hs, IsComposite D (IsFrontCell D h) (hs := a :: b :: c :: hs)
      (hs' := a :: c :: b :: hs) (surface D a ◁ swapCell D b c hs) :=
    fun a b c hs => .single (.motion (.behind a (.swap b c hs)))
  cases hz with
  | birth hs =>
    have e : ∀ l : List ℕ, StandardHandle.birth D l =
        (λ_ _).inv ≫ (D.nu ≫ D.unit ◁ (λ_ D.counit).inv :
          𝟙 _ ⟶ surface D 0) ▷ StandardHandle.closed D l := fun l =>
      congrArg ((λ_ _).inv ≫ ·) (comp_whiskerRight _ _ _).symm
    have hc : surface D g ◁ StandardHandle.birth D hs =
        StandardHandle.birth D (g :: hs) ≫ swapCell D 0 g hs :=
      ((congrArg (surface D g ◁ ·) (e hs)).trans (whiskerLeft_zeroToOne D g _ hs)).trans
        (congrArg (· ≫ swapCell D 0 g hs) (e (g :: hs)).symm)
    rw [hc]
    exact (IsComposite.single (IsFrontCell.birth (g :: hs))).comp (sw 0 g hs)
  | death =>
    have e : ∀ l : List ℕ, StandardHandle.death D l =
        ((D.unit ◁ (λ_ D.counit).hom ≫ D.nuDagger : surface D 0 ⟶ 𝟙 _)) ▷
          StandardHandle.closed D l ≫ (λ_ _).hom := fun l =>
      ((congrArg (· ≫ (λ_ _).hom) (comp_whiskerRight _ _ _)).trans (Category.assoc _ _ _)).symm
    have hc : surface D g ◁ StandardHandle.death D hs' =
        swapCell D g 0 hs' ≫ StandardHandle.death D (g :: hs') :=
      ((congrArg (surface D g ◁ ·) (e hs')).trans (whiskerLeft_oneToZero D g _ hs')).trans
        (congrArg (swapCell D g 0 hs' ≫ ·) (e (g :: hs')).symm)
    rw [hc]
    exact (sw g 0 hs').comp (IsComposite.single (IsFrontCell.death (g :: hs')))
  | genus a hs =>
    exact whiskerLeft_oneHandle D g _ hs ▸
      (sw g a hs).comp ((IsComposite.single (.genus a (g :: hs))).comp (sw (a + 1) g hs))
  | lower a hs =>
    exact whiskerLeft_oneHandle D g _ hs ▸
      (sw g (a + 1) hs).comp ((IsComposite.single (.lower a (g :: hs))).comp (sw a g hs))
  | join a b hs =>
    exact whiskerLeft_twoToOne D g _ hs ▸ (sw g a (b :: hs)).comp ((sw' a g b hs).comp
      ((IsComposite.single (.join a b (g :: hs))).comp (sw (b + a) g hs)))
  | split a b hs =>
    exact whiskerLeft_oneToTwo D g _ hs ▸ (sw g (b + a) hs).comp
      ((IsComposite.single (.split a b (g :: hs))).comp ((sw' a b g hs).comp (sw a g (b :: hs))))
  | motion hm => exact .single (.motion (.behind g hm))

/-- A composite of front cells behind a further component is one. -/
theorem IsComposite.front_behind (g : ℕ) {hs hs' : List ℕ}
    {z : StandardHandle.closed D hs ⟶ StandardHandle.closed D hs'}
    (hz : IsComposite D (IsFrontCell D h) z) :
    IsComposite D (IsFrontCell D h) (hs := g :: hs) (hs' := g :: hs') (surface D g ◁ z) := by
  induction hz with
  | id =>
    rw [whiskerLeft_id]
    exact .id _
  | append _ hc ih =>
    rw [whiskerLeft_comp]
    exact ih.comp (hc.behind g)

/-- **A standard cell is a composite of front cells.** -/
theorem IsStandardCell.isComposite_front {hs hs' : List ℕ}
    {z : StandardHandle.closed D hs ⟶ StandardHandle.closed D hs'}
    (hz : IsStandardCell D h hs hs' z) : IsComposite D (IsFrontCell D h) z := by
  induction hz with
  | birth hs => exact .single (.birth hs)
  | death hs => exact .single (.death hs)
  | genus a hs => exact .single (.genus a hs)
  | lower a hs => exact .single (.lower a hs)
  | join a b hs => exact .single (.join a b hs)
  | split a b hs => exact .single (.split a b hs)
  | twist g hs hx => exact .single (.motion (.twist g hs hx))
  | swap a b hs => exact .single (.motion (.swap a b hs))
  | behind g _ ih => exact ih.front_behind g

/-- **A composite of standard cells is a composite of front cells.** -/
theorem IsComposite.front {hs hs' : List ℕ}
    {z : StandardHandle.closed D hs ⟶ StandardHandle.closed D hs'}
    (hz : IsComposite D (IsStandardCell D h) z) : IsComposite D (IsFrontCell D h) z := by
  induction hz with
  | id => exact .id _
  | append _ hc ih => exact ih.comp hc.isComposite_front

end BordismPresentation.Push
