/-
Composites with a row of clasped arcs insert what the arcs carry.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkedRings.BorromeanWindow

/-!
# Insertion of a window

Let arcs from below hook bands in a slot of a morphism.  Three arcs clasped with them which carry
the Borromean window insert the window on the bands in the slot, and three arcs which carry
nothing insert nothing.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.cupArcs`: three arcs.
* `FiniteTypeFoundations.LinkedRings.hookSlot`: three hooks on bands in their natural order.
* `FiniteTypeFoundations.LinkedRings.hookedSlot`: a morphism whose slot is hooked from the left.

## Main results

* `FiniteTypeFoundations.LinkedRings.comp_hookedSlot`: what is clasped to the hooks goes to the
  slot.
* `FiniteTypeFoundations.LinkedRings.windowArcs_hookSlot`, `cupArcs_hookSlot`.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A morphism with a slot, read with arcs from below which hook the slot from the left. -/
def hookedSlot {A P Q L R Z W : C} (H : A ⊗ P ⟶ Q) (f : Z ⟶ (L ⊗ P) ⊗ R)
    (g : (L ⊗ Q) ⊗ R ⟶ W) : A ⊗ Z ⟶ W :=
  A ◁ f ⊗≫ (β_ A L).hom ▷ P ▷ R ⊗≫ (L ◁ H) ▷ R ≫ g

/-- **What is clasped to the hooks goes to the slot.** -/
theorem comp_hookedSlot {A P Q L R Z W : C} (χ : 𝟙_ C ⟶ A) (H : A ⊗ P ⟶ Q)
    (f : Z ⟶ (L ⊗ P) ⊗ R) (g : (L ⊗ Q) ⊗ R ⟶ W) :
    (λ_ Z).inv ≫ χ ▷ Z ≫ hookedSlot H f g =
      f ≫ (L ◁ ((λ_ P).inv ≫ χ ▷ P ≫ H)) ▷ R ≫ g := by
  have hβ : χ ▷ L ≫ (β_ A L).hom = (λ_ L).hom ≫ (ρ_ L).inv ≫ L ◁ χ := by
    rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]; monoidal
  calc (λ_ Z).inv ≫ χ ▷ Z ≫ hookedSlot H f g
      = (λ_ Z).inv ≫ (χ ▷ Z ≫ A ◁ f) ⊗≫ (β_ A L).hom ▷ P ▷ R ⊗≫ (L ◁ H) ▷ R ≫ g := by
        simp only [hookedSlot]; monoidal
    _ = f ⊗≫ (χ ▷ L ≫ (β_ A L).hom) ▷ P ▷ R ⊗≫ (L ◁ H) ▷ R ≫ g := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hβ]; monoidal

/-- What is put into the slot of a word without lower ends. -/
theorem slotEq_comp_hookedSlot {A P Q L R W : C} {α : Type*} {Ψ : (𝟙_ C ⟶ W) → α} {χ : 𝟙_ C ⟶ A}
    {H : A ⊗ P ⟶ Q} {y : P ⟶ Q} (hy : SlotEq Ψ ((λ_ P).inv ≫ χ ▷ P ≫ H) y)
    (f : 𝟙_ C ⟶ (L ⊗ P) ⊗ R) (g : (L ⊗ Q) ⊗ R ⟶ W) :
    Ψ (χ ≫ (ρ_ A).inv ≫ hookedSlot H f g) = Ψ (f ≫ (L ◁ y) ▷ R ≫ g) := by
  refine Eq.trans (congrArg Ψ ?_) (hy L R f g)
  rw [← comp_hookedSlot]
  monoidal

/-- What is put into the slot above a word with lower ends. -/
theorem slotEq_comp_hookedSlot_two {A A' P Q L R W : C} {α : Type*} {Ψ : (𝟙_ C ⟶ W) → α}
    {χ : 𝟙_ C ⟶ A} {χ' : 𝟙_ C ⟶ A'}
    {H : A ⊗ P ⟶ Q} {y : P ⟶ Q} (hy : SlotEq Ψ ((λ_ P).inv ≫ χ ▷ P ≫ H) y)
    (f : A' ⟶ (L ⊗ P) ⊗ R) (g : (L ⊗ Q) ⊗ R ⟶ W) :
    Ψ ((λ_ (𝟙_ C)).inv ≫ (χ ⊗ₘ χ') ≫ hookedSlot H f g) =
      Ψ (χ' ≫ f ≫ (L ◁ y) ▷ R ≫ g) := by
  refine Eq.trans (congrArg Ψ ?_) ((hy L R (χ' ≫ f) g).trans (congrArg Ψ (Category.assoc _ _ _)))
  rw [Category.assoc, ← comp_hookedSlot, tensorHom_def']
  monoidal

variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

/-- Three arcs. -/
def cupArcs : 𝟙_ C ⟶ ((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s') :=
  η ⊗≫ (s ⊗ s') ◁ η ⊗≫ ((s ⊗ s') ⊗ (s ⊗ s')) ◁ η ⊗≫ 𝟙 (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s'))

/-- Three bands in the opposite order, each over those that were to its right. -/
def reverseBands (a b c : C) : a ⊗ (b ⊗ c) ⟶ (c ⊗ b) ⊗ a :=
  a ◁ (β_ b c).hom ≫ (β_ a (c ⊗ b)).hom

/-- The inverse of the reversal. -/
def reverseBandsInv (a b c : C) : (c ⊗ b) ⊗ a ⟶ a ⊗ (b ⊗ c) :=
  (β_ a (c ⊗ b)).inv ≫ a ◁ (β_ b c).inv

/-- Three hooks on bands in their natural order, the first arc the first band. -/
def hookSlot (a b c : C) :
    (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) ⊗ (a ⊗ (b ⊗ c)) ⟶ a ⊗ (b ⊗ c) :=
  (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) ◁ reverseBands a b c ≫ hookBands ev c b a ≫
    reverseBandsInv a b c

variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
  (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- An arc clasped with a hook leaves nothing on the band. -/
theorem cup_claspHook (P : C) :
    SlotEq Ψ ((λ_ P).inv ≫ (η ≫ claspArcs η ev) ▷ P ≫ hookBand ev P) (𝟙 P) := by
  have h := (isEventFamily_whiskerRight (Ψ := Ψ) (𝟙 (𝟙_ C))).claspHook η ev hpair P
  have h' := (h.comp_left (λ_ P).inv).comp_right (λ_ P).hom
  exact ((SlotEq.of_eq (by monoidal)).trans h').trans (.of_eq (by monoidal))

include hpair in
/-- **Arcs which carry nothing insert nothing.** -/
theorem cupArcs_hookBands (P₂ P₁ P₀ : C) :
    SlotEq Ψ ((λ_ _).inv ≫ (cupArcs η ≫ claspRow η ev) ▷ ((P₂ ⊗ P₁) ⊗ P₀) ≫
      hookBands ev P₂ P₁ P₀) (𝟙 ((P₂ ⊗ P₁) ⊗ P₀)) := by
  obtain ⟨u, hu⟩ : ∃ u, u = η ≫ claspArcs η ev := ⟨_, rfl⟩
  have hP : ∀ P, SlotEq Ψ ((λ_ P).inv ≫ u ▷ P ≫ hookBand ev P) (𝟙 P) := fun P =>
    hu ▸ cup_claspHook η ev hpair P
  have hβ : ∀ Q : C, u ▷ Q ≫ (β_ (s ⊗ s') Q).hom = (λ_ Q).hom ≫ (ρ_ Q).inv ≫ Q ◁ u := fun Q => by
    rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]; monoidal
  have hrow : cupArcs η ≫ claspRow η ev =
      u ⊗≫ (s ⊗ s') ◁ u ⊗≫ ((s ⊗ s') ⊗ (s ⊗ s')) ◁ u ⊗≫
        𝟙 (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) := by
    simp only [cupArcs, claspRow, hu]
    calc _ = 𝟙 _ ⊗≫ (((η ⊗ₘ η) ⊗ₘ η) ≫ ((claspArcs η ev ⊗ₘ claspArcs η ev) ⊗ₘ claspArcs η ev)) ⊗≫
          𝟙 (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) := by
          simp only [tensorHom_def]; monoidal
      _ = _ := by
          rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ← hu]
          simp only [tensorHom_def]; monoidal
  let T : ∀ P, P ⟶ P := fun P => (λ_ P).inv ≫ u ▷ P ≫ hookBand ev P
  have split : (λ_ _).inv ≫ (cupArcs η ≫ claspRow η ev) ▷ ((P₂ ⊗ P₁) ⊗ P₀) ≫
      hookBands ev P₂ P₁ P₀ = ((T P₂) ▷ P₁) ▷ P₀ ≫ (P₂ ◁ T P₁) ▷ P₀ ≫ (P₂ ⊗ P₁) ◁ T P₀ := by
    calc _ = 𝟙 _ ⊗≫ u ▷ ((P₂ ⊗ P₁) ⊗ P₀) ⊗≫
          (s ⊗ s') ◁ (u ▷ (𝟙_ C ⊗ P₂) ≫ (s ⊗ s') ◁ (u ▷ P₂ ≫ hookBand ev P₂)) ▷ (P₁ ⊗ P₀) ⊗≫
          (s ⊗ s') ◁ (β_ (s ⊗ s') P₂).hom ▷ (P₁ ⊗ P₀) ⊗≫
          ((s ⊗ s') ⊗ P₂) ◁ hookBand ev P₁ ▷ P₀ ⊗≫
          (β_ (s ⊗ s') (P₂ ⊗ P₁)).hom ▷ P₀ ⊗≫ (P₂ ⊗ P₁) ◁ hookBand ev P₀ := by
          rw [hrow]; simp only [hookBands]; monoidal
      _ = 𝟙 _ ⊗≫ u ▷ ((P₂ ⊗ P₁) ⊗ P₀) ⊗≫ (s ⊗ s') ◁ T P₂ ▷ (P₁ ⊗ P₀) ⊗≫
          (s ⊗ s') ◁ (u ▷ P₂ ≫ (β_ (s ⊗ s') P₂).hom) ▷ (P₁ ⊗ P₀) ⊗≫
          ((s ⊗ s') ⊗ P₂) ◁ hookBand ev P₁ ▷ P₀ ⊗≫
          (β_ (s ⊗ s') (P₂ ⊗ P₁)).hom ▷ P₀ ⊗≫ (P₂ ⊗ P₁) ◁ hookBand ev P₀ := by
          rw [← whisker_exchange]; simp only [T]; monoidal
      _ = 𝟙 _ ⊗≫ (u ▷ ((P₂ ⊗ P₁) ⊗ P₀) ≫
          (s ⊗ s') ◁ (((T P₂) ▷ P₁) ▷ P₀ ≫ (P₂ ◁ T P₁) ▷ P₀)) ⊗≫
          (β_ (s ⊗ s') (P₂ ⊗ P₁)).hom ▷ P₀ ⊗≫ (P₂ ⊗ P₁) ◁ hookBand ev P₀ := by
          rw [hβ]; simp only [T]; monoidal
      _ = ((T P₂) ▷ P₁) ▷ P₀ ≫ (P₂ ◁ T P₁) ▷ P₀ ⊗≫
          (u ▷ (P₂ ⊗ P₁) ≫ (β_ (s ⊗ s') (P₂ ⊗ P₁)).hom) ▷ P₀ ⊗≫
            (P₂ ⊗ P₁) ◁ hookBand ev P₀ := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by rw [hβ]; simp only [T]; monoidal
  have hR : ∀ {X : C} {x : X ⟶ X}, SlotEq Ψ x (𝟙 X) → ∀ Z, SlotEq Ψ (x ▷ Z) (𝟙 (X ⊗ Z)) := by
    intro X x h Z
    have key : ∀ y : X ⟶ X, y ▷ Z = (𝟙 (X ⊗ Z) ⊗≫ 𝟙 ((𝟙_ C ⊗ X) ⊗ Z)) ≫ (𝟙_ C ◁ y) ▷ Z ≫
        (𝟙 ((𝟙_ C ⊗ X) ⊗ Z) ⊗≫ 𝟙 (X ⊗ Z)) := fun y => by monoidal
    refine ((SlotEq.of_eq (key x)).trans ((h.frame _ _ _ _).trans (.of_eq (key _).symm))).trans
      (.of_eq (id_whiskerRight X Z))
  have hL : ∀ {X : C} {x : X ⟶ X}, SlotEq Ψ x (𝟙 X) → ∀ Z, SlotEq Ψ (Z ◁ x) (𝟙 (Z ⊗ X)) :=
    fun h Z => (h.whiskerLeft Z).trans (.of_eq (MonoidalCategory.whiskerLeft_id Z _))
  refine (SlotEq.of_eq split).trans ?_
  exact ((hR (hR (hP P₂) P₁) P₀).comp ((hR (hL (hP P₁) P₂) P₀).comp
    (hL (hP P₀) (P₂ ⊗ P₁)))).trans (.of_eq (by simp))

/-- What is clasped to hooks in natural order, by hooks in the opposite order. -/
theorem comp_hookSlot (u : 𝟙_ C ⟶ ((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) (a b c : C) :
    (λ_ _).inv ≫ u ▷ (a ⊗ (b ⊗ c)) ≫ hookSlot ev a b c =
      reverseBands a b c ≫ ((λ_ _).inv ≫ u ▷ ((c ⊗ b) ⊗ a) ≫ hookBands ev c b a) ≫
        reverseBandsInv a b c := by
  simp only [hookSlot, Category.assoc]
  rw [← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

include hpair in
/-- **The window goes to the bands in their natural order.** -/
theorem windowArcs_hookSlot (σ τ : Bool) (a b c : C) :
    SlotEq Ψ ((λ_ _).inv ≫ (windowArcs η σ τ ≫ claspRow η ev) ▷ (a ⊗ (b ⊗ c)) ≫
      hookSlot ev a b c) (borromean σ τ a b c) := by
  refine (SlotEq.of_eq (comp_hookSlot ev _ a b c)).trans ?_
  refine ((((windowArcs_claspHook η ev hpair σ τ c b a).comp_right _).comp_left _)).trans
    (.of_eq ?_)
  simp [reverseBands, reverseBandsInv, borromeanFirst]

include hpair in
/-- **Arcs which carry nothing insert nothing in the slot.** -/
theorem cupArcs_hookSlot (a b c : C) :
    SlotEq Ψ ((λ_ _).inv ≫ (cupArcs η ≫ claspRow η ev) ▷ (a ⊗ (b ⊗ c)) ≫
      hookSlot ev a b c) (𝟙 (a ⊗ (b ⊗ c))) := by
  refine (SlotEq.of_eq (comp_hookSlot ev _ a b c)).trans ?_
  refine ((((cupArcs_hookBands η ev hpair c b a).comp_right _).comp_left _)).trans (.of_eq ?_)
  simp [reverseBands, reverseBandsInv]

end FiniteTypeFoundations.LinkedRings

end
