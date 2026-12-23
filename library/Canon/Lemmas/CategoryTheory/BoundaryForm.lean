/-
Moving cups to the bottom and caps to the top in a braided category.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Morphisms with their cups at the bottom and their caps at the top

Let `W` be a class of morphisms of a braided category that is closed under composition and
whiskering and has the structure isomorphisms among its members, and let there be given families
of morphisms out of the unit (the cups) and into the unit (the caps).  The composites `t` of a
member of `W` preceded by products of cups and followed by products of caps, all next to the
strands, form a class that is again closed under composition and whiskering: cups move down and
caps move up past everything else by naturality.

* `CategoryTheory.IsOpenClass`: the hypotheses on `W`.
* `CategoryTheory.HasBoundaryForm`: the class of these composites.
* `CategoryTheory.HasBoundaryForm.comp`, `CategoryTheory.HasBoundaryForm.whiskerRight`,
  `CategoryTheory.HasBoundaryForm.whiskerLeft`: the closure.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]

/-- A class of morphisms closed under composition and whiskering that has the structure
isomorphisms of the braided category and their inverses among its members. -/
structure IsOpenClass (W : MorphismProperty D) : Prop where
  comp : ∀ {X Y Z : D} {f : X ⟶ Y} {g : Y ⟶ Z}, W f → W g → W (f ≫ g)
  whiskerLeft : ∀ (X : D) {Y Z : D} {f : Y ⟶ Z}, W f → W (X ◁ f)
  whiskerRight : ∀ {X Y : D} {f : X ⟶ Y}, W f → ∀ Z : D, W (f ▷ Z)
  id : ∀ X : D, W (𝟙 X)
  associator : ∀ X Y Z : D, W (α_ X Y Z).hom ∧ W (α_ X Y Z).inv
  leftUnitor : ∀ X : D, W (λ_ X).hom ∧ W (λ_ X).inv
  rightUnitor : ∀ X : D, W (ρ_ X).hom ∧ W (ρ_ X).inv
  braiding : ∀ X Y : D, W (β_ X Y).hom ∧ W (β_ X Y).inv

/-- Products of cups. -/
inductive IsCups (O : ∀ {Q : D}, (𝟙_ D ⟶ Q) → Prop) : ∀ {Q : D}, (𝟙_ D ⟶ Q) → Prop
  | id : IsCups O (𝟙 (𝟙_ D))
  | of {Q : D} {o : 𝟙_ D ⟶ Q} : O o → IsCups O o
  | tensor {Q Q' : D} {o : 𝟙_ D ⟶ Q} {o' : 𝟙_ D ⟶ Q'} :
      IsCups O o → IsCups O o' → IsCups O ((λ_ (𝟙_ D)).inv ≫ (o ⊗ₘ o'))

/-- Products of caps. -/
inductive IsCaps (I : ∀ {Q : D}, (Q ⟶ 𝟙_ D) → Prop) : ∀ {Q : D}, (Q ⟶ 𝟙_ D) → Prop
  | id : IsCaps I (𝟙 (𝟙_ D))
  | of {Q : D} {i : Q ⟶ 𝟙_ D} : I i → IsCaps I i
  | tensor {Q Q' : D} {i : Q ⟶ 𝟙_ D} {i' : Q' ⟶ 𝟙_ D} :
      IsCaps I i → IsCaps I i' → IsCaps I ((i ⊗ₘ i') ≫ (λ_ (𝟙_ D)).hom)

/-- A member of `W` preceded by cups and followed by caps, all to the right of the strands. -/
def HasBoundaryForm (W : MorphismProperty D) (O : ∀ {Q : D}, (𝟙_ D ⟶ Q) → Prop)
    (I : ∀ {Q : D}, (Q ⟶ 𝟙_ D) → Prop) {X Y : D} (f : X ⟶ Y) : Prop :=
  ∃ (Q R : D) (o : 𝟙_ D ⟶ Q) (i : R ⟶ 𝟙_ D) (t : X ⊗ Q ⟶ Y ⊗ R),
    IsCups O o ∧ IsCaps I i ∧ W t ∧ f = (ρ_ X).inv ≫ X ◁ o ≫ t ≫ Y ◁ i ≫ (ρ_ Y).hom

namespace HasBoundaryForm

variable {W : MorphismProperty D} {O : ∀ {Q : D}, (𝟙_ D ⟶ Q) → Prop}
  {I : ∀ {Q : D}, (Q ⟶ 𝟙_ D) → Prop}

/-- A member of `W` is such a composite. -/
theorem of_mem (hW : IsOpenClass W) {X Y : D} {f : X ⟶ Y} (hf : W f) :
    HasBoundaryForm W O I f :=
  ⟨𝟙_ D, 𝟙_ D, 𝟙 _, 𝟙 _, (ρ_ X).hom ≫ f ≫ (ρ_ Y).inv, .id, .id,
    hW.comp (hW.rightUnitor X).1 (hW.comp hf (hW.rightUnitor Y).2), by simp⟩

/-- A cup is such a composite. -/
theorem of_cup (hW : IsOpenClass W) {Q : D} {o : 𝟙_ D ⟶ Q} (ho : O o) :
    HasBoundaryForm W O I o :=
  ⟨Q, 𝟙_ D, o, 𝟙 _, (λ_ Q).hom ≫ (ρ_ Q).inv, .of ho, .id,
    hW.comp (hW.leftUnitor Q).1 (hW.rightUnitor Q).2, by
      simp only [MonoidalCategory.whiskerLeft_id]; monoidal⟩

/-- A cap is such a composite. -/
theorem of_cap (hW : IsOpenClass W) {R : D} {i : R ⟶ 𝟙_ D} (hi : I i) :
    HasBoundaryForm W O I i :=
  ⟨𝟙_ D, R, 𝟙 _, i, (ρ_ R).hom ≫ (λ_ R).inv, .id, .of hi,
    hW.comp (hW.rightUnitor R).1 (hW.leftUnitor R).2, by
      simp only [MonoidalCategory.whiskerLeft_id]; monoidal⟩

/-- **Closed under composition.** -/
theorem comp (hW : IsOpenClass W) {X Y Z : D} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : HasBoundaryForm W O I f) (hg : HasBoundaryForm W O I g) :
    HasBoundaryForm W O I (f ≫ g) := by
  obtain ⟨Q, R, o, i, t, ho, hi, ht, rfl⟩ := hf
  obtain ⟨Q', R', o', i', t', ho', hi', ht', rfl⟩ := hg
  let σ : (Y ⊗ R) ⊗ Q' ⟶ (Y ⊗ Q') ⊗ R :=
    (α_ Y R Q').hom ≫ Y ◁ (β_ R Q').hom ≫ (α_ Y Q' R).inv
  have hσ : W σ :=
    hW.comp (hW.associator _ _ _).1 (hW.comp (hW.whiskerLeft _ (hW.braiding _ _).1)
      (hW.associator _ _ _).2)
  refine ⟨Q ⊗ Q', R' ⊗ R, (λ_ (𝟙_ D)).inv ≫ (o ⊗ₘ o'), (i' ⊗ₘ i) ≫ (λ_ (𝟙_ D)).hom,
    (α_ X Q Q').inv ≫ t ▷ Q' ≫ σ ≫ t' ▷ R ≫ (α_ Z R' R).hom, ho.tensor ho', hi'.tensor hi,
    hW.comp (hW.associator _ _ _).2 (hW.comp (hW.whiskerRight ht _) (hW.comp hσ
      (hW.comp (hW.whiskerRight ht' _) (hW.associator _ _ _).1))), ?_⟩
  have h1 : (ρ_ (Y ⊗ R)).inv ≫ (Y ⊗ R) ◁ o' ≫ σ ≫ (Y ⊗ Q') ◁ i ≫ (ρ_ (Y ⊗ Q')).hom =
      Y ◁ i ≫ (ρ_ Y).hom ≫ (ρ_ Y).inv ≫ Y ◁ o' := by
    have e : (ρ_ R).inv ≫ R ◁ o' ≫ (β_ R Q').hom ≫ Q' ◁ i ≫ (ρ_ Q').hom = i ≫ o' := by
      rw [BraidedCategory.braiding_naturality_right_assoc, ← whisker_exchange_assoc,
        braiding_tensorUnit_right]
      monoidal
    calc _ = 𝟙 _ ⊗≫ Y ◁ ((ρ_ R).inv ≫ R ◁ o' ≫ (β_ R Q').hom ≫ Q' ◁ i ≫ (ρ_ Q').hom) ⊗≫
          𝟙 _ := by simp only [σ]; monoidal
      _ = Y ◁ i ≫ Y ◁ o' := by rw [e]; monoidal
      _ = _ := by simp
  calc ((ρ_ X).inv ≫ X ◁ o ≫ t ≫ Y ◁ i ≫ (ρ_ Y).hom) ≫
        (ρ_ Y).inv ≫ Y ◁ o' ≫ t' ≫ Z ◁ i' ≫ (ρ_ Z).hom
      = (ρ_ X).inv ≫ X ◁ o ≫ t ≫
          ((ρ_ (Y ⊗ R)).inv ≫ (Y ⊗ R) ◁ o' ≫ σ ≫ (Y ⊗ Q') ◁ i ≫ (ρ_ (Y ⊗ Q')).hom) ≫
            t' ≫ Z ◁ i' ≫ (ρ_ Z).hom := by
        rw [h1]; simp only [Category.assoc]
    _ = (ρ_ X).inv ≫ X ◁ o ≫ (ρ_ (X ⊗ Q)).inv ≫ (t ▷ 𝟙_ D ≫ (Y ⊗ R) ◁ o') ≫ σ ≫
          ((Y ⊗ Q') ◁ i ≫ t' ▷ 𝟙_ D) ≫ (ρ_ (Z ⊗ R')).hom ≫ Z ◁ i' ≫ (ρ_ Z).hom := by
        simp only [Category.assoc, rightUnitor_inv_naturality_assoc, rightUnitor_naturality_assoc]
    _ = (ρ_ X).inv ≫ X ◁ o ≫ (ρ_ (X ⊗ Q)).inv ≫ ((X ⊗ Q) ◁ o' ≫ t ▷ Q') ≫ σ ≫
          (t' ▷ R ≫ (Z ⊗ R') ◁ i) ≫ (ρ_ (Z ⊗ R')).hom ≫ Z ◁ i' ≫ (ρ_ Z).hom := by
        rw [← whisker_exchange t o', whisker_exchange t' i]
    _ = _ := by
        rw [MonoidalCategory.tensorHom_def o o', MonoidalCategory.tensorHom_def' i' i]
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
        monoidal

/-- **Closed under whiskering on the right.** -/
theorem whiskerRight (hW : IsOpenClass W) {X Y : D} {f : X ⟶ Y}
    (hf : HasBoundaryForm W O I f) (A : D) : HasBoundaryForm W O I (f ▷ A) := by
  obtain ⟨Q, R, o, i, t, ho, hi, ht, rfl⟩ := hf
  refine ⟨Q, R, o, i,
    ((α_ X A Q).hom ≫ X ◁ (β_ A Q).hom ≫ (α_ X Q A).inv) ≫ t ▷ A ≫
      ((α_ Y R A).hom ≫ Y ◁ (β_ A R).inv ≫ (α_ Y A R).inv), ho, hi,
    hW.comp (hW.comp (hW.associator _ _ _).1 (hW.comp (hW.whiskerLeft _ (hW.braiding _ _).1)
      (hW.associator _ _ _).2)) (hW.comp (hW.whiskerRight ht _) (hW.comp (hW.associator _ _ _).1
        (hW.comp (hW.whiskerLeft _ (hW.braiding _ _).2) (hW.associator _ _ _).2))), ?_⟩
  have e1 : (ρ_ A).inv ≫ A ◁ o ≫ (β_ A Q).hom = (λ_ A).inv ≫ o ▷ A := by
    rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
    simp
  have e2 : (β_ A R).inv ≫ A ◁ i ≫ (ρ_ A).hom = i ▷ A ≫ (λ_ A).hom := by
    rw [Iso.inv_comp_eq, ← BraidedCategory.braiding_naturality_right_assoc,
      braiding_tensorUnit_right]
    simp
  symm
  calc _ = 𝟙 _ ⊗≫ X ◁ ((ρ_ A).inv ≫ A ◁ o ≫ (β_ A Q).hom) ⊗≫ t ▷ A ⊗≫
        Y ◁ ((β_ A R).inv ≫ A ◁ i ≫ (ρ_ A).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [e1, e2]; monoidal

/-- **Closed under whiskering on the left.** -/
theorem whiskerLeft (hW : IsOpenClass W) (A : D) {X Y : D} {f : X ⟶ Y}
    (hf : HasBoundaryForm W O I f) : HasBoundaryForm W O I (A ◁ f) := by
  obtain ⟨Q, R, o, i, t, ho, hi, ht, rfl⟩ := hf
  exact ⟨Q, R, o, i, (α_ A X Q).hom ≫ A ◁ t ≫ (α_ A Y R).inv, ho, hi,
    hW.comp (hW.associator _ _ _).1 (hW.comp (hW.whiskerLeft _ ht) (hW.associator _ _ _).2),
    by simp only [MonoidalCategory.whiskerLeft_comp]; monoidal⟩

/-- Closed under tensor products. -/
theorem tensor (hW : IsOpenClass W) {X Y X' Y' : D} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (hf : HasBoundaryForm W O I f) (hg : HasBoundaryForm W O I g) :
    HasBoundaryForm W O I (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def]
  exact (hf.whiskerRight hW X').comp hW (hg.whiskerLeft hW Y)

end HasBoundaryForm

end CategoryTheory
