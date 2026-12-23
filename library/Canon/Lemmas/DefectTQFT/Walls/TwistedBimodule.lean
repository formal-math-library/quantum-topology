/-
Bimodules multiplied by an object of the ambient category.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Unit

/-!
# Products of objects with bimodules

* `DefectTQFT.Walls.twist X N`: the bimodule `X ⊗ N`, on which `A` acts on `N` after passing
  over `X`.
* `DefectTQFT.Walls.twist_balanced`: a balanced morphism stays balanced after multiplication by an
  object.
* `DefectTQFT.Walls.twistAssoc`: multiplying twice is multiplying by the product.
* `DefectTQFT.Walls.freeLift`: the map of bimodules `X ⊗ (A ⊗ B) ⟶ N` extending `X ⟶ N`, unique
  by `DefectTQFT.Walls.freeLift_unit`.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj BraidedCategory

noncomputable section

namespace DefectTQFT.Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}
  [MonObj A] [MonObj B] (X : E) (N P Q : Bimod (Mon.mk A) (Mon.mk B))

/-- The bimodule `X ⊗ N`, with `A` passing over `X`. -/
def twist : Bimod (Mon.mk A) (Mon.mk B) where
  X := X ⊗ N.X
  actLeft := (α_ A X N.X).inv ≫ (β_ A X).hom ▷ N.X ≫ (α_ X A N.X).hom ≫ X ◁ N.actLeft
  actRight := (α_ X N.X B).hom ≫ X ◁ N.actRight
  one_actLeft := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, braiding_naturality_left,
      comp_whiskerRight_assoc, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp, bimod_one_actLeft, braiding_tensorUnit_left]
    monoidal
  left_assoc := by
    change μ[A] ▷ (X ⊗ N.X) ≫ _ = _
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, braiding_naturality_left,
      comp_whiskerRight_assoc, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp, bimod_mul_actLeft, braiding_tensor_left_hom,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    monoidal
  actRight_one := by
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, bimod_actRight_one]
    monoidal
  right_assoc := by
    change (X ⊗ N.X) ◁ μ[B] ≫ _ = _
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, bimod_actRight_mul]
    monoidal
  middle_assoc := by
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, bimod_middle,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    monoidal

variable {X N P Q}

/-- The map `X ⊗ N ⟶ X' ⊗ N'` of two maps. -/
def twistMap {X' : E} {N' : Bimod (Mon.mk A) (Mon.mk B)} (f : X ⟶ X') (g : N ⟶ N') :
    twist X N ⟶ twist X' N' where
  hom := f ⊗ₘ g.hom
  left_act_hom := by
    change ((α_ A X N.X).inv ≫ (β_ A X).hom ▷ N.X ≫ (α_ X A N.X).hom ≫ X ◁ N.actLeft) ≫
      (f ⊗ₘ g.hom) = A ◁ (f ⊗ₘ g.hom) ≫
        (α_ A X' N'.X).inv ≫ (β_ A X').hom ▷ N'.X ≫ (α_ X' A N'.X).hom ≫ X' ◁ N'.actLeft
    simp only [Category.assoc, whiskerLeft_comp_tensorHom, bimod_hom_actLeft]
    rw [← id_tensorHom A (f ⊗ₘ g.hom), associator_inv_naturality_assoc,
      tensorHom_comp_whiskerRight_assoc, id_tensorHom, braiding_naturality_right,
      ← whiskerRight_comp_tensorHom_assoc, ← tensorHom_id f A, associator_naturality_assoc,
      tensorHom_comp_whiskerLeft, id_tensorHom]
  right_act_hom := by
    change ((α_ X N.X B).hom ≫ X ◁ N.actRight) ≫ (f ⊗ₘ g.hom) =
      (f ⊗ₘ g.hom) ▷ B ≫ (α_ X' N'.X B).hom ≫ X' ◁ N'.actRight
    rw [Category.assoc, whiskerLeft_comp_tensorHom, bimod_hom_actRight,
      ← tensorHom_id (f ⊗ₘ g.hom) B, associator_naturality_assoc, tensorHom_comp_whiskerLeft,
      tensorHom_id]

variable (X) in
/-- A morphism out of `N ⊗ P` multiplied by an object. -/
def twistHom (h : N.X ⊗ P.X ⟶ Q.X) : (twist X N).X ⊗ P.X ⟶ (twist X Q).X :=
  (α_ X N.X P.X).hom ≫ X ◁ h

variable (X) in
/-- A balanced morphism stays balanced after multiplication by an object. -/
theorem twist_balanced (h : N.X ⊗ P.X ⟶ Q.X) (hh : IsBalancedOverPair N P h) :
    IsBalancedOverPair (twist X N) P (twistHom X h) := by
  obtain ⟨hl, hr⟩ := hh
  simp only [pairLeftFst, pairLeftSnd, pairRightFst, pairRightSnd, Category.assoc,
    cancel_epi] at hl hr
  constructor
  · change ((α_ A (X ⊗ N.X) P.X).inv ≫
        ((α_ A X N.X).inv ≫ (β_ A X).hom ▷ N.X ≫ (α_ X A N.X).hom ≫ X ◁ N.actLeft) ▷ P.X) ≫
          ((α_ X N.X P.X).hom ≫ X ◁ h) =
      ((α_ A (X ⊗ N.X) P.X).inv ≫ (β_ A (X ⊗ N.X)).hom ▷ P.X ≫ (α_ (X ⊗ N.X) A P.X).hom ≫
        (X ⊗ N.X) ◁ P.actLeft) ≫ ((α_ X N.X P.X).hom ≫ X ◁ h)
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, hl,
      associator_naturality_right_assoc, braiding_tensor_right_hom]
    monoidal
  · change ((α_ (X ⊗ N.X) P.X B).hom ≫ (X ⊗ N.X) ◁ (β_ P.X B).hom ≫
        (α_ (X ⊗ N.X) B P.X).inv ≫ ((α_ X N.X B).hom ≫ X ◁ N.actRight) ▷ P.X) ≫
          ((α_ X N.X P.X).hom ≫ X ◁ h) =
      ((α_ (X ⊗ N.X) P.X B).hom ≫ (X ⊗ N.X) ◁ P.actRight) ≫ ((α_ X N.X P.X).hom ≫ X ◁ h)
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      associator_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp X (N.X ◁ P.actRight), ← hr]
    monoidal

variable (X) in
/-- It respects the outer action of `A`. -/
theorem twist_actLeft (h : N.X ⊗ P.X ⟶ Q.X) (hl : A ◁ h ≫ Q.actLeft = pairLeftFst N P ≫ h) :
    A ◁ twistHom X h ≫ (twist X Q).actLeft =
      pairLeftFst (twist X N) P ≫ twistHom X h := by
  change A ◁ ((α_ X N.X P.X).hom ≫ X ◁ h) ≫
      (α_ A X Q.X).inv ≫ (β_ A X).hom ▷ Q.X ≫ (α_ X A Q.X).hom ≫ X ◁ Q.actLeft =
    ((α_ A (X ⊗ N.X) P.X).inv ≫
      ((α_ A X N.X).inv ≫ (β_ A X).hom ▷ N.X ≫ (α_ X A N.X).hom ≫ X ◁ N.actLeft) ▷ P.X) ≫
        ((α_ X N.X P.X).hom ≫ X ◁ h)
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, hl,
    associator_naturality_middle_assoc]
  simp only [pairLeftFst, Category.assoc]
  monoidal

omit [BraidedCategory E] in
/-- The action of `B` on the second factor, after multiplication by an object. -/
theorem whiskerLeft_actRight_assoc {Z W : E} (h : N.X ⊗ P.X ⟶ Q.X) (g : Q.X ⊗ B ⟶ Z)
    (k : X ⊗ Z ⟶ W) :
    ((α_ X N.X P.X).hom ≫ X ◁ h) ▷ B ≫ (α_ X Q.X B).hom ≫ X ◁ g ≫ k =
      (α_ (X ⊗ N.X) P.X B).hom ≫ (α_ X N.X (P.X ⊗ B)).hom ≫
        X ◁ ((α_ N.X P.X B).inv ≫ h ▷ B ≫ g) ≫ k := by
  monoidal

variable (X) in
/-- It respects the outer action of `B`. -/
theorem twist_actRight (h : N.X ⊗ P.X ⟶ Q.X) (hr : h ▷ B ≫ Q.actRight = pairRightSnd N P ≫ h) :
    twistHom X h ▷ B ≫ (twist X Q).actRight =
      pairRightSnd (twist X N) P ≫ twistHom X h := by
  change ((α_ X N.X P.X).hom ≫ X ◁ h) ▷ B ≫ (α_ X Q.X B).hom ≫ X ◁ Q.actRight =
    ((α_ (X ⊗ N.X) P.X B).hom ≫ (X ⊗ N.X) ◁ P.actRight) ≫ ((α_ X N.X P.X).hom ≫ X ◁ h)
  rw [← Category.comp_id (X ◁ Q.actRight), whiskerLeft_actRight_assoc, Category.comp_id, hr]
  simp only [pairRightSnd, Category.assoc]
  monoidal

variable (N) in
/-- The action of `A ⊗ B` on `X ⊗ N` from the right is the one on `N`. -/
theorem actPairUnit_twist :
    actPairUnit (twist X N) = (α_ X N.X (A ⊗ B)).hom ≫ X ◁ actPairUnit N := by
  change (α_ (X ⊗ N.X) A B).inv ≫ ((β_ A (X ⊗ N.X)).inv ≫
      (α_ A X N.X).inv ≫ (β_ A X).hom ▷ N.X ≫ (α_ X A N.X).hom ≫ X ◁ N.actLeft) ▷ B ≫
    (α_ X N.X B).hom ≫ X ◁ N.actRight = _
  have h : (β_ A (X ⊗ N.X)).inv ≫ (α_ A X N.X).inv ≫ (β_ A X).hom ▷ N.X ≫ (α_ X A N.X).hom =
      (α_ X N.X A).hom ≫ X ◁ (β_ A N.X).inv := by
    rw [braiding_tensor_right_inv]
    simp
  rw [reassoc_of% h]
  simp only [actPairUnit]
  monoidal

variable (A B) in
/-- `A ⊗ B` acts on itself by its multiplication: the product of the units is neutral. -/
theorem pairUnitElement_actPairUnit :
    (λ_ (A ⊗ B)).inv ≫ pairUnitElement A B ▷ (A ⊗ B) ≫ actPairUnit (pairUnit A B) =
      𝟙 (A ⊗ B) := by
  have hk : (ρ_ A).inv ≫ A ◁ pairUnitElement A B ≫ (α_ A A B).inv ≫ μ[A] ▷ B =
      (ρ_ A).inv ≫ A ◁ η[B] := by
    simp only [pairUnitElement, tensorHom_def', MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, MonObj.mul_one]
    monoidal
  change (λ_ (A ⊗ B)).inv ≫ pairUnitElement A B ▷ (A ⊗ B) ≫ (α_ (A ⊗ B) A B).inv ≫
    ((β_ A (A ⊗ B)).inv ≫ (α_ A A B).inv ≫ μ[A] ▷ B) ▷ B ≫ (α_ A B B).hom ≫ A ◁ μ[B] = _
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    braiding_inv_naturality_left_assoc]
  rw [braiding_inv_tensorUnit_right]
  trans ((ρ_ A).inv ≫ A ◁ pairUnitElement A B ≫ (α_ A A B).inv ≫ μ[A] ▷ B) ▷ B ≫
    (α_ A B B).hom ≫ A ◁ μ[B]
  · monoidal
  · rw [hk, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp, MonObj.one_mul]
    monoidal

/-- The action of `A ⊗ B` from the right is natural. -/
theorem actPairUnit_natural (g : N ⟶ P) :
    g.hom ▷ (A ⊗ B) ≫ actPairUnit P = actPairUnit N ≫ g.hom := by
  simp only [actPairUnit, comp_whiskerRight, Category.assoc]
  rw [bimod_hom_actRight, ← comp_whiskerRight_assoc N.actLeft, bimod_hom_actLeft,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc (g.hom ▷ A),
    braiding_inv_naturality_left]
  simp only [comp_whiskerRight, Category.assoc]

variable (X) in
/-- The generator of the free bimodule `X ⊗ (A ⊗ B)`. -/
def freeGen : X ⟶ (twist X (pairUnit A B)).X :=
  (ρ_ X).inv ≫ X ◁ pairUnitElement A B

variable (N) in
/-- Multiplying twice by objects is multiplying by their product. -/
def twistAssoc (Y : E) : twist X (twist Y N) ⟶ twist (X ⊗ Y) N where
  hom := (α_ X Y N.X).inv
  left_act_hom := by
    change ((α_ A X (Y ⊗ N.X)).inv ≫ (β_ A X).hom ▷ (Y ⊗ N.X) ≫ (α_ X A (Y ⊗ N.X)).hom ≫
        X ◁ ((α_ A Y N.X).inv ≫ (β_ A Y).hom ▷ N.X ≫ (α_ Y A N.X).hom ≫ Y ◁ N.actLeft)) ≫
          (α_ X Y N.X).inv =
      A ◁ (α_ X Y N.X).inv ≫ (α_ A (X ⊗ Y) N.X).inv ≫ (β_ A (X ⊗ Y)).hom ▷ N.X ≫
        (α_ (X ⊗ Y) A N.X).hom ≫ (X ⊗ Y) ◁ N.actLeft
    rw [braiding_tensor_right_hom]
    monoidal
  right_act_hom := by
    change ((α_ X (Y ⊗ N.X) B).hom ≫ X ◁ ((α_ Y N.X B).hom ≫ Y ◁ N.actRight)) ≫
        (α_ X Y N.X).inv =
      (α_ X Y N.X).inv ▷ B ≫ (α_ (X ⊗ Y) N.X B).hom ≫ (X ⊗ Y) ◁ N.actRight
    monoidal

section Lift

variable [IsCommMonObj A] [IsCommMonObj B]

/-- The map out of the free bimodule extending a morphism. -/
def freeLift (k : X ⟶ N.X) : twist X (pairUnit A B) ⟶ N where
  hom := k ▷ (A ⊗ B) ≫ actPairUnit N
  left_act_hom := by
    change ((α_ A X (A ⊗ B)).inv ≫ (β_ A X).hom ▷ (A ⊗ B) ≫ (α_ X A (A ⊗ B)).hom ≫
        X ◁ ((α_ A A B).inv ≫ μ[A] ▷ B)) ≫ k ▷ (A ⊗ B) ≫ actPairUnit N =
      A ◁ (k ▷ (A ⊗ B) ≫ actPairUnit N) ≫ N.actLeft
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [actPairUnit_actLeft, (actPairUnit_balanced N).1]
    simp only [pairLeftSnd, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc (A ◁ k),
      braiding_naturality_right, comp_whiskerRight_assoc, associator_naturality_left_assoc,
      ← whisker_exchange_assoc k]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  right_act_hom := by
    change ((α_ X (A ⊗ B) B).hom ≫ X ◁ ((α_ A B B).hom ≫ A ◁ μ[B])) ≫
        k ▷ (A ⊗ B) ≫ actPairUnit N =
      (k ▷ (A ⊗ B) ≫ actPairUnit N) ▷ B ≫ N.actRight
    rw [comp_whiskerRight, Category.assoc, Category.assoc, actPairUnit_actRight]
    simp only [pairRightSnd, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc k]

omit [IsCommMonObj A] [IsCommMonObj B] in
/-- The generator acted on by `A ⊗ B` is the whole free bimodule. -/
theorem freeGen_actPairUnit :
    freeGen X ▷ (A ⊗ B) ≫ actPairUnit (twist X (pairUnit A B)) = 𝟙 _ := by
  rw [actPairUnit_twist]
  change ((ρ_ X).inv ≫ X ◁ pairUnitElement A B) ▷ (A ⊗ B) ≫
    (α_ X (A ⊗ B) (A ⊗ B)).hom ≫ X ◁ actPairUnit (pairUnit A B) = 𝟙 (X ⊗ (A ⊗ B))
  rw [comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp]
  trans X ◁ ((λ_ (A ⊗ B)).inv ≫ pairUnitElement A B ▷ (A ⊗ B) ≫ actPairUnit (pairUnit A B))
  · monoidal
  · rw [pairUnitElement_actPairUnit]
    simp

/-- The extension restricts to the morphism. -/
theorem freeGen_freeLift (k : X ⟶ N.X) : freeGen X ≫ (freeLift k).hom = k := by
  change ((ρ_ X).inv ≫ X ◁ pairUnitElement A B) ≫ k ▷ (A ⊗ B) ≫ actPairUnit N = k
  rw [Category.assoc, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc,
    actPairUnit_pairUnitElement, Category.comp_id]

/-- A map out of the free bimodule is the extension of its restriction. -/
theorem freeLift_unit (f : twist X (pairUnit A B) ⟶ N) : freeLift (freeGen X ≫ f.hom) = f := by
  apply Bimod.hom_ext
  change (freeGen X ≫ f.hom) ▷ (A ⊗ B) ≫ actPairUnit N = f.hom
  rw [comp_whiskerRight, Category.assoc, actPairUnit_natural]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f.hom) freeGen_actPairUnit)).trans
    (Category.id_comp _)

end Lift

end DefectTQFT.Walls
