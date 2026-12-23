/-
The loops of the two layers at rest in either order.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RestLoop
import Canon.Lemmas.ModifiedTrace.BraidClosure
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Loop

/-!
# The two loops at rest commute

At rest each letter of a block is crossed by one of the two layers with a braiding.  So the
braiding of the two lines slides across the block from one side to the other, and as the traced
pair of lines is closed it cancels: the loop of either layer may be the outer one.

## Main definitions

* `FurtherProofs.Orbifold.dblCrossBar`: two strands cross back one object.

## Main results

* `FurtherProofs.Orbifold.restCross_slide`, `restCrossBar_slide`: the braiding slides across.
* `FurtherProofs.Orbifold.restLoop_comm`: the loops at rest commute.
-/

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open FieldTheoryResults.Orbifold

universe w v u

noncomputable section

namespace FurtherProofs.Orbifold

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y T T' : C}

/-- Two strands cross back one object, the second strand first. -/
def dblCrossBar (a : T ⊗ X ⟶ X ⊗ T) (b : T' ⊗ X ⟶ X ⊗ T') :
    (T ⊗ T') ⊗ X ⟶ X ⊗ (T ⊗ T') :=
  (α_ T T' X).hom ≫ T ◁ b ≫ (α_ T X T').inv ≫ a ▷ T' ≫ (α_ X T T').hom

/-- Two objects crossed back by two strands may be crossed in either order. -/
theorem dblCrossBar_crossPairBar (a : T ⊗ X ⟶ X ⊗ T) (b : T ⊗ Y ⟶ Y ⊗ T)
    (a' : T' ⊗ X ⟶ X ⊗ T') (b' : T' ⊗ Y ⟶ Y ⊗ T') :
    dblCrossBar (crossPairBar a b) (crossPairBar a' b') =
      crossPairBar (dblCrossBar a a') (dblCrossBar b b') := by
  unfold dblCrossBar crossPairBar
  calc
    _ = 𝟙 _ ⊗≫ T ◁ a' ▷ Y ⊗≫ ((T ⊗ X) ◁ b' ≫ a ▷ (Y ⊗ T')) ⊗≫ X ◁ b ▷ T' ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A change of the two strands slides across two objects crossed one after the other. -/
theorem crossPair_slide {S : C} (σ : S ⟶ S) {a a' : X ⊗ S ⟶ S ⊗ X}
    {b b' : Y ⊗ S ⟶ S ⊗ Y} (ha : X ◁ σ ≫ a = a' ≫ σ ▷ X) (hb : Y ◁ σ ≫ b = b' ≫ σ ▷ Y) :
    (X ⊗ Y) ◁ σ ≫ crossPair a b = crossPair a' b' ≫ σ ▷ (X ⊗ Y) := by
  rw [whiskerLeft_crossPair, hb, ← crossPair_mid b' σ a, ha, crossPair_whiskerRight]

/-- A change of the two strands slides across two objects crossed back. -/
theorem crossPairBar_slide {S : C} (σ : S ⟶ S) {a a' : S ⊗ X ⟶ X ⊗ S}
    {b b' : S ⊗ Y ⟶ Y ⊗ S} (ha : σ ▷ X ≫ a = a' ≫ X ◁ σ) (hb : σ ▷ Y ≫ b = b' ≫ Y ◁ σ) :
    σ ▷ (X ⊗ Y) ≫ crossPairBar a b = crossPairBar a' b' ≫ (X ⊗ Y) ◁ σ := by
  simp only [crossPairBar, Category.assoc]
  calc
    _ = (α_ S X Y).inv ≫ (σ ▷ X ≫ a) ▷ Y ≫ (α_ X S Y).hom ≫ X ◁ b ≫ (α_ X Y S).inv := by
      simp [comp_whiskerRight]
    _ = (α_ S X Y).inv ≫ a' ▷ Y ≫ (α_ X S Y).hom ≫ X ◁ (σ ▷ Y ≫ b) ≫ (α_ X Y S).inv := by
      rw [ha]
      simp [comp_whiskerRight]
    _ = _ := by
      rw [hb]
      simp

variable [BraidedCategory C]

/-- The braiding of two lines slides over a braiding of the second with an object. -/
theorem braiding_slide_under (f : X ⊗ T ⟶ T ⊗ X) :
    X ◁ (β_ T T).hom ≫ dblCross (β_ X T).hom f =
      dblCross f (β_ X T).hom ≫ (β_ T T).hom ▷ X := by
  have h := braiding_naturality_left f T
  rw [braiding_tensor_left_hom, braiding_tensor_left_hom] at h
  simp only [dblCross, Category.assoc]
  rw [← cancel_epi (α_ X T T).hom]
  simp only [Category.assoc] at h
  rw [← cancel_mono (α_ T T X).hom]
  simp only [Category.assoc]
  simpa using h.symm

/-- The braiding of two lines slides under a braiding of the first with an object. -/
theorem braiding_slide_over (g : X ⊗ T ⟶ T ⊗ X) :
    X ◁ (β_ T T).hom ≫ dblCross g (β_ T X).inv =
      dblCross (β_ T X).inv g ≫ (β_ T T).hom ▷ X := by
  have h := braiding_naturality_right T g
  rw [braiding_tensor_right_hom, braiding_tensor_right_hom] at h
  simp only [Category.assoc] at h
  simp only [dblCross, Category.assoc]
  rw [← cancel_epi ((β_ T X).hom ▷ T ≫ (α_ X T T).hom)]
  simp only [Category.assoc]
  rw [← cancel_mono ((α_ T T X).hom ≫ T ◁ (β_ T X).hom)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp,
    Category.comp_id]
  rw [← cancel_epi (α_ T X T).inv, ← cancel_mono (α_ T X T).inv]
  simpa using h.symm

/-- The braiding of two lines slides over a braiding back of the second with an object. -/
theorem braiding_slideBar_under (f : T ⊗ X ⟶ X ⊗ T) :
    (β_ T T).hom ▷ X ≫ dblCrossBar (β_ X T).inv f =
      dblCrossBar f (β_ X T).inv ≫ X ◁ (β_ T T).hom := by
  have h := braiding_naturality_left f T
  rw [braiding_tensor_left_hom, braiding_tensor_left_hom] at h
  simp only [Category.assoc] at h
  simp only [dblCrossBar, Category.assoc]
  rw [← cancel_epi ((α_ T X T).hom ≫ T ◁ (β_ X T).hom ≫ (α_ T T X).inv)]
  rw [← cancel_mono ((α_ X T T).inv ≫ (β_ X T).hom ▷ T)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
    Category.comp_id]
  rw [← cancel_mono (α_ T X T).hom]
  simpa using h.symm

/-- The braiding of two lines slides under a braiding back of the first with an object. -/
theorem braiding_slideBar_over (g : T ⊗ X ⟶ X ⊗ T) :
    (β_ T T).hom ▷ X ≫ dblCrossBar g (β_ T X).hom =
      dblCrossBar (β_ T X).hom g ≫ X ◁ (β_ T T).hom := by
  have h := braiding_naturality_right T g
  rw [braiding_tensor_right_hom, braiding_tensor_right_hom] at h
  simp only [Category.assoc] at h
  simp only [dblCrossBar, Category.assoc]
  rw [← cancel_epi (α_ T T X).inv, ← cancel_mono (α_ X T T).inv]
  simpa using h.symm

omit [BraidedCategory C] in
/-- Two strands running round a morphism, as one strand of pairs. -/
theorem nested_eq {M : C} (w : T ⟶ T) (a b : M ⊗ T ⟶ T ⊗ M) (a' b' : T ⊗ M ⟶ M ⊗ T)
    (E : M ⟶ M) :
    (α_ M T T).inv ≫ ((M ◁ w ≫ a) ▷ T ≫
        ((α_ T M T).hom ≫ T ◁ (M ◁ w ≫ b ≫ T ◁ E ≫ b') ≫ (α_ T M T).inv) ≫ a' ▷ T) ≫
      (α_ M T T).hom =
    M ◁ (w ⊗ₘ w) ≫ dblCross a b ≫ (T ⊗ T) ◁ E ≫ dblCrossBar a' b' := by
  simp only [dblCross, dblCrossBar]
  calc
    _ = 𝟙 _ ⊗≫ M ◁ w ▷ T ⊗≫ (a ▷ T ≫ (T ⊗ M) ◁ w) ⊗≫ T ◁ b ⊗≫ (T ⊗ T) ◁ E ⊗≫
        T ◁ b' ⊗≫ a' ▷ T ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange, MonoidalCategory.tensorHom_def]; monoidal

end General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- **Two nested loops of one line** are exchanged when the braiding of the lines slides across
their crossings. -/
theorem loop_loop_comm {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {M T : C} (w : T ⟶ T)
    (a b : M ⊗ T ⟶ T ⊗ M) (a' b' : T ⊗ M ⟶ M ⊗ T)
    (hs : M ◁ (β_ T T).hom ≫ dblCross a b = dblCross b a ≫ (β_ T T).hom ▷ M)
    (hs' : (β_ T T).hom ▷ M ≫ dblCrossBar a' b' = dblCrossBar b' a' ≫ M ◁ (β_ T T).hom)
    (E : M ⟶ M) :
    loop θ (M ◁ w ≫ a ≫ T ◁ loop θ (M ◁ w ≫ b ≫ T ◁ E ≫ b') ≫ a') =
      loop θ (M ◁ w ≫ b ≫ T ◁ loop θ (M ◁ w ≫ a ≫ T ◁ E ≫ a') ≫ b') := by
  have key : ∀ (c d : M ⊗ T ⟶ T ⊗ M) (c' d' : T ⊗ M ⟶ M ⊗ T),
      loop θ (M ◁ w ≫ c ≫ T ◁ loop θ (M ◁ w ≫ d ≫ T ◁ E ≫ d') ≫ c') =
        ModifiedTrace.rightPartialTrace θ (T ⊗ T)
          (M ◁ (w ⊗ₘ w) ≫ dblCross c d ≫ (T ⊗ T) ◁ E ≫ dblCrossBar c' d') := by
    intro c d c' d'
    rw [ModifiedTrace.rightPartialTrace_tensor hθ.1, ← nested_eq]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← loop_whiskerLeft θ T, ← Category.assoc (M ◁ w) c, ← loop_comp_whiskerRight θ,
      ← loop_whiskerRight_comp θ]
    simp only [loop_eq_rightPartialTrace, ModifiedTrace.rightPartialTrace_eq, Category.assoc]
  rw [key, key]
  set σ : T ⊗ T ≅ T ⊗ T := β_ T T
  have hw : (w ⊗ₘ w) ≫ σ.hom = σ.hom ≫ (w ⊗ₘ w) := braiding_naturality w w
  have hE : σ.hom ▷ M ≫ (T ⊗ T) ◁ E = (T ⊗ T) ◁ E ≫ σ.hom ▷ M := (whisker_exchange _ _).symm
  conv_lhs => rw [← ModifiedTrace.rightPartialTrace_iso_conj θ σ]
  refine congrArg (ModifiedTrace.rightPartialTrace θ (T ⊗ T)) ?_
  simp only [← Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp, ← hw, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hs, reassoc_of% hE, reassoc_of% hs']
  simp [← MonoidalCategory.whiskerLeft_comp]

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- A gap at rest lets the braiding of the two layers slide. -/
theorem gapRestCross_slide :
    (D.T ⊗ (D.Tᘁ : C)) ◁ (β_ D.T D.T).hom ≫ dblCross (gapRestCross D 1) (gapRestCross D 0) =
      dblCross (gapRestCross D 0) (gapRestCross D 1) ≫
        (β_ D.T D.T).hom ▷ (D.T ⊗ (D.Tᘁ : C)) := by
  simp only [gapRestCross, Matrix.cons_val_zero, Matrix.cons_val_one, dblCross_crossPair]
  exact crossPair_slide _ (braiding_slide_under _) (braiding_slide_over _)

/-- A gap at rest lets the braiding of the two layers slide back. -/
theorem gapRestCrossBar_slide :
    (β_ D.T D.T).hom ▷ (D.T ⊗ (D.Tᘁ : C)) ≫
        dblCrossBar (gapRestCrossBar D 1) (gapRestCrossBar D 0) =
      dblCrossBar (gapRestCrossBar D 0) (gapRestCrossBar D 1) ≫
        (D.T ⊗ (D.Tᘁ : C)) ◁ (β_ D.T D.T).hom := by
  simp only [gapRestCrossBar, Matrix.cons_val_zero, Matrix.cons_val_one,
    dblCrossBar_crossPairBar]
  exact crossPairBar_slide _ (braiding_slideBar_under _) (braiding_slideBar_over _)

/-- A slot at rest lets the braiding of the two layers slide. -/
theorem slotRestCross_slide (S : C) :
    innerPipe D S ◁ (β_ D.T D.T).hom ≫ dblCross (slotRestCross D S 1) (slotRestCross D S 0) =
      dblCross (slotRestCross D S 0) (slotRestCross D S 1) ≫
        (β_ D.T D.T).hom ▷ innerPipe D S := by
  simp only [slotRestCross, Matrix.cons_val_zero, Matrix.cons_val_one, dblCross_crossPair]
  exact crossPair_slide _ (crossPair_slide _ (braiding_slide_over _) (braiding_slide_over _))
    (braiding_slide_under _)

/-- A slot at rest lets the braiding of the two layers slide back. -/
theorem slotRestCrossBar_slide (S : C) :
    (β_ D.T D.T).hom ▷ innerPipe D S ≫
        dblCrossBar (slotRestCrossBar D S 1) (slotRestCrossBar D S 0) =
      dblCrossBar (slotRestCrossBar D S 0) (slotRestCrossBar D S 1) ≫
        innerPipe D S ◁ (β_ D.T D.T).hom := by
  simp only [slotRestCrossBar, Matrix.cons_val_zero, Matrix.cons_val_one,
    dblCrossBar_crossPairBar]
  exact crossPairBar_slide _
    (crossPairBar_slide _ (braiding_slideBar_over _) (braiding_slideBar_over _))
    (braiding_slideBar_under _)

/-- **The braiding of the layers slides across a block at rest.** -/
theorem restCross_slide : ∀ {n : ℕ} (S : Fin n → C),
    restBlock D S ◁ (β_ D.T D.T).hom ≫ dblCross (restCross D S 1) (restCross D S 0) =
      dblCross (restCross D S 0) (restCross D S 1) ≫ (β_ D.T D.T).hom ▷ restBlock D S
  | 0, _ => gapRestCross_slide D
  | _ + 1, S => by
    simp only [restCross, restBlock]
    rw [dblCross_crossPair, dblCross_crossPair, dblCross_crossPair, dblCross_crossPair]
    exact crossPair_slide _ (gapRestCross_slide D)
      (crossPair_slide _ (slotRestCross_slide D (S 0)) (restCross_slide fun s => S s.succ))

/-- **The braiding of the layers slides back across a block at rest.** -/
theorem restCrossBar_slide : ∀ {n : ℕ} (S : Fin n → C),
    (β_ D.T D.T).hom ▷ restBlock D S ≫ dblCrossBar (restCrossBar D S 1) (restCrossBar D S 0) =
      dblCrossBar (restCrossBar D S 0) (restCrossBar D S 1) ≫ restBlock D S ◁ (β_ D.T D.T).hom
  | 0, _ => gapRestCrossBar_slide D
  | _ + 1, S => by
    simp only [restCrossBar, restBlock]
    rw [dblCrossBar_crossPairBar, dblCrossBar_crossPairBar, dblCrossBar_crossPairBar,
      dblCrossBar_crossPairBar]
    exact crossPairBar_slide _ (gapRestCrossBar_slide D)
      (crossPairBar_slide _ (slotRestCrossBar_slide D (S 0))
        (restCrossBar_slide fun s => S s.succ))

/-- **The loops of the two layers at rest commute.** -/
theorem restLoop_comm (hθ : TensorCat.IsRibbon θ) {n : ℕ} (S : Fin n → C)
    (E : restBlock D S ⟶ restBlock D S) :
    restLoop D S 1 (restLoop D S 0 E) = restLoop D S 0 (restLoop D S 1 E) :=
  loop_loop_comm hθ D.bubbleWeight _ _ _ _ (restCross_slide D S) (restCrossBar_slide D S) E

end FurtherProofs.Orbifold

end
