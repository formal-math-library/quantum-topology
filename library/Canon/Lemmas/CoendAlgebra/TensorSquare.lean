import Canon.CategoryTheory.Monoidal.Ribbon.Coend

/-!
# The tensor square of the coend of a rigid category

For a universal cowedge `c` of the bifunctor `(Y, X) ↦ X ⊗ ᘁY` of a rigid monoidal category,
with apex `F` and legs `i_X : X ⊗ ᘁX → F`:

* the tensor products `i_X ⊗ i_Y` are jointly epic on `F ⊗ F`
  (`DualCowedge.tensorHom_leg_hom_ext`), since tensoring with an object on either side is a left
  adjoint (`DualCowedge.whiskerRight_leg_hom_ext`, `DualCowedge.whiskerLeft_leg_hom_ext`);
* a family of maps out of `(X ⊗ ᘁX) ⊗ (Y ⊗ ᘁY)` that is dinatural in `X` and in `Y` descends to a
  map out of `F ⊗ F` (`DualCowedge.exists_tensorHom_leg_comp`);
* a natural family of endomorphisms of `(A ⊗ U) ⊗ (B ⊗ V)` descends to an endomorphism of
  `F ⊗ F` (`DualCowedge.exists_tensorHom_leg_comp_of_natural`);
* in a braided category, the double braiding of the two inner factors of `(A ⊗ U) ⊗ (B ⊗ V)` is
  an automorphism, natural in the four objects (`innerMonodromy`, `innerMonodromy_naturality`,
  `innerMonodromy_inv_naturality`).
-/

namespace CategoryTheory

open MonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Transpose

variable [RigidCategory C]

/-- The transpose along a left dual is natural in the source. -/
theorem comp_tensorLeftHomEquiv {W A B Z : C} (g : A ⟶ B) (t : W ⊗ B ⟶ Z) :
    g ≫ tensorLeftHomEquiv B (ᘁW) W Z t = tensorLeftHomEquiv A (ᘁW) W Z (W ◁ g ≫ t) := by
  apply (tensorLeftHomEquiv A (ᘁW) W Z).symm.injective
  rw [tensorLeftHomEquiv_symm_naturality, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The transpose along a right dual is natural in the source. -/
theorem comp_tensorRightHomEquiv {W A B Z : C} (g : A ⟶ B) (t : B ⊗ W ⟶ Z) :
    g ≫ tensorRightHomEquiv B W Wᘁ Z t = tensorRightHomEquiv A W Wᘁ Z (g ▷ W ≫ t) := by
  apply (tensorRightHomEquiv A W Wᘁ Z).symm.injective
  rw [tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end Transpose

namespace DualCowedge

variable [RigidCategory C] (c : Cowedge (leftDualBifunctor C))

/-- Tensoring on the right keeps the legs of a coend jointly epic: two maps out of `F ⊗ W` that
agree on every `i_X ⊗ W` are equal. -/
theorem whiskerRight_leg_hom_ext (hc : IsColimit c) {W Z : C} {f g : c.pt ⊗ W ⟶ Z}
    (h : ∀ X : C, c.π X ▷ W ≫ f = c.π X ▷ W ≫ g) : f = g := by
  refine (tensorRightHomEquiv c.pt W Wᘁ Z).injective ?_
  refine Cowedge.IsColimit.hom_ext hc fun (X : C) => ?_
  exact (comp_tensorRightHomEquiv (c.π X) f).trans
    ((congrArg _ (h X)).trans (comp_tensorRightHomEquiv (c.π X) g).symm)

/-- Tensoring on the left keeps the legs of a coend jointly epic: two maps out of `W ⊗ F` that
agree on every `W ⊗ i_X` are equal. -/
theorem whiskerLeft_leg_hom_ext (hc : IsColimit c) {W Z : C} {f g : W ⊗ c.pt ⟶ Z}
    (h : ∀ X : C, W ◁ c.π X ≫ f = W ◁ c.π X ≫ g) : f = g := by
  refine (tensorLeftHomEquiv c.pt (ᘁW) W Z).injective ?_
  refine Cowedge.IsColimit.hom_ext hc fun (X : C) => ?_
  exact (comp_tensorLeftHomEquiv (c.π X) f).trans
    ((congrArg _ (h X)).trans (comp_tensorLeftHomEquiv (c.π X) g).symm)

/-- The tensor products `i_X ⊗ i_Y` of the legs of a coend are jointly epic on `F ⊗ F`. -/
theorem tensorHom_leg_hom_ext (hc : IsColimit c) {Z : C} {f g : c.pt ⊗ c.pt ⟶ Z}
    (h : ∀ X Y : C, (c.π X ⊗ₘ c.π Y) ≫ f = (c.π X ⊗ₘ c.π Y) ≫ g) : f = g := by
  refine whiskerRight_leg_hom_ext c hc fun X => ?_
  refine whiskerLeft_leg_hom_ext c hc fun Y => ?_
  have := h X Y
  rw [tensorHom_def', Category.assoc, Category.assoc] at this
  exact this

/-- A family of maps `t X Y : (X ⊗ ᘁX) ⊗ (Y ⊗ ᘁY) → Z` that is dinatural in `X` and in `Y`
descends to the tensor square of a coend: there is `Ω : F ⊗ F → Z` with
`Ω (i_X ⊗ i_Y) = t X Y`. -/
theorem exists_tensorHom_leg_comp (hc : IsColimit c) {Z : C}
    (t : ∀ X Y : C, (X ⊗ ᘁX) ⊗ (Y ⊗ ᘁY) ⟶ Z)
    (h₁ : ∀ (X X' Y : C) (f : X ⟶ X'),
      (X ◁ ᘁf) ▷ (Y ⊗ ᘁY) ≫ t X Y = (f ▷ ᘁX') ▷ (Y ⊗ ᘁY) ≫ t X' Y)
    (h₂ : ∀ (X Y Y' : C) (f : Y ⟶ Y'),
      (X ⊗ ᘁX) ◁ (Y ◁ ᘁf) ≫ t X Y = (X ⊗ ᘁX) ◁ (f ▷ ᘁY') ≫ t X Y') :
    ∃ Ω : c.pt ⊗ c.pt ⟶ Z, ∀ X Y : C, (c.π X ⊗ₘ c.π Y) ≫ Ω = t X Y := by
  have hs : ∀ X : C, ∃ s : (X ⊗ ᘁX) ⊗ c.pt ⟶ Z,
      ∀ Y : C, (X ⊗ ᘁX) ◁ c.π Y ≫ s = t X Y := by
    intro X
    refine ⟨(tensorLeftHomEquiv c.pt (ᘁ(X ⊗ ᘁX)) (X ⊗ ᘁX) Z).symm
      (Cowedge.IsColimit.desc hc
        (fun (Y : C) => tensorLeftHomEquiv (Y ⊗ ᘁY) (ᘁ(X ⊗ ᘁX)) (X ⊗ ᘁX) Z (t X Y)) ?_),
      fun Y => ?_⟩
    · intro Y Y' f
      change Y ◁ (ᘁf) ≫ _ = f ▷ (ᘁY') ≫ _
      rw [comp_tensorLeftHomEquiv, comp_tensorLeftHomEquiv, h₂]
    · rw [← tensorLeftHomEquiv_symm_naturality]
      erw [Cowedge.IsColimit.π_desc]
      exact Equiv.symm_apply_apply _ _
  choose s hs using hs
  refine ⟨(tensorRightHomEquiv c.pt c.pt (c.pt)ᘁ Z).symm
    (Cowedge.IsColimit.desc hc
      (fun (X : C) => tensorRightHomEquiv (X ⊗ ᘁX) c.pt (c.pt)ᘁ Z (s X)) ?_), fun X Y => ?_⟩
  · intro X X' f
    change X ◁ (ᘁf) ≫ _ = f ▷ (ᘁX') ≫ _
    rw [comp_tensorRightHomEquiv, comp_tensorRightHomEquiv]
    congr 1
    refine whiskerLeft_leg_hom_ext c hc fun Y => ?_
    rw [whisker_exchange_assoc, whisker_exchange_assoc, hs, hs]
    exact h₁ _ _ _ _
  · rw [tensorHom_def', Category.assoc, ← tensorRightHomEquiv_symm_naturality]
    erw [Cowedge.IsColimit.π_desc, Equiv.symm_apply_apply]
    exact hs X Y

/-- A natural family of endomorphisms `T A U B V` of `(A ⊗ U) ⊗ (B ⊗ V)` descends to an
endomorphism `Ω` of the tensor square of a coend, with
`Ω (i_X ⊗ i_Y) = (i_X ⊗ i_Y) T X (ᘁX) Y (ᘁY)`. -/
theorem exists_tensorHom_leg_comp_of_natural (hc : IsColimit c)
    (T : ∀ A U B V : C, (A ⊗ U) ⊗ (B ⊗ V) ⟶ (A ⊗ U) ⊗ (B ⊗ V))
    (hT : ∀ {A A' U U' B B' V V' : C} (a : A ⟶ A') (u : U ⟶ U') (b : B ⟶ B') (v : V ⟶ V'),
      ((a ⊗ₘ u) ⊗ₘ (b ⊗ₘ v)) ≫ T A' U' B' V' = T A U B V ≫ ((a ⊗ₘ u) ⊗ₘ (b ⊗ₘ v))) :
    ∃ Ω : c.pt ⊗ c.pt ⟶ c.pt ⊗ c.pt, ∀ X Y : C,
      (c.π X ⊗ₘ c.π Y) ≫ Ω = T X (ᘁX) Y (ᘁY) ≫ (c.π X ⊗ₘ c.π Y) := by
  refine exists_tensorHom_leg_comp c hc (fun X Y => T X (ᘁX) Y (ᘁY) ≫ (c.π X ⊗ₘ c.π Y))
    ?_ ?_
  · intro X X' Y f
    have e1 : (X ◁ ᘁf) ▷ (Y ⊗ ᘁY) = ((𝟙 X ⊗ₘ ᘁf) ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 (ᘁY))) := by simp
    have e2 : (f ▷ ᘁX') ▷ (Y ⊗ ᘁY) = ((f ⊗ₘ 𝟙 (ᘁX')) ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 (ᘁY))) := by simp
    rw [e1, e2, ← Category.assoc, ← Category.assoc, hT, hT, Category.assoc, Category.assoc]
    congr 1
    erw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    congr 1
    simp only [id_tensorHom, tensorHom_id]
    exact c.condition f
  · intro X Y Y' f
    have e1 : (X ⊗ ᘁX) ◁ (Y ◁ ᘁf) = ((𝟙 X ⊗ₘ 𝟙 (ᘁX)) ⊗ₘ (𝟙 Y ⊗ₘ ᘁf)) := by simp
    have e2 : (X ⊗ ᘁX) ◁ (f ▷ ᘁY') = ((𝟙 X ⊗ₘ 𝟙 (ᘁX)) ⊗ₘ (f ⊗ₘ 𝟙 (ᘁY'))) := by simp
    rw [e1, e2, ← Category.assoc, ← Category.assoc, hT, hT, Category.assoc, Category.assoc]
    congr 1
    erw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    congr 1
    simp only [id_tensorHom, tensorHom_id]
    exact c.condition f

end DualCowedge

section Braided

variable [BraidedCategory C]

/-- The double braiding of the two inner factors of `(A ⊗ U) ⊗ (B ⊗ V)`, an automorphism:
`A ⊗ (c_{B,U} c_{U,B}) ⊗ V` up to the associators. -/
def innerMonodromy (A U B V : C) : (A ⊗ U) ⊗ (B ⊗ V) ≅ (A ⊗ U) ⊗ (B ⊗ V) :=
  α_ A U (B ⊗ V) ≪≫ whiskerLeftIso A ((α_ U B V).symm ≪≫
    whiskerRightIso (β_ U B ≪≫ β_ B U) V ≪≫ α_ U B V) ≪≫ (α_ A U (B ⊗ V)).symm

/-- The double braiding of the two inner factors of `(A ⊗ U) ⊗ (B ⊗ V)` is the monodromy of `U` and
`B` whiskered with `A` on the left and `V` on the right, conjugated by the associators. -/
theorem innerMonodromy_hom (A U B V : C) :
    (innerMonodromy A U B V).hom = (α_ A U (B ⊗ V)).hom ≫ A ◁ (α_ U B V).inv ≫
      A ◁ (((β_ U B).hom ≫ (β_ B U).hom) ▷ V) ≫ A ◁ (α_ U B V).hom ≫
        (α_ A U (B ⊗ V)).inv := by
  simp [innerMonodromy]

/-- The double braiding of the inner factors is natural in the four objects. -/
theorem innerMonodromy_naturality {A A' U U' B B' V V' : C} (a : A ⟶ A') (u : U ⟶ U')
    (b : B ⟶ B') (v : V ⟶ V') :
    ((a ⊗ₘ u) ⊗ₘ (b ⊗ₘ v)) ≫ (innerMonodromy A' U' B' V').hom =
      (innerMonodromy A U B V).hom ≫ ((a ⊗ₘ u) ⊗ₘ (b ⊗ₘ v)) := by
  have h1 : (u ⊗ₘ b) ≫ (β_ U' B').hom ≫ (β_ B' U').hom =
      ((β_ U B).hom ≫ (β_ B U).hom) ≫ (u ⊗ₘ b) := by
    rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality,
      Category.assoc]
  have h2 : (u ⊗ₘ (b ⊗ₘ v)) ≫ (α_ U' B' V').inv ≫ ((β_ U' B').hom ≫ (β_ B' U').hom) ▷ V' ≫
      (α_ U' B' V').hom = ((α_ U B V).inv ≫ ((β_ U B).hom ≫ (β_ B U).hom) ▷ V ≫
        (α_ U B V).hom) ≫ (u ⊗ₘ (b ⊗ₘ v)) := by
    rw [associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, h1,
      Category.comp_id, ← Category.id_comp v, ← tensorHom_comp_tensorHom_assoc,
      associator_naturality, tensorHom_id, Category.id_comp, Category.assoc, Category.assoc]
  simp only [innerMonodromy, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, h2,
    Category.comp_id, ← Category.id_comp a, ← tensorHom_comp_tensorHom_assoc,
    associator_inv_naturality, id_tensorHom, Category.id_comp]

/-- The inverse of the double braiding of the inner factors is natural in the four objects. -/
theorem innerMonodromy_inv_naturality {A A' U U' B B' V V' : C} (a : A ⟶ A') (u : U ⟶ U')
    (b : B ⟶ B') (v : V ⟶ V') :
    ((a ⊗ₘ u) ⊗ₘ (b ⊗ₘ v)) ≫ (innerMonodromy A' U' B' V').inv =
      (innerMonodromy A U B V).inv ≫ ((a ⊗ₘ u) ⊗ₘ (b ⊗ₘ v)) := by
  rw [Iso.comp_inv_eq, Category.assoc, innerMonodromy_naturality, Iso.inv_hom_id_assoc]

end Braided

end CategoryTheory
