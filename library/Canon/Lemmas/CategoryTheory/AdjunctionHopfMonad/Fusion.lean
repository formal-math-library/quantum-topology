/-
The fusion morphisms of a monoidal adjunction.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual

/-!
# Fusion morphisms of a monoidal adjunction

Let `F ⊣ U` be a monoidal adjunction with `U` strong monoidal. If `B` has a right dual in the
source of `U`, the morphism `F(X ⊗ UB) ⟶ FX ⊗ B` built from the comultiplication of `F` and the
counit is invertible, and symmetrically on the other side: both sides corepresent the same
functor, by the duality and the adjunction.

* `CategoryTheory.Adjunction.isIso_fusionLeft`, `CategoryTheory.Adjunction.isIso_fusionRight`.
-/

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U) [F.OplaxMonoidal] [U.Monoidal] [adj.IsMonoidal]

omit [F.OplaxMonoidal] in
/-- Transposing along the image of a right dual commutes with a monoidal functor. -/
theorem tensorRightHomEquiv_map (A B B' Z : D) [ExactPairing B B'] (h : A ⊗ B ⟶ Z) :
    let := Functor.Monoidal.mapExactPairing U B B'
    tensorRightHomEquiv (U.obj A) (U.obj B) (U.obj B') (U.obj Z) (μ U A B ≫ U.map h) =
      U.map (tensorRightHomEquiv A B B' Z h) ≫ δ U Z B' := by
  let := Functor.Monoidal.mapExactPairing U B B'
  dsimp only [tensorRightHomEquiv, Equiv.coe_fn_mk]
  simp only [Functor.map_comp, Functor.Monoidal.map_rightUnitor_inv,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_whiskerRight, Category.assoc]
  rw [show η_ (U.obj B) (U.obj B') = ε U ≫ U.map (η_ B B') ≫ δ U B B' from rfl]
  simp

omit [F.OplaxMonoidal] in
/-- Transposing along the image of a left dual commutes with a monoidal functor. -/
theorem tensorLeftHomEquiv_map (A B B' Z : D) [ExactPairing B' B] (h : B ⊗ A ⟶ Z) :
    let := Functor.Monoidal.mapExactPairing U B' B
    tensorLeftHomEquiv (U.obj A) (U.obj B') (U.obj B) (U.obj Z) (μ U B A ≫ U.map h) =
      U.map (tensorLeftHomEquiv A B' B Z h) ≫ δ U B' Z := by
  let := Functor.Monoidal.mapExactPairing U B' B
  dsimp only [tensorLeftHomEquiv, Equiv.coe_fn_mk]
  simp only [Functor.map_comp, Functor.Monoidal.map_leftUnitor_inv,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_whiskerRight, Category.assoc]
  rw [show η_ (U.obj B') (U.obj B) = ε U ≫ U.map (η_ B' B) ≫ δ U B' B from rfl]
  simp

/-- The adjoint of the left fusion morphism followed by a morphism. -/
theorem homEquiv_fusionLeft (X : C) (B Z : D) (h : F.obj X ⊗ B ⟶ Z) :
    adj.homEquiv (X ⊗ U.obj B) Z (δ F X (U.obj B) ≫ F.obj X ◁ adj.counit.app B ≫ h) =
      adj.unit.app X ▷ U.obj B ≫ μ U (F.obj X) B ≫ U.map h := by
  rw [adj.homEquiv_unit, Functor.map_comp, Functor.map_comp,
    adj.unit_app_tensor_comp_map_δ_assoc, tensorHom_def, Category.assoc, ← μ_natural_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, adj.right_triangle_components,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rfl

/-- The adjoint of the right fusion morphism followed by a morphism. -/
theorem homEquiv_fusionRight (B : D) (Y : C) (Z : D) (h : B ⊗ F.obj Y ⟶ Z) :
    adj.homEquiv (U.obj B ⊗ Y) Z (δ F (U.obj B) Y ≫ adj.counit.app B ▷ F.obj Y ≫ h) =
      U.obj B ◁ adj.unit.app Y ≫ μ U B (F.obj Y) ≫ U.map h := by
  rw [adj.homEquiv_unit, Functor.map_comp, Functor.map_comp,
    adj.unit_app_tensor_comp_map_δ_assoc, tensorHom_def', Category.assoc, ← μ_natural_left_assoc,
    ← comp_whiskerRight_assoc, adj.right_triangle_components, id_whiskerRight, Category.id_comp]
  rfl

omit [MonoidalCategory D] in
/-- A morphism is invertible if composition with it is bijective on all morphisms out of its
target. -/
theorem isIso_of_comp_bijective {P Q : D} (f : P ⟶ Q)
    (hf : ∀ Z, Function.Bijective fun h : Q ⟶ Z => f ≫ h) : IsIso f := by
  obtain ⟨g, hg⟩ := (hf P).2 (𝟙 P)
  refine ⟨g, hg, (hf Q).1 ?_⟩
  change f ≫ g ≫ f = f ≫ 𝟙 Q
  rw [← Category.assoc, show f ≫ g = 𝟙 P from hg, Category.id_comp, Category.comp_id]

/-- The left fusion morphism of a monoidal adjunction at an object with a right dual is
invertible. -/
theorem isIso_fusionLeft (X : C) (B B' : D) [ExactPairing B B'] :
    IsIso (δ F X (U.obj B) ≫ F.obj X ◁ adj.counit.app B) := by
  let := Functor.Monoidal.mapExactPairing U B B'
  refine isIso_of_comp_bijective _ fun Z => ?_
  let e : (F.obj X ⊗ B ⟶ Z) ≃ (F.obj (X ⊗ U.obj B) ⟶ Z) :=
    (tensorRightHomEquiv (F.obj X) B B' Z).trans <| (adj.homEquiv X (Z ⊗ B')).trans <|
      (Functor.Monoidal.μIso U Z B').homToEquiv.symm.trans <|
        (tensorRightHomEquiv X (U.obj B) (U.obj B') (U.obj Z)).symm.trans
          (adj.homEquiv (X ⊗ U.obj B) Z).symm
  have he : ∀ h : F.obj X ⊗ B ⟶ Z,
      (δ F X (U.obj B) ≫ F.obj X ◁ adj.counit.app B) ≫ h = e h := by
    intro h
    apply (adj.homEquiv (X ⊗ U.obj B) Z).injective
    simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply, Category.assoc,
      Iso.homToEquiv, Equiv.coe_fn_symm_mk, Functor.Monoidal.μIso_inv]
    rw [adj.homEquiv_fusionLeft, adj.homEquiv_unit, Category.assoc, ← tensorRightHomEquiv_map,
      tensorRightHomEquiv_symm_naturality]
    erw [Equiv.symm_apply_apply]
  exact (congrArg Function.Bijective (funext he)).mpr e.bijective

/-- The right fusion morphism of a monoidal adjunction at an object with a left dual is
invertible. -/
theorem isIso_fusionRight (B B' : D) [ExactPairing B' B] (Y : C) :
    IsIso (δ F (U.obj B) Y ≫ adj.counit.app B ▷ F.obj Y) := by
  let := Functor.Monoidal.mapExactPairing U B' B
  refine isIso_of_comp_bijective _ fun Z => ?_
  let e : (B ⊗ F.obj Y ⟶ Z) ≃ (F.obj (U.obj B ⊗ Y) ⟶ Z) :=
    (tensorLeftHomEquiv (F.obj Y) B' B Z).trans <| (adj.homEquiv Y (B' ⊗ Z)).trans <|
      (Functor.Monoidal.μIso U B' Z).homToEquiv.symm.trans <|
        (tensorLeftHomEquiv Y (U.obj B') (U.obj B) (U.obj Z)).symm.trans
          (adj.homEquiv (U.obj B ⊗ Y) Z).symm
  have he : ∀ h : B ⊗ F.obj Y ⟶ Z,
      (δ F (U.obj B) Y ≫ adj.counit.app B ▷ F.obj Y) ≫ h = e h := by
    intro h
    apply (adj.homEquiv (U.obj B ⊗ Y) Z).injective
    simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply, Category.assoc,
      Iso.homToEquiv, Equiv.coe_fn_symm_mk, Functor.Monoidal.μIso_inv]
    rw [adj.homEquiv_fusionRight, adj.homEquiv_unit, Category.assoc, ← tensorLeftHomEquiv_map,
      tensorLeftHomEquiv_symm_naturality]
    erw [Equiv.symm_apply_apply]
  exact (congrArg Function.Bijective (funext he)).mpr e.bijective

end CategoryTheory.Adjunction
