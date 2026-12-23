/-
The monad of a monoidal adjunction is a Hopf monad, quasitriangular when the source of the right
adjoint is braided.
-/
import Canon.CategoryTheory.Monad.HopfMonad
import Canon.Lemmas.CategoryTheory.AdjunctionHopfMonad.Fusion
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The Hopf monad of a monoidal adjunction

Let `F ⊣ U` be a monoidal adjunction with `U : D ⥤ C` strong monoidal. Then `U F` with the
composite opmonoidal structure is a bimonad, a Hopf monad when `D` is rigid, and when `D` is
braided the family `R_{X,Y} = δ ∘ U(β) ∘ μ ∘ (η ⊗ η)` is an R-matrix.

* `CategoryTheory.Adjunction.toMonadOplaxMonoidal`, `isBimonad_toMonad`, `isHopfMonad_toMonad`.
* `CategoryTheory.Adjunction.braidingRMatrix`, `isRMatrix_braidingRMatrix`.
-/

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U) [F.OplaxMonoidal] [U.Monoidal]

/-- The opmonoidal structure of the monad of a monoidal adjunction. -/
@[instance_reducible]
def toMonadOplaxMonoidal : adj.toMonad.toFunctor.OplaxMonoidal :=
  inferInstanceAs (F ⋙ U).OplaxMonoidal

section Braiding

variable [BraidedCategory D]

omit [F.OplaxMonoidal] in
/-- The image of a braiding, read through the monoidal structure of a functor. -/
noncomputable def mapBraiding (U : D ⥤ C) [U.Monoidal] (A B : D) :
    U.obj A ⊗ U.obj B ⟶ U.obj B ⊗ U.obj A :=
  μ U A B ≫ U.map (β_ A B).hom ≫ δ U B A

omit [F.OplaxMonoidal] in
/-- The image of a braiding is natural. -/
theorem mapBraiding_natural {A A' B B' : D} (f : A ⟶ A') (g : B ⟶ B') :
    (U.map f ⊗ₘ U.map g) ≫ mapBraiding U A' B' =
      mapBraiding U A B ≫ (U.map g ⊗ₘ U.map f) := by
  rw [mapBraiding, mapBraiding, μ_natural_assoc, ← U.map_comp_assoc,
    BraidedCategory.braiding_naturality, U.map_comp_assoc, Category.assoc, Category.assoc,
    δ_natural]

omit [F.OplaxMonoidal] in
/-- The image of the hexagon for a tensor product on the left. -/
theorem mapBraiding_tensor_left (A B E : D) :
    μ U A B ▷ U.obj E ≫ mapBraiding U (A ⊗ B) E ≫ U.obj E ◁ δ U A B =
      (α_ _ _ _).hom ≫ U.obj A ◁ mapBraiding U B E ≫ (α_ _ _ _).inv ≫
        mapBraiding U A E ▷ U.obj B ≫ (α_ _ _ _).hom := by
  rw [mapBraiding, mapBraiding, mapBraiding, BraidedCategory.braiding_tensor_left_hom,
    Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_associator_inv]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, Functor.Monoidal.whiskerRight_μ_δ_assoc,
    Functor.Monoidal.whiskerLeft_μ_δ, Category.comp_id]

omit [F.OplaxMonoidal] in
/-- The image of the hexagon for a tensor product on the right. -/
theorem mapBraiding_tensor_right (A B E : D) :
    U.obj A ◁ μ U B E ≫ mapBraiding U A (B ⊗ E) ≫ δ U B E ▷ U.obj A =
      (α_ _ _ _).inv ≫ mapBraiding U A B ▷ U.obj E ≫ (α_ _ _ _).hom ≫
        U.obj B ◁ mapBraiding U A E ≫ (α_ _ _ _).inv := by
  rw [mapBraiding, mapBraiding, mapBraiding, BraidedCategory.braiding_tensor_right_hom,
    Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_associator]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, Functor.Monoidal.whiskerLeft_μ_δ_assoc,
    Functor.Monoidal.whiskerRight_μ_δ, Category.comp_id]

omit [BraidedCategory D] in
/-- Regrouping of three maps around two exchanges, tensor product on the left. -/
private theorem regroup_left {X X' Y Y' E E' : C} (a : X ⟶ X') (b : Y ⟶ Y') (c : E ⟶ E')
    (r : Y' ⊗ E' ⟶ E' ⊗ Y') (s : X' ⊗ E' ⟶ E' ⊗ X') :
    (a ⊗ₘ b) ▷ E ≫ (X' ⊗ Y') ◁ c ≫ (α_ _ _ _).hom ≫ X' ◁ r ≫ (α_ _ _ _).inv ≫ s ▷ Y' ≫
        (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ X ◁ ((b ⊗ₘ c) ≫ r) ≫ (α_ _ _ _).inv ≫ (a ▷ E' ≫ s) ▷ Y' ≫
        (α_ _ _ _).hom := by
  rw [comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc, ← associator_naturality_left_assoc]
  simp [tensorHom_def]

omit [BraidedCategory D] in
/-- Regrouping of three maps around two exchanges, tensor product on the right. -/
private theorem regroup_right {X X' Y Y' E E' : C} (a : X ⟶ X') (b : Y ⟶ Y') (c : E ⟶ E')
    (r : X' ⊗ Y' ⟶ Y' ⊗ X') (s : X' ⊗ E' ⟶ E' ⊗ X') :
    X ◁ (b ⊗ₘ c) ≫ a ▷ (Y' ⊗ E') ≫ (α_ _ _ _).inv ≫ r ▷ E' ≫ (α_ _ _ _).hom ≫ Y' ◁ s ≫
        (α_ _ _ _).inv =
      (α_ _ _ _).inv ≫ ((a ⊗ₘ b) ≫ r) ▷ E ≫ (α_ _ _ _).hom ≫ Y' ◁ (X' ◁ c ≫ s) ≫
        (α_ _ _ _).inv := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← associator_naturality_right_assoc,
    ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]
  simp [tensorHom_def']

/-- The family `X ⊗ Y ⟶ UFY ⊗ UFX` of a monoidal adjunction with braided target: the units
followed by the image of the braiding. -/
noncomputable def braidingRMatrix (X Y : C) :
    X ⊗ Y ⟶ U.obj (F.obj Y) ⊗ U.obj (F.obj X) :=
  (adj.unit.app X ⊗ₘ adj.unit.app Y) ≫ mapBraiding U (F.obj X) (F.obj Y)

omit [F.OplaxMonoidal] in
/-- The family followed by two counits is the image of the braiding. -/
theorem braidingRMatrix_counit (A B : D) :
    adj.braidingRMatrix (U.obj A) (U.obj B) ≫
        (U.map (adj.counit.app B) ⊗ₘ U.map (adj.counit.app A)) =
      mapBraiding U A B := by
  rw [braidingRMatrix, Category.assoc, ← mapBraiding_natural, tensorHom_comp_tensorHom_assoc,
    adj.right_triangle_components, adj.right_triangle_components, id_tensorHom_id,
    Category.id_comp]
  rfl

omit [F.OplaxMonoidal] in
/-- The family with one counit, on the second factor. -/
theorem braidingRMatrix_counit_right (X : C) (B : D) :
    adj.braidingRMatrix X (U.obj B) ≫ U.map (adj.counit.app B) ▷ U.obj (F.obj X) =
      adj.unit.app X ▷ U.obj B ≫ mapBraiding U (F.obj X) B := by
  rw [braidingRMatrix, Category.assoc, ← tensorHom_id, ← U.map_id (F.obj X),
    ← mapBraiding_natural, tensorHom_comp_tensorHom_assoc, adj.right_triangle_components,
    U.map_id]
  exact congrArg (fun t => t ≫ _)
    ((congrArg (fun t => t ⊗ₘ _) (Category.comp_id _)).trans (tensorHom_id _ _))

omit [F.OplaxMonoidal] in
/-- The family with one counit, on the first factor. -/
theorem braidingRMatrix_counit_left (A : D) (Y : C) :
    adj.braidingRMatrix (U.obj A) Y ≫ U.obj (F.obj Y) ◁ U.map (adj.counit.app A) =
      U.obj A ◁ adj.unit.app Y ≫ mapBraiding U A (F.obj Y) := by
  rw [braidingRMatrix, Category.assoc, ← id_tensorHom, ← U.map_id (F.obj Y),
    ← mapBraiding_natural, tensorHom_comp_tensorHom_assoc, adj.right_triangle_components,
    U.map_id]
  exact congrArg (fun t => t ≫ _)
    ((congrArg (fun t => _ ⊗ₘ t) (Category.comp_id _)).trans (id_tensorHom _ _))

end Braiding

variable [adj.IsMonoidal]

/-- The monad of a monoidal adjunction is a bimonad. -/
theorem isBimonad_toMonad :
    letI := adj.toMonadOplaxMonoidal
    adj.toMonad.IsBimonad := by
  let := adj.toMonadOplaxMonoidal
  refine ⟨fun X Y => ?_, ?_, fun X Y => ?_, ?_⟩
  · change adj.unit.app (X ⊗ Y) ≫ U.map (δ F X Y) ≫ δ U _ _ = _
    rw [adj.unit_app_tensor_comp_map_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
    rfl
  · change adj.unit.app (𝟙_ C) ≫ U.map (η F) ≫ η U = _
    rw [adj.unit_app_unit_comp_map_η_assoc, Functor.Monoidal.ε_η]
  · change U.map (adj.counit.app (F.obj (X ⊗ Y))) ≫ U.map (δ F X Y) ≫ δ U _ _ =
      U.map (F.map (U.map (δ F X Y) ≫ δ U _ _)) ≫
        (U.map (δ F (U.obj (F.obj X)) (U.obj (F.obj Y))) ≫ δ U _ _) ≫
          (U.map (adj.counit.app (F.obj X)) ⊗ₘ U.map (adj.counit.app (F.obj Y)))
    rw [Category.assoc, δ_natural, ← U.map_comp_assoc, ← U.map_comp_assoc, ← U.map_comp_assoc,
      Category.assoc, ← adj.map_μ_comp_counit_app_tensor, F.map_comp, Category.assoc,
      ← F.map_comp_assoc (δ U (F.obj X) (F.obj Y)), Functor.Monoidal.δ_μ, F.map_id,
      Category.id_comp]
    exact congrArg (fun t => U.map t ≫ δ U (F.obj X) (F.obj Y))
      (adj.counit_naturality (δ F X Y)).symm
  · change U.map (adj.counit.app (F.obj (𝟙_ C))) ≫ U.map (η F) ≫ η U =
      U.map (F.map (U.map (η F) ≫ η U)) ≫ U.map (η F) ≫ η U
    rw [← U.map_comp_assoc, ← U.map_comp_assoc, ← adj.map_ε_comp_counit_app_unit, F.map_comp,
      Category.assoc, ← F.map_comp_assoc (η U), Functor.Monoidal.η_ε, F.map_id, Category.id_comp,
      adj.map_ε_comp_counit_app_unit]
    exact congrArg (fun t => U.map t ≫ η U) (adj.counit_naturality (η F)).symm

/-- The monad of a monoidal adjunction out of a rigid category is a Hopf monad. -/
theorem isHopfMonad_toMonad [RightRigidCategory D] [LeftRigidCategory D] :
    letI := adj.toMonadOplaxMonoidal
    adj.toMonad.IsHopfMonad := by
  let := adj.toMonadOplaxMonoidal
  have := adj.isBimonad_toMonad
  refine { isIso_leftFusion := fun X Y => ?_, isIso_rightFusion := fun X Y => ?_ }
  · change IsIso ((U.map (δ F X (U.obj (F.obj Y))) ≫ δ U (F.obj X) (F.obj (U.obj (F.obj Y)))) ≫
      U.obj (F.obj X) ◁ U.map (adj.counit.app (F.obj Y)))
    have := adj.isIso_fusionLeft X (F.obj Y) ((F.obj Y)ᘁ : D)
    rw [Category.assoc, δ_natural_right, ← U.map_comp_assoc]
    infer_instance
  · change IsIso ((U.map (δ F (U.obj (F.obj X)) Y) ≫ δ U (F.obj (U.obj (F.obj X))) (F.obj Y)) ≫
      U.map (adj.counit.app (F.obj X)) ▷ U.obj (F.obj Y))
    have := adj.isIso_fusionRight (F.obj X) (ᘁ(F.obj X)) Y
    rw [Category.assoc, δ_natural_left, ← U.map_comp_assoc]
    infer_instance

/-- When the source of the right adjoint is braided, the images of the braidings give an R-matrix
of the monad. -/
theorem isRMatrix_braidingRMatrix [BraidedCategory D] [RightRigidCategory C] [RightRigidCategory D]
    [LeftRigidCategory D] :
    letI := adj.toMonadOplaxMonoidal
    letI := adj.isHopfMonad_toMonad
    adj.toMonad.IsRMatrix fun X Y => adj.braidingRMatrix X Y := by
  let := adj.toMonadOplaxMonoidal
  have := adj.isHopfMonad_toMonad
  have natural : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (f ⊗ₘ g) ≫ adj.braidingRMatrix X' Y' =
        adj.braidingRMatrix X Y ≫ (U.map (F.map g) ⊗ₘ U.map (F.map f)) := fun f g => by
    rw [braidingRMatrix, braidingRMatrix, Category.assoc, ← mapBraiding_natural,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, adj.unit_naturality,
      adj.unit_naturality]
  refine ⟨natural, fun X Y => ?_, fun X Y E => ?_, fun X Y E => ?_,
    fun X => ?_, fun X => ?_⟩
  · change U.map (F.map (adj.braidingRMatrix X Y)) ≫
        (U.map (δ F (U.obj (F.obj Y)) (U.obj (F.obj X))) ≫ δ U _ _) ≫
          (U.map (adj.counit.app (F.obj Y)) ⊗ₘ U.map (adj.counit.app (F.obj X))) =
      (U.map (δ F X Y) ≫ δ U _ _) ≫ adj.braidingRMatrix (U.obj (F.obj X)) (U.obj (F.obj Y)) ≫
        (U.map (adj.counit.app (F.obj Y)) ⊗ₘ U.map (adj.counit.app (F.obj X)))
    rw [braidingRMatrix_counit, Category.assoc, δ_natural, ← U.map_comp_assoc,
      ← U.map_comp_assoc, Category.assoc, ← adj.map_μ_comp_counit_app_tensor,
      ← F.map_comp_assoc, braidingRMatrix, mapBraiding, Category.assoc, Category.assoc,
      Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id, ← Category.assoc,
      ← adj.unit_app_tensor_comp_map_δ, Category.assoc, ← U.map_comp, Category.assoc,
      Functor.Monoidal.δ_μ_assoc, ← U.map_comp_assoc]
    refine congrArg (fun t => U.map t ≫ δ U (F.obj Y) (F.obj X)) ?_
    rw [F.map_comp, Category.assoc]
    erw [adj.counit_naturality, adj.left_triangle_components_assoc]
  · change adj.braidingRMatrix (X ⊗ Y) E ≫ U.obj (F.obj E) ◁ (U.map (δ F X Y) ≫ δ U _ _) =
      (α_ X Y E).hom ≫ X ◁ adj.braidingRMatrix Y E ≫ (α_ _ _ _).inv ≫
        adj.braidingRMatrix X (U.obj (F.obj E)) ▷ U.obj (F.obj Y) ≫
          (U.map (adj.counit.app (F.obj E)) ▷ U.obj (F.obj X)) ▷ U.obj (F.obj Y) ≫ (α_ _ _ _).hom
    rw [← comp_whiskerRight_assoc, braidingRMatrix_counit_right, braidingRMatrix,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, ← id_tensorHom (U.obj (F.obj E)) (U.map _),
      ← U.map_id (F.obj E), ← reassoc_of% (mapBraiding_natural (U := U) (δ F X Y) (𝟙 (F.obj E))),
      U.map_id, tensorHom_comp_tensorHom_assoc]
    erw [Category.comp_id]
    rw [adj.unit_app_tensor_comp_map_δ, tensorHom_def, comp_whiskerRight, Category.assoc,
      Category.assoc, ← whisker_exchange_assoc, mapBraiding_tensor_left]
    exact regroup_left (adj.unit.app X) (adj.unit.app Y) (adj.unit.app E) _ _
  · change adj.braidingRMatrix X (Y ⊗ E) ≫ (U.map (δ F Y E) ≫ δ U _ _) ▷ U.obj (F.obj X) =
      (α_ X Y E).inv ≫ adj.braidingRMatrix X Y ▷ E ≫ (α_ _ _ _).hom ≫
        U.obj (F.obj Y) ◁ adj.braidingRMatrix (U.obj (F.obj X)) E ≫
          U.obj (F.obj Y) ◁ U.obj (F.obj E) ◁ U.map (adj.counit.app (F.obj X)) ≫ (α_ _ _ _).inv
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, braidingRMatrix_counit_left, braidingRMatrix,
      comp_whiskerRight, Category.assoc, ← tensorHom_id (U.map _) (U.obj (F.obj X)),
      ← U.map_id (F.obj X), ← reassoc_of% (mapBraiding_natural (U := U) (𝟙 (F.obj X)) (δ F Y E)),
      U.map_id, tensorHom_comp_tensorHom_assoc]
    erw [Category.comp_id]
    rw [adj.unit_app_tensor_comp_map_δ, tensorHom_def', MonoidalCategory.whiskerLeft_comp,
      Category.assoc, Category.assoc, whisker_exchange_assoc, mapBraiding_tensor_right]
    exact regroup_right (adj.unit.app X) (adj.unit.app Y) (adj.unit.app E) _ _
  · change adj.braidingRMatrix (𝟙_ C) X ≫ U.obj (F.obj X) ◁ (U.map (η F) ≫ η U) ≫
      (ρ_ _).hom = (λ_ X).hom ≫ adj.unit.app X
    rw [braidingRMatrix, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
      ← id_tensorHom (U.obj (F.obj X)) (U.map _), ← U.map_id (F.obj X),
      ← reassoc_of% (mapBraiding_natural (U := U) (η F) (𝟙 (F.obj X))), U.map_id,
      tensorHom_comp_tensorHom_assoc]
    erw [Category.comp_id]
    rw [adj.unit_app_unit_comp_map_η, mapBraiding, braiding_tensorUnit_left]
    simp [tensorHom_def']
    simp only [← Functor.map_comp, left_unitality_hom_assoc, right_unitality_hom, Iso.inv_hom_id,
      Category.comp_id]
    exact adj.unit_naturality _
  · change adj.braidingRMatrix X (𝟙_ C) ≫ (U.map (η F) ≫ η U) ▷ U.obj (F.obj X) ≫
      (λ_ _).hom = (ρ_ X).hom ≫ adj.unit.app X
    rw [braidingRMatrix, comp_whiskerRight, Category.assoc, Category.assoc,
      ← tensorHom_id (U.map _) (U.obj (F.obj X)), ← U.map_id (F.obj X),
      ← reassoc_of% (mapBraiding_natural (U := U) (𝟙 (F.obj X)) (η F)), U.map_id,
      tensorHom_comp_tensorHom_assoc]
    erw [Category.comp_id]
    rw [adj.unit_app_unit_comp_map_η, mapBraiding, braiding_tensorUnit_right]
    simp [tensorHom_def]
    simp only [← Functor.map_comp, left_unitality_hom, right_unitality_hom_assoc, Iso.inv_hom_id,
      Category.comp_id]
    exact adj.unit_naturality _

end CategoryTheory.Adjunction
