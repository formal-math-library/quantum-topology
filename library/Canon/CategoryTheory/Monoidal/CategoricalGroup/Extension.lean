import Canon.CategoryTheory.Monoidal.Fusion.CrossedBraided.Equivalence
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Canon.AlgebraicTopology.EilenbergMacLane.KG1

universe w v u v₂ u₂

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

structure CentralStructure (P : ObjectProperty C) [P.IsMonoidal] where
  halfBraiding {X : C} (hX : P X) : HalfBraiding X
  naturality {X X' : C} (hX : P X) (hX' : P X') (f : X ⟶ X') (U : C) :
    f ▷ U ≫ ((halfBraiding hX').β U).hom = ((halfBraiding hX).β U).hom ≫ U ◁ f
  unit (U : C) : ((halfBraiding (P.prop_unit)).β U).hom = (λ_ U).hom ≫ (ρ_ U).inv
  tensor {X X' : C} (hX : P X) (hX' : P X') (U : C) :
    ((halfBraiding (ObjectProperty.prop_tensor hX hX')).β U).hom =
      (α_ X X' U).hom ≫ X ◁ ((halfBraiding hX').β U).hom ≫ (α_ X U X').inv ≫
        ((halfBraiding hX).β U).hom ▷ X' ≫ (α_ U X X').hom

def CentralStructure.braiding {P : ObjectProperty C} [P.IsMonoidal] (S : CentralStructure P)
    {X : C} (hX : P X) (Y : C) : Y ⊗ X ≅ X ⊗ Y :=
  ((S.halfBraiding hX).β Y).symm

@[simps]
def CentralStructure.lift {P : ObjectProperty C} [P.IsMonoidal] (S : CentralStructure P) :
    P.FullSubcategory ⥤ Center C where
  obj X := ⟨X.obj, S.halfBraiding X.property⟩
  map f := ⟨f.hom, S.naturality _ _ f.hom⟩

variable (C) in
structure CentralSubcategory where
  prop : ObjectProperty C
  [isMonoidal : prop.IsMonoidal]
  central : CentralStructure prop

abbrev MonoidalAutGroupoid.natTrans {F F' : MonoidalAutGroupoid C} (φ : F ⟶ F') :
    F.of.obj.toFunctor ⟶ F'.of.obj.toFunctor :=
  φ.iso.hom.hom.hom

def MonoidalAutGroupoid.natIso {F F' : MonoidalAutGroupoid C} (φ : F ⟶ F') :
    F.of.obj.toFunctor ≅ F'.of.obj.toFunctor where
  hom := φ.iso.hom.hom.hom
  inv := φ.iso.inv.hom.hom
  hom_inv_id := congrArg (fun t => t.hom.hom) φ.iso.hom_inv_id
  inv_hom_id := congrArg (fun t => t.hom.hom) φ.iso.inv_hom_id

variable {G : Type w} [Group G]

abbrev _root_.CategoryTheory.MonoidalCategoryAction.act (a : MonoidalCategoryAction G C) (g : G) :
    LaxMonoidalFunctor C C :=
  (a.functor.obj ⟨g⟩).of.obj

open MonoidalAutGroupoid in
variable (G) in
structure BraidedAction (B : Type u₂) [Category.{v₂} B] [MonoidalCategory B] [BraidedCategory B]
    extends MonoidalCategoryAction G B where
  braided (g : G) (X Y : B) : μ (toMonoidalCategoryAction.act g).toFunctor X Y ≫
      (toMonoidalCategoryAction.act g).map (β_ X Y).hom =
    (β_ _ _).hom ≫ μ (toMonoidalCategoryAction.act g).toFunctor Y X

open MonoidalAutGroupoid in
structure GroupExtension [IsCategoricalGroup C] (d : GradingFunctor G C)
    [BraidedCategory (d.component 1).FullSubcategory]
    (a : BraidedAction G (d.component 1).FullSubcategory) where
  faithful : d.IsFaithful
  braiding (X : C) (Y : (d.component 1).FullSubcategory) :
    X ⊗ Y.obj ≅ ((a.act (d.obj X).as).obj Y).obj ⊗ X
  naturality_left {X X' : C} (f : X ⟶ X') (Y : (d.component 1).FullSubcategory) :
    f ▷ Y.obj ≫ (braiding X' Y).hom =
      (braiding X Y).hom ≫ (((natTrans (a.functor.map (d.map f))).app Y).hom ⊗ₘ f)
  naturality_right (X : C) {Y Y' : (d.component 1).FullSubcategory} (g : Y ⟶ Y') :
    X ◁ g.hom ≫ (braiding X Y').hom = (braiding X Y).hom ≫ ((a.act _).map g).hom ▷ X
  hexagon_right (X : C) (Y Z : (d.component 1).FullSubcategory) :
    (braiding X (Y ⊗ Z)).hom = (α_ X Y.obj Z.obj).inv ≫ (braiding X Y).hom ▷ Z.obj ≫
      (α_ _ X Z.obj).hom ≫ _ ◁ (braiding X Z).hom ≫ (α_ _ _ X).inv ≫
        (μ (a.act (d.obj X).as).toFunctor Y Z).hom ▷ X
  hexagon_left (X X' : C) (Y : (d.component 1).FullSubcategory) :
    (braiding (X ⊗ X') Y).hom = (α_ X X' Y.obj).hom ≫ X ◁ (braiding X' Y).hom ≫
      (α_ X _ X').inv ≫ (braiding X _).hom ▷ X' ≫ (α_ _ X X').hom ≫
        ((natTrans (μ a.functor (d.obj X) (d.obj X') ≫
          a.functor.map (μ d.toFunctor X X'))).app Y).hom ▷ (X ⊗ X')
  restrict (X Y : (d.component 1).FullSubcategory) : (braiding X.obj Y).hom = (β_ X Y).hom.hom ≫
    ((natTrans (ε a.functor ≫ a.functor.map (Discrete.eqToHom X.property.symm))).app Y).hom ▷ X.obj

variable (G) in
def BraidedAction.trivial (B : Type u₂) [Category.{v₂} B] [MonoidalCategory B] [BraidedCategory B] :
    BraidedAction G B where
  functor := (Functor.const (Discrete G)).obj (𝟙_ (MonoidalAutGroupoid B))
  monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ (MonoidalAutGroupoid B))
      μIso_hom_natural_left := fun _ _ => by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, whiskerRight_id,
          Category.id_comp, Iso.hom_inv_id, Category.comp_id]
      μIso_hom_natural_right := fun _ _ => by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, whiskerLeft_id,
          Category.id_comp, Category.comp_id]
      associativity := fun _ _ _ => by
        simp only [Functor.const_obj_obj, unitors_equal, whiskerRight_id, Iso.hom_inv_id,
          Category.comp_id, Discrete.monoidal_associator, eqToIso.hom, Functor.const_obj_map,
          whiskerLeft_rightUnitor, Category.assoc, Iso.hom_inv_id_assoc]
      left_unitality := fun _ => by
        simp only [Functor.const_obj_obj, Iso.refl_hom, whiskerRight_id, Category.id_comp,
          Iso.hom_inv_id, Discrete.monoidal_leftUnitor, eqToIso.hom, Functor.const_obj_map,
          Category.comp_id]
      right_unitality := fun _ => by
        simp only [Functor.const_obj_obj, Iso.refl_hom, whiskerLeft_id, unitors_equal,
          Discrete.monoidal_rightUnitor, eqToIso.hom, Functor.const_obj_map, Category.comp_id,
          Category.id_comp] }
  braided _ X Y := by
    change μ (𝟭 B) X Y ≫ (β_ X Y).hom = (β_ X Y).hom ≫ μ (𝟭 B) Y X
    simp only [Functor.id_obj, id_μ, Category.id_comp, Category.comp_id]

abbrev CentralExtension [IsCategoricalGroup C] (d : GradingFunctor G C)
    [BraidedCategory (d.component 1).FullSubcategory] : Type _ :=
  GroupExtension d (BraidedAction.trivial G (d.component 1).FullSubcategory)

section Transport

variable {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M]

@[instance_reducible]
def mapExactPairing (F : C ⥤ M) [F.Monoidal] (X X' : C) [ExactPairing X X'] :
    ExactPairing (F.obj X) (F.obj X') where
  coevaluation' := ε F ≫ F.map (η_ X X') ≫ δ F X X'
  evaluation' := μ F X' X ≫ F.map (ε_ X X') ≫ η F
  coevaluation_evaluation' := by
    rw [← cancel_epi (ρ_ (F.obj X')).inv, ← cancel_mono (λ_ (F.obj X')).hom]
    calc _ = F.map ((ρ_ X').inv ≫ (X' ◁ η_ X X' ≫ (α_ X' X X').inv ≫ ε_ X X' ▷ X') ≫
          (λ_ X').hom) := by
          simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
            Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator_inv,
            Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_rightUnitor_inv,
            Category.assoc, Functor.Monoidal.μ_δ_assoc, whiskerLeft_comp, comp_whiskerRight]
      _ = _ := by
        rw [ExactPairing.coevaluation_evaluation]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_id,
          Functor.OplaxMonoidal.right_unitality, Functor.LaxMonoidal.right_unitality,
          Functor.OplaxMonoidal.left_unitality, Functor.Monoidal.whiskerLeft_η_ε_assoc,
          Functor.Monoidal.δ_μ_assoc, Iso.map_inv_hom_id_assoc, Functor.LaxMonoidal.left_unitality,
          Functor.Monoidal.whiskerRight_η_ε_assoc, Iso.map_inv_hom_id]
  evaluation_coevaluation' := by
    rw [← cancel_epi (λ_ (F.obj X)).inv, ← cancel_mono (ρ_ (F.obj X)).hom]
    calc _ = F.map ((λ_ X).inv ≫ (η_ X X' ▷ X ≫ (α_ X X' X).hom ≫ X ◁ ε_ X X') ≫
          (ρ_ X).hom) := by
          simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
            Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
            Functor.Monoidal.map_leftUnitor_inv, Functor.Monoidal.map_rightUnitor,
            Category.assoc, Functor.Monoidal.μ_δ_assoc, whiskerLeft_comp, comp_whiskerRight]
      _ = _ := by
        rw [ExactPairing.evaluation_coevaluation]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_id,
          Functor.OplaxMonoidal.left_unitality, Functor.LaxMonoidal.left_unitality,
          Functor.OplaxMonoidal.right_unitality, Functor.Monoidal.whiskerRight_η_ε_assoc,
          Functor.Monoidal.δ_μ_assoc, Iso.map_inv_hom_id_assoc, Functor.LaxMonoidal.right_unitality,
          Functor.Monoidal.whiskerLeft_η_ε_assoc, Iso.map_inv_hom_id]

@[simps!]
def adjointConjugationCompIso (F : C ⥤ M) [F.Monoidal] (X X' : C) :
    adjointConjugation X X' ⋙ F ≅ F ⋙ adjointConjugation (F.obj X) (F.obj X') :=
  NatIso.ofComponents (fun Y => (Functor.Monoidal.μIso F X (Y ⊗ X')).symm ≪≫
    whiskerLeftIso (F.obj X) (Functor.Monoidal.μIso F Y X').symm) fun f => by
      simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom,
        Iso.symm_hom, Functor.Monoidal.μIso_inv, whiskerLeftIso_hom, Category.assoc]
      rw [← δ_natural_right_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, ← δ_natural_left]

instance {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (P : ObjectProperty C)
    [P.IsMonoidal] (G : D ⥤ C) [G.Monoidal] (hG : ∀ Y, P (G.obj Y)) : (P.lift G hG).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := P.fullyFaithfulι.preimageIso (Functor.Monoidal.εIso G)
      μIso := fun X Y => P.fullyFaithfulι.preimageIso (Functor.Monoidal.μIso G X Y)
      μIso_hom_natural_left := fun f X' => P.ι.map_injective (μ_natural_left G f X')
      μIso_hom_natural_right := fun X' f => P.ι.map_injective (μ_natural_right G X' f)
      associativity := fun X Y Z => P.ι.map_injective (associativity G X Y Z)
      left_unitality := fun X => P.ι.map_injective (left_unitality G X)
      right_unitality := fun X => P.ι.map_injective (right_unitality G X) }

section DefinitionObligationsTransport

private instance {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (P : ObjectProperty C)
    [P.IsMonoidal] (G : D ⥤ C) [G.Monoidal] (hG : ∀ Y, P (G.obj Y)) :
    NatTrans.IsMonoidal (P.liftCompιIso G hG).hom where
  unit := by
    rw [Functor.LaxMonoidal.comp_ε]
    exact (Category.comp_id _).trans (Category.id_comp _)
  tensor X Y := by
    rw [Functor.LaxMonoidal.comp_μ]
    dsimp [ObjectProperty.liftCompιIso]
    simp only [Category.comp_id, Category.id_comp, id_tensorHom_id]
    rfl

end DefinitionObligationsTransport

end Transport

namespace GradingFunctor

variable (d : GradingFunctor G C) {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M]

def restrictTrivial (F : MonoidalFunctor C M) : MonoidalFunctor (d.component 1).FullSubcategory M :=
  { toFunctor := (d.component 1).ι ⋙ F.toFunctor }

abbrev TrivialComponentTrivialization (F : MonoidalFunctor C M) : Type _ :=
  MonoidalFunctor.Trivialization (d.restrictTrivial F)

def IsInvariantTrivialization {F : MonoidalFunctor C M} (α : d.TrivialComponentTrivialization F) :
    Prop :=
  ∀ (c : C) {X Y : C} (hX : d.component 1 X) (hY : d.component 1 Y) (e : c ⊗ X ≅ Y ⊗ c),
    F.obj c ◁ α.hom.hom.app ⟨X, hX⟩ ≫ (ρ_ (F.obj c)).hom = μ F.toFunctor c X ≫ F.map e.hom ≫
      δ F.toFunctor Y c ≫ α.hom.hom.app ⟨Y, hY⟩ ▷ F.obj c ≫ (λ_ (F.obj c)).hom

section Action

variable [IsGroupoid C] [RightRigidCategory C]

omit [RightRigidCategory C] in
noncomputable def conjugationCounit (X X' X'' : C) [ExactPairing X X'] [ExactPairing X' X'']
    (Y : C) :
    X ⊗ ((X' ⊗ (Y ⊗ X'')) ⊗ X') ⟶ Y :=
  𝟙 _ ⊗≫ inv (η_ X X') ▷ (Y ⊗ (X'' ⊗ X')) ⊗≫ Y ◁ ε_ X' X'' ⊗≫ 𝟙 _

omit [RightRigidCategory C] in
noncomputable def conjugationUnit (X X' X'' : C) [ExactPairing X X'] [ExactPairing X' X''] (Y : C) :
    Y ⟶ X' ⊗ ((X ⊗ (Y ⊗ X')) ⊗ X'') :=
  𝟙 _ ⊗≫ inv (ε_ X X') ▷ Y ⊗≫ (X' ⊗ X ⊗ Y) ◁ η_ X' X'' ⊗≫ 𝟙 _

end Action

section DefinitionObligations

private theorem adjointConjugation_ε_eq (X X' : C) [ExactPairing X X'] :
    ε (adjointConjugation X X') = η_ X X' ≫ X ◁ (λ_ X').inv := by
  change (η_ X X' ⊗≫ 𝟙 (X ⊗ 𝟙_ C ⊗ X')) = _
  monoidal

private theorem adjointConjugation_μ_eq (X X' Y Z : C) [ExactPairing X X'] :
    μ (adjointConjugation X X') Y Z = (α_ X (Y ⊗ X') (X ⊗ (Z ⊗ X'))).hom ≫
      X ◁ (α_ Y X' (X ⊗ (Z ⊗ X'))).hom ≫ X ◁ Y ◁ (α_ X' X (Z ⊗ X')).inv ≫
      X ◁ Y ◁ (ε_ X X' ▷ (Z ⊗ X')) ≫ X ◁ Y ◁ (λ_ (Z ⊗ X')).hom ≫ X ◁ (α_ Y Z X').inv := by
  change (𝟙 _ ⊗≫ X ◁ Y ◁ ε_ X X' ▷ (Z ⊗ X') ⊗≫ 𝟙 _) = _
  monoidal

private theorem adjointConjugationCompIso_isMonoidal (F : C ⥤ M) [F.Monoidal] (X X' : C)
    [ExactPairing X X'] :
    letI := mapExactPairing F X X'
    NatTrans.IsMonoidal (adjointConjugationCompIso F X X').hom := by
  let := mapExactPairing F X X'
  have hη : η_ (F.obj X) (F.obj X') = ε F ≫ F.map (η_ X X') ≫ δ F X X' := rfl
  have hε : ε_ (F.obj X) (F.obj X') = μ F X' X ≫ F.map (ε_ X X') ≫ η F := rfl
  constructor
  · rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, adjointConjugation_ε_eq,
      adjointConjugation_ε_eq, hη]
    simp only [adjointConjugationCompIso_hom_app, Functor.map_comp,
      Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_leftUnitor_inv, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ, whiskerLeft_comp,
      Functor.comp_obj, Category.comp_id]
  · intro Y Z
    have hμδ : ∀ (A B : C) (T T' : M) {V : M} (h : T ⊗ T' ⊗ (F.obj A ⊗ F.obj B) ⟶ V),
        T ◁ T' ◁ μ F A B ≫ T ◁ T' ◁ δ F A B ≫ h = h := fun A B T T' V h => by
      rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Functor.Monoidal.μ_δ, whiskerLeft_id,
        whiskerLeft_id, Category.id_comp]
    have hx : ∀ (T T' : M) {A B D W W' V : M} (e₁ : A ⟶ B) (e₂ : B ⟶ D) (e₃ : D ⟶ 𝟙_ M)
        (g : W ⟶ W') (h : T ⊗ T' ⊗ W' ⟶ V),
        T ◁ T' ◁ e₁ ▷ W ≫ T ◁ T' ◁ e₂ ▷ W ≫ T ◁ T' ◁ e₃ ▷ W ≫ T ◁ T' ◁ (λ_ W).hom ≫
          T ◁ T' ◁ g ≫ h = T ◁ T' ◁ A ◁ g ≫ T ◁ T' ◁ e₁ ▷ W' ≫ T ◁ T' ◁ e₂ ▷ W' ≫
          T ◁ T' ◁ e₃ ▷ W' ≫ T ◁ T' ◁ (λ_ W').hom ≫ h := fun T T' A B D W W' V e₁ e₂ e₃ g h => by
      have c : e₁ ▷ W ≫ e₂ ▷ W ≫ e₃ ▷ W ≫ (λ_ W).hom ≫ g =
          A ◁ g ≫ e₁ ▷ W' ≫ e₂ ▷ W' ≫ e₃ ▷ W' ≫ (λ_ W').hom := by
        simp only [← leftUnitor_naturality, ← whisker_exchange_assoc]
      simp only [← whiskerLeft_comp_assoc, ← whiskerLeft_comp, c]
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, adjointConjugation_μ_eq,
      adjointConjugation_μ_eq, hε]
    simp only [adjointConjugationCompIso_hom_app, Functor.map_comp,
      Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
      Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
      Functor.Monoidal.map_leftUnitor, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc, whiskerLeft_comp,
      comp_whiskerRight, Functor.comp_obj, Category.comp_id, Functor.Monoidal.whiskerLeft_μ_δ,
      hμδ, hx]
    simp only [tensorHom_def, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    monoidal

private theorem isIso_ε_adjointConjugation (F : C ⥤ M) [F.Monoidal] (X X' : C) [ExactPairing X X']
    [IsIso (η_ X X')] :
    letI := mapExactPairing F X X'
    IsIso (ε (adjointConjugation (F.obj X) (F.obj X'))) := by
  let := mapExactPairing F X X'
  rw [adjointConjugation_ε_eq]
  change IsIso ((ε F ≫ F.map (η_ X X') ≫ δ F X X') ≫ _)
  infer_instance

private theorem component_one_adjointConjugation (X X' : C) [ExactPairing X X'] {Y : C}
    (hY : d.component 1 Y) : d.component 1 (X ⊗ (Y ⊗ X')) := by
  have h1 := Discrete.eq_of_hom (δ d.toFunctor X (Y ⊗ X'))
  have h2 := Discrete.eq_of_hom (δ d.toFunctor Y X')
  have h3 := Discrete.eq_of_hom (d.map (η_ X X') ≫ δ d.toFunctor X X')
  have h4 := Discrete.eq_of_hom (η d.toFunctor)
  change _ = (d.obj X).as * (d.obj (Y ⊗ X')).as at h1
  change _ = (d.obj Y).as * (d.obj X').as at h2
  change _ = (d.obj X).as * (d.obj X').as at h3
  change _ = (1 : G) at h4
  change (d.obj (X ⊗ (Y ⊗ X'))).as = 1
  rw [h1, h2, hY, one_mul, ← h3, h4]

variable [IsGroupoid C]

private theorem conjugationCounit_naturality (X X' X'' : C) [ExactPairing X X']
    [ExactPairing X' X''] {Y Y' : C} (f : Y ⟶ Y') :
    X ◁ ((X' ◁ (f ▷ X'')) ▷ X') ≫ conjugationCounit X X' X'' Y' =
      conjugationCounit X X' X'' Y ≫ f := by
  unfold conjugationCounit
  calc _ = 𝟙 _ ⊗≫ ((X ⊗ X') ◁ (f ▷ (X'' ⊗ X')) ≫ inv (η_ X X') ▷ (Y' ⊗ (X'' ⊗ X'))) ⊗≫
        Y' ◁ ε_ X' X'' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (inv (η_ X X') ▷ (Y ⊗ (X'' ⊗ X')) ≫ 𝟙_ C ◁ (f ▷ (X'' ⊗ X'))) ⊗≫
        Y' ◁ ε_ X' X'' ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ inv (η_ X X') ▷ (Y ⊗ (X'' ⊗ X')) ⊗≫
        (f ▷ (X'' ⊗ X') ≫ Y' ◁ ε_ X' X'') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ inv (η_ X X') ▷ (Y ⊗ (X'' ⊗ X')) ⊗≫
        (Y ◁ ε_ X' X'' ≫ f ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by monoidal

private theorem conjugationUnit_naturality (X X' X'' : C) [ExactPairing X X'] [ExactPairing X' X'']
    {Y Y' : C} (f : Y ⟶ Y') :
    f ≫ conjugationUnit X X' X'' Y' =
      conjugationUnit X X' X'' Y ≫ X' ◁ ((X ◁ (f ▷ X')) ▷ X'') := by
  unfold conjugationUnit
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ f ≫ inv (ε_ X X') ▷ Y') ⊗≫ (X' ⊗ X ⊗ Y') ◁ η_ X' X'' ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (inv (ε_ X X') ▷ Y ≫ (X' ⊗ X) ◁ f) ⊗≫ (X' ⊗ X ⊗ Y') ◁ η_ X' X'' ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ inv (ε_ X X') ▷ Y ⊗≫ (X' ⊗ X) ◁ (f ▷ 𝟙_ C ≫ Y' ◁ η_ X' X'') ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ inv (ε_ X X') ▷ Y ⊗≫ (X' ⊗ X) ◁ (Y ◁ η_ X' X'' ≫ f ▷ (X' ⊗ X'')) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by monoidal

end DefinitionObligations

abbrev conjugation (X X' : C) [ExactPairing X X'] :
    (d.component 1).FullSubcategory ⥤ (d.component 1).FullSubcategory :=
  (d.component 1).lift ((d.component 1).ι ⋙ adjointConjugation X X') fun Y =>
    d.component_one_adjointConjugation X X' Y.property

section Action

variable [IsGroupoid C] [RightRigidCategory C]

noncomputable def conjugationEquivalence (X : C) :
    (d.component 1).FullSubcategory ≌ (d.component 1).FullSubcategory :=
  Equivalence.mk (d.conjugation X Xᘁ) (d.conjugation Xᘁ Xᘁᘁ)
    (NatIso.ofComponents (fun Y => (d.component 1).fullyFaithfulι.preimageIso
      (asIso (conjugationUnit X Xᘁ Xᘁᘁ Y.obj))) fun f =>
        (d.component 1).ι.map_injective (conjugationUnit_naturality X Xᘁ Xᘁᘁ f.hom))
    (NatIso.ofComponents (fun Y => (d.component 1).fullyFaithfulι.preimageIso
      (asIso (conjugationCounit X Xᘁ Xᘁᘁ Y.obj))) fun f =>
        (d.component 1).ι.map_injective (conjugationCounit_naturality X Xᘁ Xᘁᘁ f.hom))

noncomputable instance (X : C) : (d.conjugationEquivalence X).functor.Monoidal :=
  inferInstanceAs (d.conjugation X Xᘁ).Monoidal

noncomputable instance (X : C) : (d.conjugationEquivalence X).inverse.Monoidal :=
  (d.conjugationEquivalence X).inverseMonoidal

private abbrev laxIsoMk {A : Type*} [Category A] [MonoidalCategory A] {Φ Ψ : A ⥤ M} [Φ.LaxMonoidal]
    [Ψ.LaxMonoidal] (e : Φ ≅ Ψ) [he : NatTrans.IsMonoidal e.hom] :
    LaxMonoidalFunctor.of Φ ≅ LaxMonoidalFunctor.of Ψ :=
  @LaxMonoidalFunctor.isoMk _ _ _ _ _ _ (.of Φ) (.of Ψ) e he

private abbrev laxWhiskerRight {A B : Type*} [Category A] [MonoidalCategory A] [Category B]
    [MonoidalCategory B] {Φ Ψ : A ⥤ B} [Φ.LaxMonoidal] [Ψ.LaxMonoidal] (e : Φ ≅ Ψ)
    [NatTrans.IsMonoidal e.hom] (H : B ⥤ M) [H.LaxMonoidal] :
    LaxMonoidalFunctor.of (Φ ⋙ H) ≅ LaxMonoidalFunctor.of (Ψ ⋙ H) :=
  @laxIsoMk _ _ _ _ _ _ (Φ ⋙ H) (Ψ ⋙ H) _ _ (Functor.isoWhiskerRight e H)
    (inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight e.hom H)))

private abbrev laxWhiskerLeft {A B : Type*} [Category A] [MonoidalCategory A] [Category B]
    [MonoidalCategory B] (K : A ⥤ B) [K.LaxMonoidal] {Φ Ψ : B ⥤ M} [Φ.LaxMonoidal]
    [Ψ.LaxMonoidal] (e : Φ ≅ Ψ) [NatTrans.IsMonoidal e.hom] :
    LaxMonoidalFunctor.of (K ⋙ Φ) ≅ LaxMonoidalFunctor.of (K ⋙ Ψ) :=
  @laxIsoMk _ _ _ _ _ _ (K ⋙ Φ) (K ⋙ Ψ) _ _ (Functor.isoWhiskerLeft K e)
    (inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft K e.hom)))

private noncomputable def trivialCompIso (Φ : M ⥤ M) [Φ.LaxMonoidal] (i : 𝟙_ M ≅ Φ.obj (𝟙_ M))
    (hi : i.hom = ε Φ) :
    LaxMonoidalFunctor.of
      ((MonoidalFunctor.trivial (d.component 1).FullSubcategory M).toFunctor ⋙ Φ) ≅
      LaxMonoidalFunctor.of (MonoidalFunctor.trivial (d.component 1).FullSubcategory M).toFunctor :=
  LaxMonoidalFunctor.isoOfComponents (fun _ => (i.symm : Φ.obj (𝟙_ M) ≅ 𝟙_ M)) (fun _ => by
      change Φ.map (𝟙 _) ≫ i.inv = i.inv ≫ 𝟙 _
      rw [Φ.map_id, Category.id_comp, Category.comp_id])
    (by
      change (ε Φ ≫ Φ.map (𝟙 _)) ≫ i.inv = 𝟙 _
      rw [Φ.map_id, Category.comp_id, ← hi, Iso.hom_inv_id])
    (fun _ _ => by
      change (μ Φ (𝟙_ M) (𝟙_ M) ≫ Φ.map (λ_ (𝟙_ M)).hom) ≫ i.inv =
        (i.inv ⊗ₘ i.inv) ≫ (λ_ (𝟙_ M)).hom
      rw [← cancel_epi (i.hom ⊗ₘ i.hom), tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
        id_tensorHom_id, Category.id_comp, tensorHom_def']
      simp only [Category.assoc]
      rw [hi, ← Functor.LaxMonoidal.left_unitality_assoc, leftUnitor_naturality_assoc, ← hi,
        Iso.hom_inv_id, Category.comp_id])

private noncomputable def compTrivialIso (K : (d.component 1).FullSubcategory ⥤
    (d.component 1).FullSubcategory) [K.LaxMonoidal] :
    LaxMonoidalFunctor.of
      (K ⋙ (MonoidalFunctor.trivial (d.component 1).FullSubcategory M).toFunctor) ≅
      LaxMonoidalFunctor.of (MonoidalFunctor.trivial (d.component 1).FullSubcategory M).toFunctor :=
  LaxMonoidalFunctor.isoOfComponents (fun _ => Iso.refl _) (fun _ => rfl)
    (by change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _; simp only [Category.comp_id])
    (fun _ _ => by
      change ((λ_ (𝟙_ M)).hom ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ (λ_ (𝟙_ M)).hom
      simp only [Category.comp_id, id_tensorHom_id, Category.id_comp])

noncomputable def trivializationAction (X : C) {F : MonoidalFunctor C M}
    (α : d.TrivialComponentTrivialization F) : d.TrivialComponentTrivialization F :=
  letI := mapExactPairing F.toFunctor X Xᘁ
  haveI := adjointConjugationCompIso_isMonoidal F.toFunctor X Xᘁ
  haveI := isIso_ε_adjointConjugation F.toFunctor X Xᘁ
  haveI : (d.conjugationEquivalence X).IsMonoidal := ⟨rfl, fun _ _ => rfl⟩
  haveI : NatTrans.IsMonoidal (d.conjugationEquivalence X).counitIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (d.conjugationEquivalence X).counit)
  let ι := (d.component 1).ι
  haveI : NatTrans.IsMonoidal ((d.component 1).liftCompιIso (ι ⋙ adjointConjugation X Xᘁ)
      fun Y => d.component_one_adjointConjugation X Xᘁ Y.property).hom :=
    ⟨by
      rw [Functor.LaxMonoidal.comp_ε]
      exact (Category.comp_id _).trans (Category.id_comp _),
    fun A B => by
      rw [Functor.LaxMonoidal.comp_μ]
      dsimp [ObjectProperty.liftCompιIso]
      simp only [Category.comp_id, Category.id_comp, id_tensorHom_id]
      rfl⟩
  let Ad' := adjointConjugation (F.obj X) (F.obj Xᘁ)
  let triv := (MonoidalFunctor.trivial (d.component 1).FullSubcategory M).toFunctor
  let αn : ι ⋙ F.toFunctor ≅ triv :=
    { hom := α.hom.hom, inv := α.inv.hom
      hom_inv_id := congrArg MonoidalFunctor.Hom.hom α.hom_inv_id
      inv_hom_id := congrArg MonoidalFunctor.Hom.hom α.inv_hom_id }
  haveI : NatTrans.IsMonoidal αn.hom := α.hom.isMonoidal
  let K : LaxMonoidalFunctor.of ((d.conjugationEquivalence X).functor ⋙ ι ⋙ F.toFunctor) ≅
      LaxMonoidalFunctor.of triv :=
    (laxIsoMk (Functor.associator (d.conjugationEquivalence X).functor ι F.toFunctor)).symm ≪≫
    laxWhiskerRight ((d.component 1).liftCompιIso
      (ι ⋙ adjointConjugation X Xᘁ) fun Y => d.component_one_adjointConjugation X Xᘁ Y.property)
      F.toFunctor ≪≫
    laxIsoMk (Functor.associator ι (adjointConjugation X Xᘁ) F.toFunctor) ≪≫
    laxWhiskerLeft ι (adjointConjugationCompIso F.toFunctor X Xᘁ) ≪≫
    (laxIsoMk (Functor.associator ι F.toFunctor Ad')).symm ≪≫
    laxWhiskerRight αn Ad' ≪≫ d.trivialCompIso Ad' (asIso (ε Ad')) rfl
  let Kn : (d.conjugationEquivalence X).functor ⋙ ι ⋙ F.toFunctor ≅ triv :=
    { hom := K.hom.hom, inv := K.inv.hom
      hom_inv_id := congrArg LaxMonoidalFunctor.Hom.hom K.hom_inv_id
      inv_hom_id := congrArg LaxMonoidalFunctor.Hom.hom K.inv_hom_id }
  haveI : NatTrans.IsMonoidal Kn.hom := K.hom.isMonoidal
  let T : LaxMonoidalFunctor.of (ι ⋙ F.toFunctor) ≅ LaxMonoidalFunctor.of triv :=
    (laxIsoMk (Functor.leftUnitor (ι ⋙ F.toFunctor))).symm ≪≫
    (laxWhiskerRight (d.conjugationEquivalence X).counitIso (ι ⋙ F.toFunctor)).symm ≪≫
    laxIsoMk (Functor.associator (d.conjugationEquivalence X).inverse
      (d.conjugationEquivalence X).functor (ι ⋙ F.toFunctor)) ≪≫
    laxWhiskerLeft (d.conjugationEquivalence X).inverse Kn ≪≫
    d.compTrivialIso (d.conjugationEquivalence X).inverse
  { hom := { hom := T.hom.hom, isMonoidal := T.hom.isMonoidal }
    inv := { hom := T.inv.hom, isMonoidal := T.inv.isMonoidal }
    hom_inv_id := MonoidalFunctor.Hom.ext (congrArg LaxMonoidalFunctor.Hom.hom T.hom_inv_id)
    inv_hom_id := MonoidalFunctor.Hom.ext (congrArg LaxMonoidalFunctor.Hom.hom T.inv_hom_id) }

end Action

variable (M) in
structure TrivializedFunctor where
  functor : MonoidalFunctor C M
  trivialization : d.TrivialComponentTrivialization functor

instance : Category (d.TrivializedFunctor M) where
  Hom p q := { φ : p.functor ⟶ q.functor // ∀ X : (d.component 1).FullSubcategory,
    φ.hom.app X.obj ≫ q.trivialization.hom.hom.app X = p.trivialization.hom.hom.app X }
  id p := ⟨𝟙 p.functor, fun _ => Category.id_comp _⟩
  comp φ ψ := ⟨φ.1 ≫ ψ.1, fun X =>
    (Category.assoc _ _ _).trans ((whisker_eq _ (ψ.2 X)).trans (φ.2 X))⟩
  id_comp φ := Subtype.ext (Category.id_comp φ.1)
  comp_id φ := Subtype.ext (Category.comp_id φ.1)
  assoc φ ψ χ := Subtype.ext (Category.assoc φ.1 ψ.1 χ.1)

variable (M) in
abbrev InvariantTrivializedFunctor : Type _ :=
  ObjectProperty.FullSubcategory fun p : d.TrivializedFunctor M =>
    d.IsInvariantTrivialization p.trivialization

section DefinitionObligationsTrivialized

private theorem map_discrete_eq (H : MonoidalFunctor (Discrete G) M) {A B : Discrete G}
    (f g : A ⟶ B) : H.map f = H.map g :=
  congrArg H.map (Subsingleton.elim f g)

private theorem canonicalTrivialization_unit (H : MonoidalFunctor (Discrete G) M)
    {A B : Discrete G} (a : 𝟙_ _ ⟶ A) (b : A ⟶ B) (e : B ⟶ 𝟙_ _) :
    ((ε H.toFunctor ≫ H.map a) ≫ H.map b) ≫ H.map e ≫ η H.toFunctor = 𝟙 (𝟙_ M) := by
  rw [Category.assoc, Category.assoc, ← H.map_comp_assoc, ← H.map_comp_assoc,
    map_discrete_eq H _ (𝟙 _), H.map_id, Category.id_comp, Functor.Monoidal.ε_η]

private theorem canonicalTrivialization_tensor (H : MonoidalFunctor (Discrete G) M)
    {A B D E : Discrete G} (a : A ⊗ B ⟶ D) (b : D ⟶ E) (e : E ⟶ 𝟙_ _) (x : A ⟶ 𝟙_ _)
    (y : B ⟶ 𝟙_ _) : ((μ H.toFunctor A B ≫ H.map a) ≫ H.map b) ≫ H.map e ≫ η H.toFunctor =
      ((H.map x ≫ η H.toFunctor) ⊗ₘ (H.map y ≫ η H.toFunctor)) ≫ (λ_ (𝟙_ M)).hom := by
  rw [Category.assoc, Category.assoc, ← H.map_comp_assoc, ← H.map_comp_assoc,
    map_discrete_eq H _ ((x ⊗ₘ y) ≫ (λ_ _).hom), Functor.map_comp, Category.assoc,
    ← Functor.LaxMonoidal.μ_natural_assoc, Functor.Monoidal.map_leftUnitor, Category.assoc,
    Category.assoc, Functor.Monoidal.μ_δ_assoc, ← tensorHom_comp_tensorHom, Category.assoc]
  congr 1
  rw [tensorHom_def, Category.assoc, leftUnitor_naturality]

end DefinitionObligationsTrivialized

def canonicalTrivialization (H : MonoidalFunctor (Discrete G) M) :
    d.TrivialComponentTrivialization { toFunctor := d.toFunctor ⋙ H.toFunctor } :=
  let e : (d.restrictTrivial { toFunctor := d.toFunctor ⋙ H.toFunctor }).toFunctor ≅
      (MonoidalFunctor.trivial (d.component 1).FullSubcategory M).toFunctor :=
    NatIso.ofComponents (fun X => H.mapIso (Discrete.eqToIso X.property) ≪≫
        (Functor.Monoidal.εIso H.toFunctor).symm) fun {X Y} f => by
      change H.map (d.map f.hom) ≫ H.map _ ≫ η H.toFunctor = (H.map _ ≫ η H.toFunctor) ≫ 𝟙 _
      rw [← H.map_comp_assoc, Category.comp_id, map_discrete_eq]
  have : NatTrans.IsMonoidal e.hom :=
    { unit := canonicalTrivialization_unit H (ε d.toFunctor) (d.map (ε (d.component 1).ι)) _
      tensor := fun X Y => canonicalTrivialization_tensor H (μ d.toFunctor X.obj Y.obj)
        (d.map (μ (d.component 1).ι X Y)) _ _ _ }
  { hom := { hom := e.hom }
    inv := { hom := e.inv }
    hom_inv_id := MonoidalFunctor.Hom.ext e.hom_inv_id
    inv_hom_id := MonoidalFunctor.Hom.ext e.inv_hom_id }

variable (M) in
def toTrivializedFunctor : MonoidalFunctor (Discrete G) M ⥤ d.TrivializedFunctor M where
  obj H := ⟨{ toFunctor := d.toFunctor ⋙ H.toFunctor }, d.canonicalTrivialization H⟩
  map {H H'} θ := ⟨{ hom := Functor.whiskerLeft d.toFunctor θ.hom }, fun X => by
    change θ.hom.app _ ≫ H'.map _ ≫ η H'.toFunctor = H.map _ ≫ η H.toFunctor
    have hu : θ.hom.app (𝟙_ _) ≫ η H'.toFunctor = η H.toFunctor := by
      rw [← Category.id_comp (θ.hom.app _), ← Functor.Monoidal.η_ε H.toFunctor, Category.assoc,
        Category.assoc, NatTrans.IsMonoidal.unit_assoc, Functor.Monoidal.ε_η, Category.comp_id]
    rw [← θ.hom.naturality_assoc, hu]⟩
  map_id _ := Subtype.ext (MonoidalFunctor.Hom.ext rfl)
  map_comp _ _ := Subtype.ext (MonoidalFunctor.Hom.ext rfl)

end GradingFunctor

open MonoidalAutGroupoid in
/-- A weak braided `G`-crossed structure on the monoidal category `C` graded by `d`: an action of
`G` on `C` by monoidal autoequivalences `T_g`, together with a braiding
`X ⊗ Y ≅ T_{∂X}(Y) ⊗ X` twisted by the action of the degree `∂X` of the first object (`∂ = d`),
natural in both variables and satisfying the two hexagon axioms.

The grading `d` is the grading of a monoidal category that need not be additive: a monoidal
functor `GradingFunctor G C` to the discrete monoidal category of `G`, which is the notion used
for categorical groups. In a category with zero morphisms every object then has degree `1`.
For linear categories the braided `G`-crossed structure to use is `TensorCat.BraidedGCrossed`,
over the grading `TensorCat.Grading`. -/
structure WeakBraidedGCrossedStructure (d : GradingFunctor G C) where
  action : MonoidalCategoryAction G C
  braiding (X Y : C) : X ⊗ Y ≅ (action.act (d.obj X).as).obj Y ⊗ X
  naturality_left {X X' : C} (f : X ⟶ X') (Y : C) : f ▷ Y ≫ (braiding X' Y).hom =
    (braiding X Y).hom ≫ ((natTrans (action.functor.map (d.map f))).app Y ⊗ₘ f)
  naturality_right (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    X ◁ g ≫ (braiding X Y').hom = (braiding X Y).hom ≫ (action.act _).map g ▷ X
  hexagon_right (X Y Z : C) : (braiding X (Y ⊗ Z)).hom = (α_ X Y Z).inv ≫
    (braiding X Y).hom ▷ Z ≫ (α_ _ X Z).hom ≫ _ ◁ (braiding X Z).hom ≫ (α_ _ _ X).inv ≫
      μ (action.act (d.obj X).as).toFunctor Y Z ▷ X
  hexagon_left (X X' Y : C) : (braiding (X ⊗ X') Y).hom = (α_ X X' Y).hom ≫
    X ◁ (braiding X' Y).hom ≫ (α_ X _ X').inv ≫ (braiding X _).hom ▷ X' ≫ (α_ _ X X').hom ≫
      (natTrans (μ action.functor (d.obj X) (d.obj X') ≫
        action.functor.map (μ d.toFunctor X X'))).app Y ▷ (X ⊗ X')

open MonoidalAutGroupoid in
/-- A braided `G`-crossed structure on the monoidal category `C` graded by `d`: a weak braided
`G`-crossed structure, that is, an action of `G` on `C` by monoidal autoequivalences `T_g` and a
braiding `X ⊗ Y ≅ T_{∂X}(Y) ⊗ X` twisted by the action of the degree `∂X` of the first object
(`∂ = d`), in which moreover the action conjugates degrees, `∂(T_g X) = g * ∂X * g⁻¹`, and is
compatible with the braiding: `T_g` applied to the braiding of `X` and `Y` agrees with the
braiding of `T_g X` and `T_g Y`, up to the structure isomorphisms of the action.

The grading `d` is the grading of a monoidal category that need not be additive: a monoidal
functor `GradingFunctor G C` to the discrete monoidal category of `G`, which is the notion used
for categorical groups. In a category with zero morphisms every object then has degree `1`.
For linear categories the braided `G`-crossed structure to use is `TensorCat.BraidedGCrossed`,
over the grading `TensorCat.Grading`. -/
structure BraidedGCrossedStructure (d : GradingFunctor G C)
    extends WeakBraidedGCrossedStructure d where
  component_act (g : G) (X : C) :
    (d.obj ((action.act g).obj X)).as = g * (d.obj X).as * g⁻¹
  braiding_act (γ : G) (X Y : C) : μ (action.act γ).toFunctor X Y ≫ (action.act γ).map
      (braiding X Y).hom = (braiding ((action.act γ).obj X) ((action.act γ).obj Y)).hom ≫
    (natTrans (μ action.functor (d.obj ((action.act γ).obj X)) ⟨γ⟩ ≫
      action.functor.map (Discrete.eqToHom (by
        change (d.obj ((action.act γ).obj X)).as * γ = γ * (d.obj X).as
        rw [component_act]; exact inv_mul_cancel_right _ _)) ≫
      δ action.functor ⟨γ⟩ (d.obj X))).app Y ▷ (action.act γ).obj X ≫
    μ (action.act γ).toFunctor ((action.act (d.obj X).as).obj Y) X

open MonoidalAutGroupoid in
def BraidedGCrossedStructure.trivialComponentBraiding {d : GradingFunctor G C}
    (S : BraidedGCrossedStructure d) (X Y : (d.component 1).FullSubcategory) :
    X ⊗ Y ≅ Y ⊗ X :=
  (d.component 1).fullyFaithfulι.preimageIso (S.braiding X.obj Y.obj ≪≫
    whiskerRightIso ((natIso (ε S.action.functor ≫
      S.action.functor.map (Discrete.eqToHom X.property.symm))).app Y.obj).symm X.obj)

structure DiskObject {B X : Type u} [TopologicalSpace B] [TopologicalSpace X] (f : C(B, X))
    (l : G → C(Metric.sphere (0 : ℂ) 1, B)) (g : G) where
  toFun : C(Metric.closedBall (0 : ℂ) 1, X)
  boundary (z : Metric.sphere (0 : ℂ) 1) :
    toFun ⟨z, Metric.sphere_subset_closedBall z.2⟩ = f (l g z)

def circleOne : Metric.sphere (0 : ℂ) 1 :=
  ⟨1, mem_sphere_zero_iff_norm.2 norm_one⟩

noncomputable def circleLoop : Path circleOne circleOne where
  toFun t := ⟨Circle.exp (2 * Real.pi * t), mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩
  continuous_toFun := by fun_prop
  source' := by
    ext
    simp only [Set.Icc.coe_zero, mul_zero, Circle.exp_zero, Circle.coe_one, circleOne]
  target' := by
    ext
    simp only [Set.Icc.coe_one, mul_one, Circle.exp_two_pi, Circle.coe_one, circleOne]

noncomputable def loopClass {B : Type u} [TopologicalSpace B] {b : B}
    (γ : C(Metric.sphere (0 : ℂ) 1, B)) (h : γ circleOne = b) : FundamentalGroup B b :=
  FundamentalGroup.fromPath ⟦(circleLoop.map γ.continuous).cast h.symm h.symm⟧

structure IsStandardLoops (G : Type w) [Group G] {B : Type u} [TopologicalSpace B] (b : B)
    (l : G → C(Metric.sphere (0 : ℂ) 1, B)) : Prop where
  isEilenbergMacLaneOne : IsEilenbergMacLaneOne G B
  based (g : G) : l g circleOne = b
  classIso : ∃ e : G ≃* (FundamentalGroup B b)ᵐᵒᵖ,
    ∀ g, e g = MulOpposite.op (loopClass (l g) (based g))

structure StdDiskObject {B X : Type u} [TopologicalSpace B] [TopologicalSpace X] (f : C(B, X))
    {b : B} (l : G → C(Metric.sphere (0 : ℂ) 1, B)) (_hl : IsStandardLoops G b l) (g : G)
    extends DiskObject f l g

end MonoidalCategory

end CategoryTheory
