import Canon.CategoryTheory.Monoidal.TensorCategory.GrCategory
import Canon.CategoryTheory.Monoidal.Braided.TwoGroup
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.LinearAlgebra.Trace


universe v₁ v₂ u₁ u₂ w

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D]

structure MonoidalFunctor extends C ⥤ D where
  monoidal : toFunctor.Monoidal := by infer_instance

namespace MonoidalFunctor

attribute [instance] monoidal

variable {C D}

@[ext]
structure Hom (F G : MonoidalFunctor C D) where
  hom : F.toFunctor ⟶ G.toFunctor
  isMonoidal : NatTrans.IsMonoidal hom := by infer_instance

attribute [instance] Hom.isMonoidal

instance category : Category (MonoidalFunctor C D) where
  Hom := Hom
  id F := { hom := 𝟙 F.toFunctor }
  comp α β := { hom := α.hom ≫ β.hom }

variable (C D) in
def trivial : MonoidalFunctor C D where
  toFunctor := (Functor.const C).obj (𝟙_ D)
  monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ D)
      μIso_hom_natural_left := fun _ _ => by
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map]; monoidal
      μIso_hom_natural_right := fun _ _ => by
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map]; monoidal
      associativity := fun _ _ _ => by
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map]; monoidal
      left_unitality := fun _ => by
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map]; monoidal
      right_unitality := fun _ => by
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map]; monoidal }

def Trivialization (F : MonoidalFunctor C D) : Type _ := F ≅ trivial C D

end MonoidalFunctor

class IsCategoricalGroup : Prop extends IsGroupoid C where
  isUnit_skeleton (x : Skeleton C) : IsUnit x

namespace MonoidalCategory

variable {C}

@[simps]
abbrev adjointConjugation (X X' : C) : C ⥤ C where
  obj Y := X ⊗ Y ⊗ X'
  map f := X ◁ (f ▷ X')

instance (X X' : C) [ExactPairing X X'] : (adjointConjugation X X').LaxMonoidal where
  ε := (η_ X X' ⊗≫ 𝟙 (X ⊗ 𝟙_ C ⊗ X'))
  μ Y Z := (𝟙 ((X ⊗ Y ⊗ X') ⊗ (X ⊗ Z ⊗ X')) ⊗≫ X ◁ Y ◁ ε_ X X' ▷ (Z ⊗ X') ⊗≫
    𝟙 (X ⊗ (Y ⊗ Z) ⊗ X'))
  μ_natural_left {Y Y'} f Z := by
    dsimp only [adjointConjugation_obj, adjointConjugation_map]
    calc _ = 𝟙 _ ⊗≫ X ◁ (f ▷ (X' ⊗ X) ≫ Y' ◁ ε_ X X') ▷ (Z ⊗ X') ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (Y ◁ ε_ X X' ≫ f ▷ 𝟙_ C) ▷ (Z ⊗ X') ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = _ := by monoidal
  μ_natural_right {Z Z'} Y g := by
    dsimp only [adjointConjugation_obj, adjointConjugation_map]
    calc _ = 𝟙 _ ⊗≫ X ◁ Y ◁ ((X' ⊗ X) ◁ g ≫ ε_ X X' ▷ Z') ▷ X' ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ X ◁ Y ◁ (ε_ X X' ▷ Z ≫ 𝟙_ C ◁ g) ▷ X' ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by monoidal
  associativity Y Z W := by
    dsimp only [adjointConjugation_obj, adjointConjugation_map]
    calc _ = 𝟙 _ ⊗≫
          X ◁ Y ◁ (ε_ X X' ▷ (Z ⊗ X' ⊗ X) ≫ 𝟙_ C ◁ Z ◁ ε_ X X') ▷ (W ⊗ X') ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫
          X ◁ Y ◁ ((X' ⊗ X) ◁ Z ◁ ε_ X X' ≫ ε_ X X' ▷ (Z ⊗ 𝟙_ C)) ▷ (W ⊗ X') ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = _ := by monoidal
  left_unitality Y := by
    dsimp only [adjointConjugation_obj, adjointConjugation_map]
    calc _ = 𝟙 _ ⊗≫ (η_ X X' ▷ X ⊗≫ X ◁ ε_ X X') ▷ (Y ⊗ X') ⊗≫ 𝟙 _ := by
          rw [ExactPairing.evaluation_coevaluation'']; monoidal
      _ = _ := by monoidal
  right_unitality Y := by
    dsimp only [adjointConjugation_obj, adjointConjugation_map]
    calc _ = 𝟙 _ ⊗≫ X ◁ Y ◁ (X' ◁ η_ X X' ⊗≫ ε_ X X' ▷ X') ⊗≫ 𝟙 _ := by
          rw [ExactPairing.coevaluation_evaluation'']; monoidal
      _ = _ := by monoidal

noncomputable instance (X X' : C) [ExactPairing X X'] [IsGroupoid C] :
    (adjointConjugation X X').Monoidal :=
  Functor.Monoidal.ofLaxMonoidal _

noncomputable def adjointAction [IsGroupoid C] [RightRigidCategory C] (X : C) :
    MonoidalFunctor C C :=
  { toFunctor := adjointConjugation X Xᘁ }


set_option quotPrecheck false in
local notation "conjEnd% " X:max X':max =>
  (Functor.Monoidal.εIso (adjointConjugation X X')).symm.conj.toMonoidHom.comp
    ((adjointConjugation X X').mapEnd (𝟙_ _))



private theorem conjugation_ε (X X' : C) [ExactPairing X X'] :
    ε (adjointConjugation X X') = η_ X X' ≫ X ◁ (λ_ X').inv := by
  change (η_ X X' ⊗≫ 𝟙 (X ⊗ 𝟙_ C ⊗ X')) = _
  monoidal

private theorem conjugation_ε_comp {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing Y Y']
    (f : X ⟶ Y) (g : X' ⟶ Y') (k : η_ X X' ≫ X ◁ g ≫ f ▷ Y' = η_ Y Y') :
    ε (adjointConjugation X X') ≫ (f ⊗ₘ (𝟙_ C ◁ g)) = ε (adjointConjugation Y Y') := by
  change (η_ X X' ⊗≫ 𝟙 (X ⊗ 𝟙_ C ⊗ X')) ≫ _ = η_ Y Y' ⊗≫ 𝟙 (Y ⊗ 𝟙_ C ⊗ Y')
  rw [tensorHom_def']
  calc _ = (η_ X X' ≫ X ◁ g ≫ f ▷ Y') ⊗≫ 𝟙 (Y ⊗ 𝟙_ C ⊗ Y') := by monoidal
    _ = _ := by rw [k]

private theorem conjugation_μ_comp {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing Y Y']
    (f : X ⟶ Y) (g : X' ⟶ Y') (k : X' ◁ f ≫ g ▷ Y ≫ ε_ Y Y' = ε_ X X') (Z W : C) :
    μ (adjointConjugation X X') Z W ≫ (f ⊗ₘ ((Z ⊗ W) ◁ g)) =
      ((f ⊗ₘ (Z ◁ g)) ⊗ₘ (f ⊗ₘ (W ◁ g))) ≫ μ (adjointConjugation Y Y') Z W := by
  change (𝟙 ((X ⊗ Z ⊗ X') ⊗ (X ⊗ W ⊗ X')) ⊗≫ X ◁ Z ◁ ε_ X X' ▷ (W ⊗ X') ⊗≫
      𝟙 (X ⊗ (Z ⊗ W) ⊗ X')) ≫ _ =
    _ ≫ (𝟙 ((Y ⊗ Z ⊗ Y') ⊗ (Y ⊗ W ⊗ Y')) ⊗≫ Y ◁ Z ◁ ε_ Y Y' ▷ (W ⊗ Y') ⊗≫
      𝟙 (Y ⊗ (Z ⊗ W) ⊗ Y'))
  simp only [tensorHom_def]
  calc _ = 𝟙 ((X ⊗ Z ⊗ X') ⊗ (X ⊗ W ⊗ X')) ⊗≫
        (X ◁ (Z ◁ ε_ X X' ▷ (W ⊗ X')) ≫ f ▷ (Z ⊗ 𝟙_ C ⊗ W ⊗ X')) ⊗≫
        Y ◁ Z ◁ W ◁ g ⊗≫ 𝟙 (Y ⊗ (Z ⊗ W) ⊗ Y') := by monoidal
    _ = 𝟙 ((X ⊗ Z ⊗ X') ⊗ (X ⊗ W ⊗ X')) ⊗≫
        (f ▷ (Z ⊗ (X' ⊗ X) ⊗ W ⊗ X') ≫ Y ◁ (Z ◁ ε_ X X' ▷ (W ⊗ X'))) ⊗≫
        Y ◁ Z ◁ W ◁ g ⊗≫ 𝟙 (Y ⊗ (Z ⊗ W) ⊗ Y') := by rw [whisker_exchange]
    _ = 𝟙 ((X ⊗ Z ⊗ X') ⊗ (X ⊗ W ⊗ X')) ⊗≫ f ▷ (Z ⊗ (X' ⊗ X) ⊗ W ⊗ X') ⊗≫
        Y ◁ Z ◁ (X' ◁ f ≫ g ▷ Y ≫ ε_ Y Y') ▷ (W ⊗ X') ⊗≫
        Y ◁ Z ◁ W ◁ g ⊗≫ 𝟙 (Y ⊗ (Z ⊗ W) ⊗ Y') := by rw [k]; monoidal
    _ = 𝟙 ((X ⊗ Z ⊗ X') ⊗ (X ⊗ W ⊗ X')) ⊗≫ f ▷ (Z ⊗ (X' ⊗ X) ⊗ W ⊗ X') ⊗≫
        Y ◁ Z ◁ (X' ◁ f ≫ g ▷ Y) ▷ (W ⊗ X') ⊗≫
        Y ◁ Z ◁ (ε_ Y Y' ▷ (W ⊗ X') ≫ 𝟙_ C ◁ W ◁ g) ⊗≫ 𝟙 (Y ⊗ (Z ⊗ W) ⊗ Y') := by monoidal
    _ = 𝟙 ((X ⊗ Z ⊗ X') ⊗ (X ⊗ W ⊗ X')) ⊗≫ f ▷ (Z ⊗ (X' ⊗ X) ⊗ W ⊗ X') ⊗≫
        Y ◁ Z ◁ (g ▷ X ≫ Y' ◁ f) ▷ (W ⊗ X') ⊗≫
        Y ◁ Z ◁ ((Y' ⊗ Y) ◁ W ◁ g ≫ ε_ Y Y' ▷ (W ⊗ Y')) ⊗≫ 𝟙 (Y ⊗ (Z ⊗ W) ⊗ Y') := by
        rw [whisker_exchange, whisker_exchange]
    _ = _ := by monoidal

private theorem conjugation_unitEnd_comp_η (X X' : C) [ExactPairing X X'] [IsGroupoid C]
    (u : End (𝟙_ C)) :
    (conjEnd% X X') u ≫ η_ X X' = η_ X X' ≫ X ◁ ((λ_ X').inv ≫ u ▷ X' ≫ (λ_ X').hom) := by
  have h : (conjEnd% X X') u ≫ ε (adjointConjugation X X') =
      ε (adjointConjugation X X') ≫ X ◁ (u ▷ X') := by
    simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
      Iso.conj_apply, Iso.symm_inv, Iso.symm_hom, Functor.Monoidal.εIso_hom,
      Functor.Monoidal.εIso_inv, Category.assoc]
    erw [Functor.Monoidal.η_ε, Category.comp_id]
    rfl
  rw [conjugation_ε] at h
  calc _ = ((conjEnd% X X') u ≫ η_ X X' ≫ X ◁ (λ_ X').inv) ≫ X ◁ (λ_ X').hom := by
        simp only [adjointConjugation_obj, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
          MonoidHom.coe_coe, Function.comp_apply, Category.assoc, whiskerLeft_inv_hom,
          Category.comp_id]
    _ = _ := by rw [h]; simp only [adjointConjugation_obj, Category.assoc, whiskerLeft_comp]

theorem conjugation_unitEnd_whiskerRight (X X' : C) [ExactPairing X X'] [IsGroupoid C]
    (u : 𝟙_ C ⟶ 𝟙_ C) :
    (λ_ X).inv ≫ (conjEnd% X X') u ▷ X ≫ (λ_ X).hom = (ρ_ X).inv ≫ X ◁ u ≫ (ρ_ X).hom := by
  have hv := conjugation_unitEnd_comp_η X X' u
  obtain ⟨v, hv'⟩ : ∃ v : 𝟙_ C ⟶ 𝟙_ C, (conjEnd% X X') u = v := ⟨_, rfl⟩
  rw [hv'] at hv ⊢
  calc _ = 𝟙 _ ⊗≫ (v ≫ η_ X X') ▷ X ⊗≫ X ◁ ε_ X X' ⊗≫ 𝟙 _ := by
        rw [comp_whiskerRight]
        calc _ = 𝟙 _ ⊗≫ v ▷ X ⊗≫
              (η_ X X' ▷ X ⊗≫ X ◁ ε_ X X') ⊗≫ 𝟙 _ := by
              rw [ExactPairing.evaluation_coevaluation'']; monoidal
          _ = _ := by monoidal
    _ = 𝟙 _ ⊗≫ η_ X X' ▷ X ⊗≫ X ◁ (u ▷ (X' ⊗ X) ≫ 𝟙_ C ◁ ε_ X X') ⊗≫ 𝟙 _ := by
        rw [hv]; monoidal
    _ = 𝟙 _ ⊗≫ η_ X X' ▷ X ⊗≫ X ◁ (𝟙_ C ◁ ε_ X X' ≫ u ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (η_ X X' ▷ X ⊗≫ X ◁ ε_ X X') ⊗≫ X ◁ u ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

theorem eq_of_whiskerRight_eq_of_exactPairing (X X' : C) [ExactPairing X X'] [IsGroupoid C]
    {v w : 𝟙_ C ⟶ 𝟙_ C}
    (h : (λ_ X).inv ≫ v ▷ X ≫ (λ_ X).hom = (λ_ X).inv ≫ w ▷ X ≫ (λ_ X).hom) : v = w := by
  have h1 : v ▷ X = w ▷ X := by simpa only [cancel_epi, cancel_mono] using h
  have h2 : v ▷ 𝟙_ C ≫ 𝟙_ C ◁ η_ X X' = w ▷ 𝟙_ C ≫ 𝟙_ C ◁ η_ X X' := by
    rw [← whisker_exchange, ← whisker_exchange, whiskerRight_tensor, whiskerRight_tensor, h1]
  rw [cancel_mono, whiskerRight_id, whiskerRight_id] at h2
  simpa only [cancel_epi, cancel_mono] using h2

private theorem conjugation_unitEnd_eq_of_iso {X X' Y Y' : C} [ExactPairing X X']
    [ExactPairing Y Y'] [IsGroupoid C] (e : X ≅ Y) : (conjEnd% X X') = (conjEnd% Y Y') := by
  refine MonoidHom.ext fun (u : 𝟙_ C ⟶ 𝟙_ C) => ?_
  refine eq_of_whiskerRight_eq_of_exactPairing Y Y' ?_
  rw [conjugation_unitEnd_whiskerRight]
  have hl : ∀ v : 𝟙_ C ⟶ 𝟙_ C, (λ_ Y).inv ≫ v ▷ Y ≫ (λ_ Y).hom =
      e.inv ≫ ((λ_ X).inv ≫ v ▷ X ≫ (λ_ X).hom) ≫ e.hom := fun v => by
    simp only [Category.assoc, whisker_exchange_assoc, leftUnitor_inv_naturality_assoc,
      leftUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  have hr : ∀ u : 𝟙_ C ⟶ 𝟙_ C, (ρ_ Y).inv ≫ Y ◁ u ≫ (ρ_ Y).hom =
      e.inv ≫ ((ρ_ X).inv ≫ X ◁ u ≫ (ρ_ X).hom) ≫ e.hom := fun u => by
    simp only [Category.assoc, ← whisker_exchange_assoc, rightUnitor_inv_naturality_assoc,
      rightUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hl, conjugation_unitEnd_whiskerRight, hr]

private theorem conjugation_unitEnd_tensor (X X' Y Y' Z' : C) [ExactPairing X X']
    [ExactPairing Y Y'] [ExactPairing (X ⊗ Y) Z'] [IsGroupoid C] :
    (conjEnd% (X ⊗ Y) Z') = (conjEnd% X X').comp (conjEnd% Y Y') := by
  refine MonoidHom.ext fun (u : 𝟙_ C ⟶ 𝟙_ C) => ?_
  refine eq_of_whiskerRight_eq_of_exactPairing (X ⊗ Y) Z' ?_
  rw [conjugation_unitEnd_whiskerRight, MonoidHom.comp_apply]
  have hY := conjugation_unitEnd_whiskerRight Y Y' u
  obtain ⟨v, hv⟩ : ∃ v : 𝟙_ C ⟶ 𝟙_ C, (conjEnd% Y Y') u = v := ⟨_, rfl⟩
  rw [hv] at hY ⊢
  have hX := conjugation_unitEnd_whiskerRight X X' v
  obtain ⟨w, hw⟩ : ∃ w : 𝟙_ C ⟶ 𝟙_ C, (conjEnd% X X') v = w := ⟨_, rfl⟩
  rw [hw] at hX ⊢
  symm
  calc _ = ((λ_ X).inv ≫ w ▷ X ≫ (λ_ X).hom) ▷ Y := by monoidal
    _ = X ◁ ((λ_ Y).inv ≫ v ▷ Y ≫ (λ_ Y).hom) := by rw [hX]; monoidal
    _ = _ := by rw [hY]; monoidal

private theorem conjugation_unitEnd_unit (Z' : C) [ExactPairing (𝟙_ C) Z'] [IsGroupoid C] :
    (conjEnd% (𝟙_ C) Z') = MonoidHom.id _ := by
  refine MonoidHom.ext fun (u : 𝟙_ C ⟶ 𝟙_ C) => ?_
  refine eq_of_whiskerRight_eq_of_exactPairing (𝟙_ C) Z' ?_
  rw [conjugation_unitEnd_whiskerRight, MonoidHom.id_apply]
  simp only [whiskerRight_id, id_whiskerLeft, unitors_equal, unitors_inv_equal, Category.assoc,
    Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]


variable (C) in
noncomputable def adjointActionFunctor [IsGroupoid C] [RightRigidCategory C] :
    C ⥤ MonoidalFunctor C C where
  obj := adjointAction
  map {X Y} f :=
    { hom :=
        { app Z := f ⊗ₘ (Z ◁ (inv f)ᘁ)
          naturality Z Z' g := by
            change X ◁ (g ▷ Xᘁ) ≫ _ = _ ≫ Y ◁ (g ▷ Yᘁ)
            rw [tensorHom_def, tensorHom_def, whisker_exchange_assoc, Category.assoc,
              ← whiskerLeft_comp, ← whiskerLeft_comp, whisker_exchange] }
      isMonoidal :=
        { unit := conjugation_ε_comp f (rightAdjointMate (inv f)) (by
            rw [coevaluation_comp_rightAdjointMate_assoc, ← comp_whiskerRight,
              IsIso.inv_hom_id, id_whiskerRight, Category.comp_id])
          tensor := conjugation_μ_comp f (rightAdjointMate (inv f)) (by
            rw [rightAdjointMate_comp_evaluation, ← whiskerLeft_comp_assoc, IsIso.hom_inv_id,
              whiskerLeft_id, Category.id_comp]) } }
  map_id X := MonoidalFunctor.Hom.ext <| NatTrans.ext <| funext fun Z => by
    change 𝟙 X ⊗ₘ (Z ◁ (inv (𝟙 X))ᘁ) = 𝟙 _
    rw [IsIso.inv_id, rightAdjointMate_id, whiskerLeft_id, id_tensorHom_id]
  map_comp {X Y W} f g := MonoidalFunctor.Hom.ext <| NatTrans.ext <| funext fun Z => by
    change (f ≫ g) ⊗ₘ (Z ◁ (inv (f ≫ g))ᘁ) = (f ⊗ₘ (Z ◁ (inv f)ᘁ)) ≫ (g ⊗ₘ (Z ◁ (inv g)ᘁ))
    rw [IsIso.inv_comp, comp_rightAdjointMate, whiskerLeft_comp, tensorHom_comp_tensorHom]

noncomputable def conjugationEnd (X X' : C) [ExactPairing X X'] [IsGroupoid C] :
    End (𝟙_ C) →* End (𝟙_ C) :=
  (Functor.Monoidal.εIso (adjointConjugation X X')).symm.conj.toMonoidHom.comp
    ((adjointConjugation X X').mapEnd (𝟙_ C))

variable (C) in
noncomputable def conjugationActionEnd [IsGroupoid C] [RightRigidCategory C] :
    Skeleton C →* Monoid.End (End (𝟙_ C)) where
  toFun := _root_.Quotient.lift (s := isIsomorphicSetoid C) (fun X => conjEnd% X Xᘁ)
    (fun _ _ ⟨e⟩ => conjugation_unitEnd_eq_of_iso e)
  map_one' := conjugation_unitEnd_unit _
  map_mul' x y := _root_.Quotient.inductionOn₂ x y fun X Y => by
    erw [← Skeleton.toSkeleton_tensorObj]
    exact conjugation_unitEnd_tensor X Xᘁ Y Yᘁ _

variable (C) in
noncomputable def conjugationAction [IsGroupoid C] [RightRigidCategory C] :
    Skeleton C →* MulAut (End (𝟙_ C)) where
  toFun x :=
    have hinv (X : C) : conjugationActionEnd C (toSkeleton Xᘁ) *
        conjugationActionEnd C (toSkeleton X) = 1 ∧
        conjugationActionEnd C (toSkeleton X) * conjugationActionEnd C (toSkeleton Xᘁ) = 1 :=
      ⟨by rw [← map_mul, ← Skeleton.toSkeleton_tensorObj, ← map_one (conjugationActionEnd C)]
          exact congrArg (conjugationActionEnd C) (_root_.Quotient.sound ⟨asIso (ε_ X Xᘁ)⟩),
        by rw [← map_mul, ← Skeleton.toSkeleton_tensorObj, ← map_one (conjugationActionEnd C)]
           exact congrArg (conjugationActionEnd C) (_root_.Quotient.sound ⟨(asIso (η_ X Xᘁ)).symm⟩)⟩
    have hx : conjugationActionEnd C x = conjugationActionEnd C (toSkeleton (Quotient.out x)) :=
      congrArg (conjugationActionEnd C) (Quotient.out_eq x).symm
    { toFun := conjugationActionEnd C x
      invFun := conjugationActionEnd C (toSkeleton (Quotient.out x)ᘁ)
      left_inv u := by
        rw [hx]
        exact DFunLike.congr_fun (hinv (Quotient.out x)).1 u
      right_inv u := by
        rw [hx]
        exact DFunLike.congr_fun (hinv (Quotient.out x)).2 u
      map_mul' := map_mul _ }
  map_one' := MulEquiv.ext fun u => by
    change conjugationActionEnd C 1 u = u
    rw [map_one]
    rfl
  map_mul' x y := MulEquiv.ext fun u => by
    change conjugationActionEnd C (x * y) u = _
    rw [map_mul]
    rfl

/-- A grading by `G` of a monoidal category that need not be additive: a monoidal functor to the
discrete monoidal category of `G`.  The objects fall into disjoint components, one for each degree,
and a morphism joins objects of the same degree only.  So in a category with zero morphisms every
object has degree `1`; the gradings of additive monoidal categories, which are decompositions into
direct sums, are `TensorCat.Grading`.

See more: standard textbooks -/
abbrev GradingFunctor (G : Type w) [Monoid G] (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] :
    Type _ :=
  MonoidalFunctor C (Discrete G)

namespace GradingFunctor

variable {G : Type w} [Monoid G] (d : GradingFunctor G C)

def component (g : G) : ObjectProperty C := fun X => (d.obj X).as = g

def IsFaithful : Prop := Function.Surjective fun X : C => (d.obj X).as

instance : (d.component 1).IsMonoidal where
  prop_unit := (Discrete.eq_of_hom (ε d.toFunctor)).symm
  prop_tensor X Y hX hY := (Discrete.eq_of_hom (μ d.toFunctor X Y)).symm.trans <| by
    change (d.obj X).as * (d.obj Y).as = 1
    rw [show (d.obj X).as = 1 from hX, show (d.obj Y).as = 1 from hY, one_mul]

end GradingFunctor

variable (k : Type w) [CommRing k] [Preadditive C] [Linear k C] [RightRigidCategory C]

def doubleDualTensorDefect (ψ : ∀ X : C, X ≅ ((Xᘁ)ᘁ : C)) (W Y Z : C) :
    (W ⟶ Y ⊗ Z) →ₗ[k] (W ⟶ Y ⊗ Z) :=
  Linear.rightComp k W (((ψ Y).hom ⊗ₘ (ψ Z).hom) ≫ (rightDualTensorIso Zᘁ Yᘁ).inv ≫
    (rightDualTensorIso Y Z).homᘁ ≫ (ψ (Y ⊗ Z)).inv)

noncomputable def doubleDualTensorDefectTrace (ψ : ∀ X : C, X ≅ ((Xᘁ)ᘁ : C)) (W Y Z : C) : k :=
  LinearMap.trace k _ (doubleDualTensorDefect k ψ W Y Z)

end MonoidalCategory

end CategoryTheory
