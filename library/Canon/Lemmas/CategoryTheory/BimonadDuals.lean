/-
Duals of the modules of a bimonad with a left antipode.
-/
import Canon.CategoryTheory.Monad.HopfMonad
import Canon.Lemmas.CategoryTheory.HopfMonadAntipodes

/-!
# Duals of modules

Let `T` be a bimonad with a left antipode `s` on a category with left duals in the sense of
Bruguières and Virelizier, Mathlib's right duals `Xᘁ`. For a module `(M, r)` the dual `Mᘁ` is a
module by `s_M T(rᘁ)`, and the evaluation and the coevaluation are linear.

## Main statements

* `CategoryTheory.Monad.LeftAntipode.nonempty_rightRigidCategory`: the modules have these duals.
-/

universe v u

namespace CategoryTheory.Monad

open MonoidalCategory
open Functor.OplaxMonoidal (δ δ_natural_left_assoc δ_natural_right_assoc)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A morphism into a chosen dual is determined by its composite with the evaluation. -/
theorem eq_of_comp_evaluation {W M : C} {f f' : W ⟶ (Mᘁ : C)}
    (h : f ▷ M ≫ ε_ M (Mᘁ : C) = f' ▷ M ≫ ε_ M (Mᘁ : C)) : f = f' := by
  have e : ∀ g : W ⟶ (Mᘁ : C),
      (tensorRightHomEquiv W M (Mᘁ : C) (𝟙_ C)).symm (g ≫ (λ_ _).inv) =
        g ▷ M ≫ ε_ M (Mᘁ : C) := fun g => by
    simp [tensorRightHomEquiv, unitors_inv_equal]
  refine (cancel_mono (λ_ (Mᘁ : C)).inv).1 ((tensorRightHomEquiv W M (Mᘁ : C) (𝟙_ C)).symm.injective ?_)
  exact (e f).trans (h.trans (e f').symm)

variable {T : Monad C} [T.toFunctor.OplaxMonoidal] [T.IsBimonad]

omit [T.IsBimonad] in
/-- Morphisms into the dual of a module are determined by their pairings with the module. -/
theorem eq_of_pairing (M : T.Algebra) {X : C} [IsIso (T.leftFusion X M.A)]
    {f f' : T.obj X ⟶ (M.Aᘁ : C)}
    (h : δ T.toFunctor X M.A ≫ (f ⊗ₘ M.a) ≫ ε_ M.A (M.Aᘁ : C) =
      δ T.toFunctor X M.A ≫ (f' ⊗ₘ M.a) ≫ ε_ M.A (M.Aᘁ : C)) : f = f' := by
  refine eq_of_comp_evaluation ?_
  have e : ∀ g : T.obj X ⟶ (M.Aᘁ : C),
      T.map (X ◁ M.a) ≫ δ T.toFunctor X M.A ≫ (g ⊗ₘ M.a) =
        T.leftFusion X M.A ≫ (g ⊗ₘ M.a) := fun g => by
    rw [← δ_natural_right_assoc, leftFusion, Category.assoc, whiskerLeft_comp_tensorHom,
      whiskerLeft_comp_tensorHom, M.assoc]
  have h' : T.map (X ◁ M.a) ≫ _ = T.map (X ◁ M.a) ≫ _ := congrArg (T.map (X ◁ M.a) ≫ ·) h
  rw [reassoc_of% (e f), reassoc_of% (e f'), cancel_epi] at h'
  have h'' := congrArg (T.obj X ◁ T.η.app M.A ≫ ·) h'
  simp only [whiskerLeft_comp_tensorHom_assoc, M.unit] at h''
  erw [tensorHom_id, tensorHom_id] at h''
  exact h''

namespace LeftAntipode

variable (s : T.LeftAntipode) (M : T.Algebra)

/-- The action on the dual of a module. -/
abbrev dualAction : T.obj (M.Aᘁ : C) ⟶ (M.Aᘁ : C) :=
  T.map (rightAdjointMate M.a) ≫ s.app M.A

omit [T.IsBimonad] in
/-- The action on the dual, followed by the transpose of the action. -/
theorem dualAction_comp_mate :
    s.dualAction M ≫ rightAdjointMate M.a =
      T.map (rightAdjointMate M.a) ≫ T.map (rightAdjointMate (T.μ.app M.A)) ≫
        s.app (T.obj M.A) := by
  show (_ ≫ _) ≫ _ = _
  rw [Category.assoc, ← s.naturality M.a, ← T.map_comp_assoc, ← T.map_comp_assoc,
    ← comp_rightAdjointMate, ← comp_rightAdjointMate, M.assoc]

omit [T.IsBimonad] in
/-- The evaluation is linear. -/
theorem dualAction_evaluation :
    δ T.toFunctor (M.Aᘁ : C) M.A ≫ (s.dualAction M ⊗ₘ M.a) ≫ ε_ M.A (M.Aᘁ : C) =
      T.map (ε_ M.A (M.Aᘁ : C)) ≫ Functor.OplaxMonoidal.η T.toFunctor := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, ← rightAdjointMate_comp_evaluation,
    ← comp_whiskerRight_assoc, dualAction_comp_mate, comp_whiskerRight_assoc,
    δ_natural_left_assoc, ← s.evaluation, ← T.map_comp_assoc, ← comp_whiskerRight_assoc]
  congr 2
  have e : rightAdjointMate M.a ≫ rightAdjointMate (T.η.app M.A) = 𝟙 (M.Aᘁ : C) := by
    rw [← comp_rightAdjointMate, M.unit]
    exact rightAdjointMate_id
  erw [e, id_whiskerRight, Category.id_comp]

omit [T.IsBimonad] in
/-- The coevaluation is linear. -/
theorem dualAction_coevaluation :
    T.map (η_ M.A (M.Aᘁ : C)) ≫ δ T.toFunctor M.A (M.Aᘁ : C) ≫ (M.a ⊗ₘ s.dualAction M) =
      Functor.OplaxMonoidal.η T.toFunctor ≫ η_ M.A (M.Aᘁ : C) := by
  show _ ≫ _ ≫ (M.a ⊗ₘ (_ ≫ _)) = _
  rw [← whiskerLeft_comp_tensorHom, δ_natural_right_assoc, ← T.map_comp_assoc,
    coevaluation_comp_rightAdjointMate, T.map_comp_assoc, ← δ_natural_left_assoc,
    whiskerRight_comp_tensorHom, ← M.assoc, ← whiskerRight_comp_tensorHom (T.μ.app M.A)]
  rw [show (T.μ.app M.A ▷ _ ≫ (M.a ⊗ₘ s.app M.A)) =
    (T.μ.app M.A ⊗ₘ s.app M.A) ≫ M.a ▷ _ by
      rw [whiskerRight_comp_tensorHom, tensorHom_comp_whiskerRight]]
  rw [← reassoc_of% (s.coevaluation M.A)]
  congr 1
  erw [← comp_whiskerRight, M.unit, id_whiskerRight, Category.comp_id]

/-- The action on the dual is unital. -/
theorem dualAction_unit : T.η.app _ ≫ s.dualAction M = 𝟙 (M.Aᘁ : C) := by
  refine eq_of_comp_evaluation ?_
  have h : T.η.app _ ≫ _ = T.η.app _ ≫ _ :=
    congrArg (T.η.app ((M.Aᘁ : C) ⊗ M.A) ≫ ·) (s.dualAction_evaluation M)
  rw [IsBimonad.unit_δ_assoc, ← T.η.naturality_assoc] at h
  erw [IsBimonad.unit_counit, Category.comp_id, tensorHom_comp_tensorHom_assoc, M.unit,
    tensorHom_id] at h
  simpa using h

/-- The action on the dual is associative. -/
theorem dualAction_assoc :
    T.μ.app _ ≫ s.dualAction M = T.map (s.dualAction M) ≫ s.dualAction M := by
  have := s.isIso_leftFusion
  refine eq_of_pairing M ?_
  have epi : Epi (T.map (T.obj (M.Aᘁ : C) ◁ M.a)) :=
    (SplitEpi.mk (T.map (T.obj (M.Aᘁ : C) ◁ T.η.app M.A)) (by
      rw [← T.map_comp, ← MonoidalCategory.whiskerLeft_comp, M.unit]; simp)).epi
  have : Epi (T.map (T.leftFusion (M.Aᘁ : C) M.A ≫ T.obj (M.Aᘁ : C) ◁ M.a)) := by
    rw [T.map_comp]; exact epi_comp _ _
  rw [← cancel_epi (T.map (T.leftFusion (M.Aᘁ : C) M.A ≫ T.obj (M.Aᘁ : C) ◁ M.a))]
  have hh : T.leftFusion (M.Aᘁ : C) M.A ≫ (s.dualAction M ⊗ₘ M.a) ≫ ε_ M.A (M.Aᘁ : C) =
      T.map ((M.Aᘁ : C) ◁ M.a ≫ ε_ M.A (M.Aᘁ : C)) ≫ Functor.OplaxMonoidal.η T.toFunctor := by
    rw [T.map_comp_assoc, ← s.dualAction_evaluation M, ← δ_natural_right_assoc, leftFusion,
      Category.assoc, whiskerLeft_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc, M.assoc]
  have key : T.map (T.leftFusion (M.Aᘁ : C) M.A) ≫
      δ T.toFunctor (T.obj (M.Aᘁ : C)) (T.obj M.A) ≫ (T.μ.app _ ⊗ₘ T.μ.app _) =
        T.μ.app _ ≫ T.leftFusion (M.Aᘁ : C) M.A := by
    rw [leftFusion, IsBimonad.mul_δ_assoc, T.map_comp_assoc, ← δ_natural_right_assoc,
      tensorHom_comp_whiskerLeft, whiskerLeft_comp_tensorHom, T.assoc]
  trans T.map (T.leftFusion (M.Aᘁ : C) M.A ≫ (s.dualAction M ⊗ₘ M.a) ≫ ε_ M.A (M.Aᘁ : C)) ≫
    Functor.OplaxMonoidal.η T.toFunctor
  · rw [T.map_comp_assoc, ← δ_natural_right_assoc, whiskerLeft_comp_tensorHom_assoc, ← M.assoc,
      ← tensorHom_comp_tensorHom_assoc, reassoc_of% key, hh]
    erw [← T.μ.naturality_assoc]
    rw [IsBimonad.mul_counit]
    exact (T.map_comp_assoc _ _ _).symm
  · symm
    rw [T.map_comp_assoc, ← whiskerRight_comp_tensorHom_assoc (T.map (s.dualAction M)),
      δ_natural_left_assoc,
      s.dualAction_evaluation M, ← T.map_comp_assoc, ← T.map_comp_assoc, ← T.map_comp_assoc]
    congr 2
    simp [MonoidalCategory.tensorHom_def']

/-- The dual module. -/
abbrev dual : T.Algebra where
  A := (M.Aᘁ : C)
  a := s.dualAction M
  unit := s.dualAction_unit M
  assoc := s.dualAction_assoc M

/-- The modules of a bimonad with a left antipode have duals, over those of the category. -/
theorem nonempty_rightRigidCategory (s : T.LeftAntipode) :
    Nonempty (@RightRigidCategory T.Algebra _ (Algebra.monoidalCategory (T := T))) := by
  let _ := Algebra.monoidalCategory (T := T)
  refine ⟨{ rightDual := fun M => @HasRightDual.mk _ _ _ M (s.dual M) ?_ }⟩
  exact
    { coevaluation' := { f := η_ M.A (M.Aᘁ : C), h := s.dualAction_coevaluation M }
      evaluation' :=
        { f := ε_ M.A (M.Aᘁ : C)
          h := ((Category.assoc _ _ _).trans (s.dualAction_evaluation M)).symm }
      coevaluation_evaluation' := by
        refine Algebra.Hom.ext ?_
        change (𝟙 (M.Aᘁ : C) ⊗ₘ η_ M.A (M.Aᘁ : C)) ≫ (α_ _ _ _).inv ≫
          (ε_ M.A (M.Aᘁ : C) ⊗ₘ 𝟙 (M.Aᘁ : C)) = (ρ_ (M.Aᘁ : C)).hom ≫ (λ_ _).inv
        rw [id_tensorHom, tensorHom_id]
        exact ExactPairing.coevaluation_evaluation M.A (M.Aᘁ : C)
      evaluation_coevaluation' := by
        refine Algebra.Hom.ext ?_
        change (η_ M.A (M.Aᘁ : C) ⊗ₘ 𝟙 M.A) ≫ (α_ _ _ _).hom ≫
          (𝟙 M.A ⊗ₘ ε_ M.A (M.Aᘁ : C)) = (λ_ M.A).hom ≫ (ρ_ _).inv
        rw [id_tensorHom, tensorHom_id]
        exact ExactPairing.evaluation_coevaluation M.A (M.Aᘁ : C) }

end LeftAntipode

end CategoryTheory.Monad
