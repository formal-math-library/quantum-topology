/-
The twist of the centre along functors to underlying objects.
-/
import Canon.Lemmas.DrinfeldCenter.PivotalCategory
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.PivotalTwistBalanced

/-!
# Comparing the twists of two centres

* `DefectTQFT.Walls.eq_pivotalTwist_of_evaluation`: the twist of the centre at `Y` is the
  endomorphism `t` of the underlying object with `(t ▷ Yᘁ) ≫ c ≫ ε = (ψ ▷ Yᘁ) ≫ ε` for the
  half-braiding `c` and the pivotal isomorphism `ψ`.
* `DefectTQFT.Walls.map_pivotalTwist_eq`: a functor to a second pivotal category that carries the
  evaluations, the pivotal isomorphism and the half-braiding of `Y` to those of a central object
  carries the twist at `Y` to the twist there.
-/

noncomputable section

namespace DefectTQFT.Walls

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open TensorCat.DrinfeldCenter (forget halfBraiding)

universe v v' u u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]

/-- The twist of a braided pivotal category against the evaluations. -/
theorem pivotalTwist_whiskerRight_evaluation {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] [PivotalCategoryB D] (X : D) :
    (pivotalTwist D pivotalIso pivotalIso_naturality).hom.app X ▷ (Xᘁ : D) ≫
        (β_ X (Xᘁ : D)).hom ≫ ε_ X (Xᘁ : D) =
      (pivotalIso X).hom ▷ (Xᘁ : D) ≫ ε_ (Xᘁ : D) ((Xᘁ : D)ᘁ : D) := by
  rw [← drinfeldMorphism_whiskerRight_comp_evaluation, ← comp_whiskerRight_assoc,
    pivotalTwist_hom_app_comp_drinfeldMorphism]

/-- The twist of the centre against the evaluations of the underlying object. -/
theorem forget_pivotalTwist_evaluation (Y : DrinfeldCenter C) :
    (forget C).map ((pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).hom.app Y) ▷
          (((forget C).obj Y)ᘁ : C) ≫
        (halfBraiding Y (((forget C).obj Y)ᘁ : C)).hom ≫
          ε_ ((forget C).obj Y) (((forget C).obj Y)ᘁ : C) =
      (pivotalIso ((forget C).obj Y)).hom ▷ (((forget C).obj Y)ᘁ : C) ≫
        ε_ (((forget C).obj Y)ᘁ : C) ((((forget C).obj Y)ᘁ : C)ᘁ : C) := by
  have h := congrArg (forget C).map (pivotalTwist_whiskerRight_evaluation Y)
  simp only [Functor.map_comp, DrinfeldCenter.forget_map_whiskerRight,
    DrinfeldCenter.forget_map_braiding_hom] at h
  exact h

/-- An endomorphism of the underlying object with the same effect on the evaluations is the
twist of the centre. -/
theorem eq_pivotalTwist_of_evaluation (Y : DrinfeldCenter C)
    (f : (forget C).obj Y ⟶ (forget C).obj Y)
    (hf : f ▷ (((forget C).obj Y)ᘁ : C) ≫ (halfBraiding Y (((forget C).obj Y)ᘁ : C)).hom ≫
        ε_ ((forget C).obj Y) (((forget C).obj Y)ᘁ : C) =
      (pivotalIso ((forget C).obj Y)).hom ▷ (((forget C).obj Y)ᘁ : C) ≫
        ε_ (((forget C).obj Y)ᘁ : C) ((((forget C).obj Y)ᘁ : C)ᘁ : C)) :
    f = (forget C).map
      ((pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).hom.app Y) := by
  have hu := congrArg (forget C).map (drinfeldMorphism_whiskerRight_comp_evaluation Y)
  simp only [Functor.map_comp, DrinfeldCenter.forget_map_whiskerRight,
    DrinfeldCenter.forget_map_braiding_hom] at hu
  have : IsIso ((forget C).map (drinfeldMorphism Y)) := inferInstance
  refine (cancel_mono ((forget C).map (drinfeldMorphism Y))).1 ?_
  apply CategoryTheory.PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq
    (B := (((forget C).obj Y)ᘁ : C)) (B' := ((((forget C).obj Y)ᘁ : C)ᘁ : C))
  have hu' : (forget C).map (drinfeldMorphism Y) ▷ (((forget C).obj Y)ᘁ : C) ≫
      ε_ (((forget C).obj Y)ᘁ : C) ((((forget C).obj Y)ᘁ : C)ᘁ : C) =
      (halfBraiding Y (((forget C).obj Y)ᘁ : C)).hom ≫
        ε_ ((forget C).obj Y) (((forget C).obj Y)ᘁ : C) := hu
  erw [comp_whiskerRight, Category.assoc, hu', comp_whiskerRight, Category.assoc, hu']
  exact hf.trans (forget_pivotalTwist_evaluation Y).symm

variable {E : Type u'} [Category.{v'} E] [MonoidalCategory E] [RigidCategory E]
  [PivotalCategoryB E]

/-- A functor `F` with a comparison `p` of products and a counit `c` that carries evaluations,
pivotal isomorphism and half-braiding of `Y` to those of `(F Y, b)` carries the twist at `Y` to
the twist at `(F Y, b)`. -/
theorem map_pivotalTwist_eq (F : C ⥤ E) (p : ∀ P Q : C, F.obj P ⊗ F.obj Q ⟶ F.obj (P ⊗ Q))
    (c : F.obj (𝟙_ C) ⟶ 𝟙_ E)
    (hp : ∀ {P P' : C} (f : P ⟶ P') (Q : C),
      p P Q ≫ F.map (f ▷ Q) = F.map f ▷ F.obj Q ≫ p P' Q)
    (Y : DrinfeldCenter C) (b : HalfBraiding (F.obj ((forget C).obj Y)))
    (e : F.obj (((forget C).obj Y)ᘁ : C) ≅ ((F.obj ((forget C).obj Y))ᘁ : E))
    (hb : p ((forget C).obj Y) _ ≫ F.map (halfBraiding Y (((forget C).obj Y)ᘁ : C)).hom =
      (b.β _).hom ≫ p _ ((forget C).obj Y))
    (hev : p _ ((forget C).obj Y) ≫ F.map (ε_ ((forget C).obj Y) (((forget C).obj Y)ᘁ : C)) ≫ c =
      e.hom ▷ F.obj ((forget C).obj Y) ≫
        ε_ (F.obj ((forget C).obj Y)) ((F.obj ((forget C).obj Y))ᘁ : E))
    (hpiv : F.map (pivotalIso ((forget C).obj Y)).hom ▷ F.obj (((forget C).obj Y)ᘁ : C) ≫
        p _ _ ≫ F.map (ε_ (((forget C).obj Y)ᘁ : C) ((((forget C).obj Y)ᘁ : C)ᘁ : C)) ≫ c =
      (pivotalIso (F.obj ((forget C).obj Y))).hom ▷ F.obj (((forget C).obj Y)ᘁ : C) ≫
        _ ◁ e.hom ≫
          ε_ ((F.obj ((forget C).obj Y))ᘁ : E) (((F.obj ((forget C).obj Y))ᘁ : E)ᘁ : E)) :
    F.map ((forget C).map
        ((pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).hom.app Y)) =
      (forget E).map ((pivotalTwist (DrinfeldCenter E) pivotalIso pivotalIso_naturality).hom.app
        (DrinfeldCenter.mk (F.obj ((forget C).obj Y)) b)) := by
  refine eq_pivotalTwist_of_evaluation (DrinfeldCenter.mk (F.obj ((forget C).obj Y)) b) _ ?_
  have h := congrArg (fun t => p _ _ ≫ F.map t ≫ c) (forget_pivotalTwist_evaluation Y)
  simp only [Functor.id_obj, Functor.map_comp, Category.assoc] at h
  rw [reassoc_of% hp, reassoc_of% hb, hev, ← Category.assoc (b.β _).hom, ← b.naturality,
    Category.assoc, ← whisker_exchange_assoc] at h
  rw [reassoc_of% hp, hpiv, ← whisker_exchange_assoc] at h
  exact (cancel_epi (whiskerLeftIso _ e).hom).1 h

end DefectTQFT.Walls

end
