/-
Pivotal functors: evaluations and composites.
-/
import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.WordPivot

/-!
# Pivotal functors

## Main results

* `CategoryTheory.Functor.isPivotal_iff_evaluation`: a functor is pivotal exactly when it respects
  the second evaluations, which the pivotal structures give.
* `CategoryTheory.Functor.IsPivotal.id`, `CategoryTheory.Functor.IsPivotal.comp`: identity functors
  and composites of pivotal functors are pivotal.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory PivotalCategory PivotalWord PivotalUnit
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [LeftRigidCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [LeftRigidCategory E]
  (F : C ⥤ D) [F.Monoidal] (G : D ⥤ E) [G.Monoidal]

/-- The comparison of the dual of an object with that of its image respects evaluations. -/
theorem whiskerLeft_mapLeftDualIso (A : C) :
    F.obj A ◁ (F.mapLeftDualIso A).hom ≫ ε_ (ᘁ(F.obj A) : D) (F.obj A) =
      μ F A (ᘁA : C) ≫ F.map (ε_ (ᘁA : C) A) ≫ η F :=
  whisker_leftDualIso_ev (F.mapExactPairing (ᘁA : C) A) _

/-- The comparison of the dual of an object with that of its image is natural. -/
theorem mapLeftDualIso_naturality {A B : C} (f : A ⟶ B) :
    F.map (ᘁf) ≫ (F.mapLeftDualIso A).hom = (F.mapLeftDualIso B).hom ≫ (ᘁ(F.map f)) := by
  apply eq_of_whisker_comp_ev (Y := F.obj A)
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, whiskerLeft_mapLeftDualIso, leftAdjointMate_comp_evaluation,
    whisker_exchange_assoc, whiskerLeft_mapLeftDualIso, μ_natural_right_assoc,
    μ_natural_left_assoc, ← F.map_comp_assoc, ← F.map_comp_assoc, leftAdjointMate_comp_evaluation]

theorem mapLeftDualIso_comp_hom (A : C) : ((F ⋙ G).mapLeftDualIso A).hom =
    G.map (F.mapLeftDualIso A).hom ≫ (G.mapLeftDualIso (F.obj A)).hom := by
  refine leftDualIso_hom_eq ((F ⋙ G).mapExactPairing (ᘁA : C) A) _ _ ?_
  change G.obj (F.obj A) ◁ (_ ≫ _) ≫ ε_ (ᘁ(G.obj (F.obj A)) : E) (G.obj (F.obj A)) =
    μ (F ⋙ G) A (ᘁA : C) ≫ (F ⋙ G).map (ε_ (ᘁA : C) A) ≫ η (F ⋙ G)
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_mapLeftDualIso,
    μ_natural_right_assoc, ← G.map_comp_assoc, whiskerLeft_mapLeftDualIso]
  simp

theorem mapLeftDualIso_comp_inv (A : C) : ((F ⋙ G).mapLeftDualIso A).inv =
    (G.mapLeftDualIso (F.obj A)).inv ≫ G.map (F.mapLeftDualIso A).inv := by
  rw [← cancel_epi ((F ⋙ G).mapLeftDualIso A).hom, Iso.hom_inv_id, mapLeftDualIso_comp_hom,
    Category.assoc, Iso.hom_inv_id_assoc, ← G.map_comp, Iso.hom_inv_id, G.map_id]
  rfl

variable [PivotalCategory C] [PivotalCategory D] [PivotalCategory E]

/-- A functor is pivotal exactly when it carries the second evaluation of the dual of each object,
which the pivotal structure gives, to that of its value. -/
theorem isPivotal_iff_evaluation :
    F.IsPivotal ↔ ∀ A : C, (F.mapLeftDualIso A).hom ▷ F.obj A ≫
        (ᘁ(F.obj A) : D) ◁ (pivot (F.obj A)).hom ≫ ε_ (ᘁ(ᘁ(F.obj A)) : D) (ᘁ(F.obj A) : D) =
      μ F (ᘁA : C) A ≫ F.map ((ᘁA : C) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA) : C) (ᘁA : C)) ≫ η F := by
  refine forall_congr' fun A => ?_
  have key : (F.mapLeftDualIso A).hom ▷ F.obj A ≫ (ᘁ(F.obj A) : D) ◁ (F.map (pivot A).hom ≫
        (F.mapLeftDualIso (ᘁA : C)).hom ≫ (ᘁ(F.mapLeftDualIso A).inv)) ≫
        ε_ (ᘁ(ᘁ(F.obj A)) : D) (ᘁ(F.obj A) : D) =
      μ F (ᘁA : C) A ≫ F.map ((ᘁA : C) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA) : C) (ᘁA : C)) ≫ η F := by
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc, leftAdjointMate_comp_evaluation, whisker_exchange_assoc,
      whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp, whiskerLeft_mapLeftDualIso, μ_natural_right_assoc, F.map_comp,
      Category.assoc]
  rw [← key]
  refine ⟨fun h => by rw [h], fun h => eq_of_whisker_comp_ev (Y := (ᘁ(F.obj A) : D)) ?_⟩
  exact ((cancel_epi ((F.mapLeftDualIso A).hom ▷ F.obj A)).1 h).symm

variable {F G}

namespace IsPivotal

variable (C) in
/-- Identity functors are pivotal. -/
protected theorem id : (𝟭 C).IsPivotal := by
  have h (A : C) : ((𝟭 C).mapLeftDualIso A).hom = 𝟙 (ᘁA) :=
    leftDualIso_hom_eq ((𝟭 C).mapExactPairing (ᘁA : C) A) _ _ (by
      change A ◁ 𝟙 (ᘁA : C) ≫ ε_ (ᘁA : C) A =
        μ (𝟭 C) A (ᘁA : C) ≫ (𝟭 C).map (ε_ (ᘁA : C) A) ≫ η (𝟭 C)
      simp)
  have h' (A : C) : ((𝟭 C).mapLeftDualIso A).inv = 𝟙 (ᘁA) := by
    rw [← cancel_epi ((𝟭 C).mapLeftDualIso A).hom, Iso.hom_inv_id, h]
    exact (Category.id_comp _).symm
  intro A
  rw [h, h']
  simp

/-- Composites of pivotal functors are pivotal. -/
theorem comp (hF : F.IsPivotal) (hG : G.IsPivotal) : (F ⋙ G).IsPivotal := fun A => by
  have h := mapLeftDualIso_naturality G (F.mapLeftDualIso A).inv
  rw [mapLeftDualIso_comp_hom, mapLeftDualIso_comp_inv, comp_leftAdjointMate, Category.assoc,
    ← reassoc_of% h, comp_map, ← G.map_comp_assoc, ← G.map_comp_assoc, Category.assoc, hF, hG]
  rfl

end IsPivotal

end CategoryTheory.Functor
