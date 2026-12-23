import Canon.AlgebraicTopology.SimplicialCategory.Rigidification

universe u

open CategoryTheory Simplicial SimplicialCategory

namespace SSet

namespace Rigidification

def IsPrintedFunctorAction (C : ∀ X : SSet.{u}, Rigidification X)
    (F : ∀ X Y : SSet.{u}, (X ⟶ Y) → EnrichedFunctor SSet.{u} (C X).carrier (C Y).carrier) :
    Prop :=
  (∀ X : SSet.{u}, F X X (𝟙 X) = EnrichedFunctor.id SSet.{u} (C X).carrier) ∧
  (∀ (X Y Z : SSet.{u}) (f : X ⟶ Y) (g : Y ⟶ Z),
    F X Z (f ≫ g) = (F X Y f).comp SSet.{u} (F Y Z g)) ∧
  (∀ (X Y : SSet.{u}) (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ) (σ : X.obj n),
    EnrichedFunctor.comp SSet.{u} ((C X).unit.app n σ) (F X Y f) = (C Y).unit.app n (f.app n σ))

variable {X Y Z : SSet.{u}}

theorem unit_comp_map (f : X ⟶ Y) (R : Rigidification X) (S : Rigidification Y)
    (n : SimplexCategoryᵒᵖ) (σ : X.obj n) :
    EnrichedFunctor.comp SSet.{u} (R.unit.app n σ) (map f R S) = S.unit.app n (f.app n σ) :=
  R.fac (f ≫ S.unit) n σ

theorem eq_map_iff (f : X ⟶ Y) (R : Rigidification X) (S : Rigidification Y)
    (F : EnrichedFunctor SSet.{u} R.carrier S.carrier) :
    F = map f R S ↔
      ∀ (n : SimplexCategoryᵒᵖ) (σ : X.obj n),
        EnrichedFunctor.comp SSet.{u} (R.unit.app n σ) F = S.unit.app n (f.app n σ) := by
  constructor
  · rintro rfl
    exact unit_comp_map f R S
  · exact fun h ↦ R.uniq (f ≫ S.unit) F h

theorem map_identity (R : Rigidification X) :
    map (𝟙 X) R R = EnrichedFunctor.id SSet.{u} R.carrier :=
  ((eq_map_iff (𝟙 X) R R _).2 fun _ _ ↦ rfl).symm

theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (R : Rigidification X) (S : Rigidification Y)
    (T : Rigidification Z) :
    map (f ≫ g) R T = (map f R S).comp SSet.{u} (map g S T) := by
  refine ((eq_map_iff (f ≫ g) R T _).2 fun n σ ↦ ?_).symm
  change EnrichedFunctor.comp SSet.{u}
    (EnrichedFunctor.comp SSet.{u} (R.unit.app n σ) (map f R S)) (map g S T) = _
  rw [unit_comp_map, unit_comp_map]
  rfl

theorem isPrintedFunctorAction_map (C : ∀ X : SSet.{u}, Rigidification X) :
    IsPrintedFunctorAction C (fun X Y f ↦ map f (C X) (C Y)) :=
  ⟨fun X ↦ map_identity (C X), fun X Y Z f g ↦ map_comp f g (C X) (C Y) (C Z),
    fun X Y f ↦ unit_comp_map f (C X) (C Y)⟩

theorem isPrintedFunctorAction_iff (C : ∀ X : SSet.{u}, Rigidification X)
    (F : ∀ X Y : SSet.{u}, (X ⟶ Y) → EnrichedFunctor SSet.{u} (C X).carrier (C Y).carrier) :
    IsPrintedFunctorAction C F ↔ ∀ (X Y : SSet.{u}) (f : X ⟶ Y), F X Y f = map f (C X) (C Y) := by
  constructor
  · exact fun h X Y f ↦ (eq_map_iff f (C X) (C Y) _).2 (h.2.2 X Y f)
  · intro h
    have hF : F = fun X Y f ↦ map f (C X) (C Y) := funext fun X ↦ funext fun Y ↦ funext (h X Y)
    exact hF ▸ isPrintedFunctorAction_map C

end Rigidification

end SSet
