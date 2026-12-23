/-
Adjoints in quotients of dagger monoidal categories.
-/
import Canon.CategoryTheory.Dagger.Pivotal
import Canon.Lemmas.CategoryTheory.Dagger.Unitary
import Canon.Lemmas.CategoryTheory.DoubleDual
import Canon.Lemmas.CategoryTheory.MonoidalQuotient

/-!
# Quotients of dagger monoidal categories

The quotient of a dagger monoidal category by relations between morphisms is a dagger monoidal
category if the adjoints of related morphisms agree in the quotient.

## Main definitions

* `CategoryTheory.MonoidalQuotient.daggerCategory`: the adjoints of the quotient.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.MonoidalQuotient

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C] {r : HomRel C}

section

variable [IsDaggerMonoidal C]
  (h : ∀ {X Y : C} {f g : X ⟶ Y}, r f g → (functor r).map f† = (functor r).map g†)

include h in
/-- If the adjoints of related morphisms agree in the quotient, then so do those of morphisms
related by the closure of the relation. -/
theorem functor_map_dagger_eq {X Y : C} {f g : X ⟶ Y} (hfg : Closure r f g) :
    (functor r).map f† = (functor r).map g† := by
  induction hfg with
  | of hfg => exact h hfg
  | whiskerLeft Z _ ih =>
    rw [IsDaggerMonoidal.dagger_whiskerLeft, IsDaggerMonoidal.dagger_whiskerLeft,
      functor_map_whiskerLeft, functor_map_whiskerLeft, ih]
  | whiskerRight Z _ ih =>
    rw [IsDaggerMonoidal.dagger_whiskerRight, IsDaggerMonoidal.dagger_whiskerRight,
      functor_map_whiskerRight, functor_map_whiskerRight, ih]
  | comp_left f _ ih =>
    rw [DaggerCategory.dagger_comp, DaggerCategory.dagger_comp, Functor.map_comp,
      Functor.map_comp, ih]
  | comp_right g _ ih =>
    rw [DaggerCategory.dagger_comp, DaggerCategory.dagger_comp, Functor.map_comp,
      Functor.map_comp, ih]

/-- The adjoints of the quotient, if those of related morphisms agree in it. -/
@[instance_reducible]
def daggerCategory : DaggerCategory (MonoidalQuotient r) where
  dagger := Quot.lift (fun f => (functor r).map f†) fun _ _ => functor_map_dagger_eq h
  dagger_id X := congrArg (Quot.mk _) (DaggerCategory.dagger_id X.as)
  dagger_comp := by
    rintro X Y Z ⟨f⟩ ⟨g⟩
    exact congrArg (Quot.mk _) (DaggerCategory.dagger_comp f g)
  dagger_dagger := by
    rintro X Y ⟨f⟩
    exact congrArg (Quot.mk _) (DaggerCategory.dagger_dagger f)

/-- The quotient is a dagger monoidal category. -/
theorem isDaggerMonoidal :
    let _ := daggerCategory h
    IsDaggerMonoidal (MonoidalQuotient r) := by
  let _ := daggerCategory h
  have hu : ∀ {X Y : C} {f : X ⟶ Y}, IsUnitary f → IsUnitary ((functor r).map f) := fun hf =>
    ⟨congrArg (Quot.mk _) hf.hom_dagger_id, congrArg (Quot.mk _) hf.dagger_hom_id⟩
  refine ⟨?_, fun X Y Z => hu (IsDaggerMonoidal.isUnitary_associator X.as Y.as Z.as),
    fun X => hu (IsDaggerMonoidal.isUnitary_leftUnitor X.as),
    fun X => hu (IsDaggerMonoidal.isUnitary_rightUnitor X.as)⟩
  rintro X₁ Y₁ X₂ Y₂ ⟨f⟩ ⟨g⟩
  change (functor r).map (f ▷ X₂.as ≫ Y₁.as ◁ g)† = (functor r).map (f† ▷ Y₂.as ≫ X₁.as ◁ g†)
  rw [← MonoidalCategory.tensorHom_def, IsDaggerMonoidal.dagger_tensorHom,
    MonoidalCategory.tensorHom_def]

end

section Pivotal

omit [DaggerCategory C]

variable [RigidCategory C]

/-- The projection to the quotient respects the duals of morphisms. -/
theorem functor_map_leftAdjointMate {X Y : C} (f : X ⟶ Y) :
    (functor r).map (leftAdjointMate f) = leftAdjointMate ((functor r).map f) := rfl

/-- The projection to the quotient respects the comparisons with double duals. -/
theorem functor_map_comparison (X Y : C) :
    (functor r).map (DoubleDual.comparison X Y) =
      DoubleDual.comparison ((functor r).obj X) ((functor r).obj Y) := rfl

open PivotalCategory in
/-- The quotient of a pivotal category is pivotal. -/
instance [PivotalCategory C] : PivotalCategory (MonoidalQuotient r) where
  pivot X := (functor r).mapIso (pivot X.as)
  pivot_naturality := by
    rintro X Y ⟨f⟩
    exact congrArg (Quot.mk _) (pivot_naturality f)
  pivot_tensor X Y := by
    refine (congrArg (functor r).map (pivot_tensor X.as Y.as)).trans ?_
    rw [Functor.map_comp, functor_map_tensorHom]
    rfl

/-- The quotient of a dagger pivotal category is dagger pivotal. -/
theorem isDaggerPivotal [DaggerCategory C] [PivotalCategory C] [IsDaggerPivotal C]
    (h : ∀ {X Y : C} {f g : X ⟶ Y}, r f g → (functor r).map f† = (functor r).map g†) :
    let _ := daggerCategory h
    IsDaggerPivotal (MonoidalQuotient r) :=
  let _ := daggerCategory h
  { isDaggerMonoidal h with
    dagger_coevaluation X := congrArg (Quot.mk _) (IsDaggerPivotal.dagger_coevaluation X.as) }

end Pivotal

end CategoryTheory.MonoidalQuotient
