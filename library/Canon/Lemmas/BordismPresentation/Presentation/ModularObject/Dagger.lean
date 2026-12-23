/-
The daggers of an adjunction between categories with non-degenerate traces.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Trace
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The daggers of an adjunction

Let `F ⊣ R` be an adjunction of linear functors between linear categories with non-degenerate
traces and finite-dimensional morphism spaces.

* `LinearTrace.counitDagger`, `LinearTrace.unitDagger`: the transposes of the counit and of the
  unit for the two traces, natural transformations `𝟭 ⟶ R ⋙ F` and `F ⋙ R ⟶ 𝟭`.
* `LinearTrace.daggerAdjunction`: they are the unit and the counit of an adjunction `R ⊣ F`.
* `LinearTrace.tr_counitDagger_comp`: the trace of an endomorphism of `R y` followed by `R h` is
  that of its image between the counit and its transpose, followed by `h`.
-/

universe w v u v' u'

open CategoryTheory CategoryTheory.Limits

namespace BordismPresentation

namespace LinearTrace

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]

/-- The morphism which represents a linear form for the pairing of the trace. -/
noncomputable def rep [Linear.HomFinite k C] (t : LinearTrace k C) {x y : C}
    (φ : Module.Dual k (x ⟶ y)) : y ⟶ x :=
  (t.existsUnique_rep φ).choose

/-- The morphism which represents a linear form has that form as its pairing. -/
theorem tr_comp_rep [Linear.HomFinite k C] (t : LinearTrace k C) {x y : C}
    (φ : Module.Dual k (x ⟶ y)) (f : x ⟶ y) : t.tr x (f ≫ t.rep φ) = φ f :=
  (t.existsUnique_rep φ).choose_spec.1 f

variable (t : LinearTrace k C) (t' : LinearTrace k D) {F : C ⥤ D} {R : D ⥤ C} (adj : F ⊣ R)

section Counit

variable [Linear.HomFinite k D] [R.Additive] [R.Linear k]

/-- The transpose of the counit of an adjunction for two traces. -/
noncomputable def counitDaggerApp (y : D) : y ⟶ F.obj (R.obj y) :=
  t'.rep (((t.tr (R.obj y)).comp (Linear.leftComp k (R.obj y) (adj.unit.app (R.obj y)))).comp
    (R.mapLinearMap k))

/-- The defining property of the transpose of the counit. -/
theorem tr_comp_counitDaggerApp {y : D} (g : F.obj (R.obj y) ⟶ y) :
    t'.tr (F.obj (R.obj y)) (g ≫ counitDaggerApp t t' adj y) =
      t.tr (R.obj y) (adj.unit.app (R.obj y) ≫ R.map g) :=
  t'.tr_comp_rep _ g

/-- The transpose of the counit, as a natural transformation. -/
noncomputable def counitDagger : 𝟭 D ⟶ R ⋙ F where
  app y := counitDaggerApp t t' adj y
  naturality y y' h := t'.ext_left fun g => by
    dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at g ⊢
    calc t'.tr _ (g ≫ h ≫ counitDaggerApp t t' adj y')
        = t.tr (R.obj y') ((adj.unit.app (R.obj y') ≫ R.map g) ≫ R.map h) := by
          rw [← Category.assoc, tr_comp_counitDaggerApp, R.map_comp, Category.assoc]
      _ = t.tr (R.obj y) (R.map h ≫ adj.unit.app (R.obj y') ≫ R.map g) := t.comm _ _
      _ = t.tr (R.obj y) (adj.unit.app (R.obj y) ≫ R.map (F.map (R.map h) ≫ g)) := by
          rw [R.map_comp, adj.unit_naturality_assoc]
      _ = t'.tr _ ((F.map (R.map h) ≫ g) ≫ counitDaggerApp t t' adj y) :=
          (tr_comp_counitDaggerApp t t' adj _).symm
      _ = t'.tr _ (g ≫ counitDaggerApp t t' adj y ≫ F.map (R.map h)) := by
          rw [Category.assoc, t'.comm, Category.assoc]

/-- The trace of `E ≫ R h`, for an endomorphism `E` of `R y`, is the trace of `h` preceded by the
image of `E` between the transpose of the counit and the counit. -/
theorem tr_counitDagger_comp {y : D} (E : R.obj y ⟶ R.obj y) (h : y ⟶ y) :
    t'.tr y ((counitDagger t t' adj).app y ≫ F.map E ≫ adj.counit.app y ≫ h) =
      t.tr (R.obj y) (E ≫ R.map h) := by
  dsimp only [counitDagger, Functor.comp_obj, Functor.id_obj]
  rw [t'.comm, tr_comp_counitDaggerApp, R.map_comp, R.map_comp, adj.unit_naturality_assoc,
    adj.right_triangle_components_assoc]

end Counit

section Unit

variable [Linear.HomFinite k C] [F.Additive] [F.Linear k]

/-- The transpose of the unit of an adjunction for two traces. -/
noncomputable def unitDaggerApp (x : C) : R.obj (F.obj x) ⟶ x :=
  t.rep (((t'.tr (F.obj x)).comp (Linear.rightComp k (F.obj x) (adj.counit.app (F.obj x)))).comp
    (F.mapLinearMap k))

/-- The defining property of the transpose of the unit. -/
theorem tr_comp_unitDaggerApp {x : C} (f : x ⟶ R.obj (F.obj x)) :
    t.tr x (f ≫ unitDaggerApp t t' adj x) =
      t'.tr (F.obj x) (F.map f ≫ adj.counit.app (F.obj x)) :=
  t.tr_comp_rep _ f

/-- The transpose of the unit, as a natural transformation. -/
noncomputable def unitDagger : F ⋙ R ⟶ 𝟭 C where
  app x := unitDaggerApp t t' adj x
  naturality x x' a := t.ext_left fun f => by
    dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at f ⊢
    calc t.tr _ (f ≫ R.map (F.map a) ≫ unitDaggerApp t t' adj x')
        = t'.tr _ ((F.map f ≫ adj.counit.app (F.obj x)) ≫ F.map a) := by
          rw [← Category.assoc, tr_comp_unitDaggerApp, F.map_comp, Category.assoc, Category.assoc,
            adj.counit_naturality]
      _ = t'.tr _ (F.map a ≫ F.map f ≫ adj.counit.app (F.obj x)) := t'.comm _ _
      _ = t.tr _ ((a ≫ f) ≫ unitDaggerApp t t' adj x) := by
          rw [tr_comp_unitDaggerApp, F.map_comp, Category.assoc]
      _ = t.tr _ (f ≫ unitDaggerApp t t' adj x ≫ a) := by
          rw [Category.assoc, t.comm, Category.assoc]

variable [Linear.HomFinite k D] [R.Additive] [R.Linear k]

/-- The transposes of the counit and of the unit are the unit and the counit of an adjunction in
the other direction. -/
noncomputable def daggerAdjunction : R ⊣ F where
  unit := counitDagger t t' adj
  counit := unitDagger t t' adj
  left_triangle_components y := t.ext_left fun E => by
    dsimp only [counitDagger, unitDagger]
    calc t.tr _ (E ≫ R.map (counitDaggerApp t t' adj y) ≫ unitDaggerApp t t' adj (R.obj y))
        = t'.tr _ ((F.map E ≫ adj.counit.app y) ≫ counitDaggerApp t t' adj y) := by
          rw [← Category.assoc, tr_comp_unitDaggerApp, F.map_comp, Category.assoc, Category.assoc,
            adj.counit_naturality]
      _ = t.tr _ (E ≫ 𝟙 _) := by
          rw [tr_comp_counitDaggerApp, R.map_comp, adj.unit_naturality_assoc,
            adj.right_triangle_components]
  right_triangle_components x := t'.ext_left fun g => by
    dsimp only [counitDagger, unitDagger]
    calc t'.tr _ (g ≫ counitDaggerApp t t' adj (F.obj x) ≫ F.map (unitDaggerApp t t' adj x))
        = t.tr (R.obj (F.obj x)) (adj.unit.app (R.obj (F.obj x)) ≫
            R.map (F.map (unitDaggerApp t t' adj x)) ≫ R.map g) := by
          rw [← Category.assoc, t'.comm, ← Category.assoc, tr_comp_counitDaggerApp, R.map_comp]
      _ = t.tr x ((adj.unit.app x ≫ R.map g) ≫ unitDaggerApp t t' adj x) := by
          rw [adj.unit_naturality_assoc, t.comm]
      _ = t'.tr _ (g ≫ 𝟙 _) := by
          rw [tr_comp_unitDaggerApp, F.map_comp, Category.assoc, adj.counit_naturality,
            adj.left_triangle_components_assoc, Category.comp_id]

end Unit

end LinearTrace

end BordismPresentation
