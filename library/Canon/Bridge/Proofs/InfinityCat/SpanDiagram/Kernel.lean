import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.Descent
import Canon.Lemmas.InfinityCat.SpanDiagram.Functor

/-!
# The map of infinity-categories of a functor on correspondences

The marked sections over admissible diagrams descend to a map from the correspondences over a
category to the infinity-category of infinity-categories.  Its value at a correspondence is the
value of the functor at its point, and along an edge it is restriction of sections from the first
point to the last.

## Main results

* `InfinityCat.spanDiagramsOver.exists_spanFunctor`: the map exists.
* `InfinityCat.spanDiagramsOver.exists_spanFunctor_values`: its values.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent

noncomputable section

namespace InfinityCat.spanDiagramsOver

variable {O : Type (u + 1)} [Category.{u} O] (F : O ⥤ SSet.{u}) {B : Type (u + 1)}
  [Category.{0} B] (P : O ⥤ B)

/-- The marked sections over the correspondences over `B`. -/
abbrev sectionsFunctor : (spanDiagramsOver F P).Elements ⥤ SSet.{u} :=
  CategoryOfElements.map (forget F P) ⋙ spanDiagrams.sectionsFunctor F

variable {F P} (hF : ∀ X, Quasicategory (F.obj X))

/-- **The map of infinity-categories of a functor on correspondences.** -/
theorem exists_spanFunctor :
    ∃ Φ : spanDiagramsOver F P ⟶ CatInfty.{u},
      NatEquiv (firstVertex (spanDiagramsOver F P) ≫ Φ)
        (diagram (sectionsFunctor F P)
          fun _ => spanDiagrams.quasicategory_sectionsFunctor hF _) :=
  exists_descent _ _ fun f h =>
    spanDiagrams.isEquivalence_sectionsFunctor_map hF ((CategoryOfElements.map (forget F P)).map
        f) h

/-- The value of the map at a correspondence is the value of the functor at its point, and along
an edge it is restriction of marked sections from the first point to the last. -/
theorem exists_spanFunctor_values {Φ : spanDiagramsOver F P ⟶ CatInfty.{u}}
    (hΦ : NatEquiv (firstVertex (spanDiagramsOver F P) ≫ Φ)
      (diagram (sectionsFunctor F P)
        fun _ => spanDiagrams.quasicategory_sectionsFunctor hF _)) :
    ∃ c : ∀ x : (spanDiagramsOver F P) _⦋0⦌,
        (CatInfty.obj (Φ.app _ x)).obj ⟶ F.obj (x.1.1.1.obj SpanShape.firstPoint),
      (∀ x, IsEquivalence (c x)) ∧
        ∀ {x y : (spanDiagramsOver F P) _⦋0⦌} (e : Edge x y),
        ∃ w : (CatInfty.obj (Φ.app _ x)).obj ⟶
            (SpanShape.sections F e.edge.1.1.1 : SSet.{u}),
          IsEquivalence w ∧
          AreNaturallyEquivalent
            (w ≫ (sectionsFunctor F P).map (toSource e) ≫ SpanShape.evaluation F x.1.1.1) (c x) ∧
          AreNaturallyEquivalent
            (w ≫ (sectionsFunctor F P).map (toTarget e) ≫ SpanShape.evaluation F y.1.1.1)
            ((CatInfty.functor (e.map Φ)).hom ≫ c y) := by
  obtain ⟨c, hc, he⟩ := exists_values hΦ
  have hev : ∀ x : (spanDiagramsOver F P) _⦋0⦌,
      IsEquivalence (SpanShape.evaluation F x.1.1.1) := fun x =>
    spanDiagrams.isEquivalence_evaluation hF
      ((CategoryOfElements.map (forget F P)).obj
        ((spanDiagramsOver F P).elementsMk (op ⦋0⦌) x))
  refine ⟨fun x => c x ≫ SpanShape.evaluation F x.1.1.1, fun x => (hc x).comp (hev x),
    fun {x y} e => ?_⟩
  obtain ⟨w, hw, h₁, h₂⟩ := he e
  exact ⟨w, hw, h₁.comp_right (SpanShape.evaluation F x.1.1.1),
    h₂.comp_right (SpanShape.evaluation F y.1.1.1)⟩

end InfinityCat.spanDiagramsOver
