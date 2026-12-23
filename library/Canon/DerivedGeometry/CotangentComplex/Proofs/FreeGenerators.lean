import Canon.Bridge.Proofs.InfinityCat.Presheaves.Colimits
import Canon.Bridge.Proofs.InfinityCat.Presheaves.DiscreteUniversal
import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointFamilies
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Representing
import Canon.Lemmas.DerivedGeometry.Cotangent.DiscreteDerivation
import Canon.Lemmas.InfinityCat.Proofs.ConservativeGeneration
import Canon.Lemmas.InfinityCat.SpacesPoint
import Canon.Lemmas.InfinityCat.Subdiagram.Transformations

/-!
# Generators of corepresentable presheaves of sets

An element of a presheaf of sets gives a point of the value of its discrete functor to spaces,
and natural maps move these points as they move the elements.  If the element makes the presheaf
representable, its point is a universal element for evaluation, so maps out of the discrete
functor are classes of points of the value.

## Main definitions and results

* `DerivedGeometry.elementEdge`: the point of an element.
* `DerivedGeometry.isUniversalArrow_elementEdge`: universality.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityCat InfinityCat.FunctorNerve

noncomputable section

namespace DerivedGeometry

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {C : Type} [Category.{u} C]

/-- A presheaf of sets, as a functor to discrete spaces. -/
abbrev discreteFunctor (G : Cᵒᵖ ⥤ Type u) :
    ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌ :=
  SSet.diagramVertex (spacesOfFunctor (G ⋙ discreteKanComplex))

/-- An element of a presheaf of sets, as a point of the value of its discrete functor. -/
def elementEdge (G : Cᵒᵖ ⥤ Type u) (a : C) (t : G.obj (op a)) :
    SSet.Edge SSet.kanComplexNerve.point.{u}
      ((SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)).app _ (discreteFunctor G)) :=
  SSet.Edge.mk ((CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (pointHom t)))
    (SpacesPoint.vertex_ext _ _ rfl)
    (Eq.trans (b := (spacesOfFunctor (G ⋙ discreteKanComplex)).app _ (opVertex a))
      (SpacesPoint.vertex_ext _ _ rfl) (SSet.evalAt_app_diagramVertex _ _).symm)

/-- Evaluation of discrete functors is evaluation of presheaves. -/
theorem discretePresheaves_evalAt (a : C) :
    discretePresheaves C ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a) =
      nerveMap ((evaluation Cᵒᵖ (Type u)).obj (op a)) ≫ discreteMap := by
  rw [discretePresheaves, InfinityCat.comp_evalAt, ofFunctorNerve, ← curry_natural_right,
    uncurry_curry, ← Category.assoc]
  refine congrArg (· ≫ discreteMap) (NatTrans.ext (funext fun d =>
    ConcreteCategory.hom_ext _ _ fun x => ?_))
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq
    ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))

/-- An edge of discrete functors named by a natural map, evaluated. -/
theorem evalAt_edge_discretePresheaves {G G' : Cᵒᵖ ⥤ Type u} (η : G ⟶ G') (a : C)
    {e : SSet.Edge (discreteFunctor G) (discreteFunctor G')}
    (he : e.edge = (discretePresheaves C).app (op ⦋1⦌) (ComposableArrows.mk₁ η)) :
    (e.map (SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a))).edge =
      (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (discreteKanComplex.map (η.app (op a)))) := by
  change (SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a)).app _ e.edge = _
  refine (congrArg _ he).trans (((NatTrans.comp_app_apply _ _ _ _).symm.trans
    (congrArg (fun φ : (nerve (Cᵒᵖ ⥤ Type u) : SSet.{u + 1}) ⟶ _ =>
      φ.app (op ⦋1⦌) (ComposableArrows.mk₁ η)) (discretePresheaves_evalAt a))).trans ?_)
  exact congrArg ((CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- Natural maps move the points of elements as they move the elements. -/
theorem homMk_elementEdge_comp {G G' : Cᵒᵖ ⥤ Type u} (η : G ⟶ G') (a : C) (t : G.obj (op a))
    {e : SSet.Edge (discreteFunctor G) (discreteFunctor G')}
    (he : e.edge = (discretePresheaves C).app (op ⦋1⦌) (ComposableArrows.mk₁ η)) :
    SSet.Truncated.HomotopyCategory.homMk (elementEdge G a t).toTruncated ≫
        SSet.Truncated.HomotopyCategory.homMk
          (e.map (SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a))).toTruncated =
      SSet.Truncated.HomotopyCategory.homMk (elementEdge G' a (η.app (op a) t)).toTruncated :=
  homMk_comp_ofNerve (pointHom t) (discreteKanComplex.map (η.app (op a))) rfl
    (evalAt_edge_discretePresheaves η a he) rfl

/-- **A representing element is universal.** -/
theorem isUniversalArrow_elementEdge (G : Cᵒᵖ ⥤ Type u) (a : C) (t : G.obj (op a))
    (h : ∀ y : Cᵒᵖ, Function.Bijective fun g : op a ⟶ y => G.map g t) :
    IsUniversalArrow (SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex a))
      (elementEdge G a t) := by
  have : ∀ n, Small.{u} ((opIndex C).obj n) := CoherentNerve.Subdiagram.small_opIndex C
  have : ∀ n, Small.{u} ((Δ[0] : SSet.{u + 1}).obj n) := fun n =>
    small_map SSet.stdSimplex.objEquiv
  let P := mapOfFunctor (G ⋙ discreteKanComplex) ≫ CoherentNerve.ofNerve InfinityCat.Kan.{u}
  let η₀ : SSet.Edge (X := SSet.infinityCategoryOfSpaces.{u}) SSet.kanComplexNerve.point.{u}
      (P.app _ (nerveEquiv.symm ((AsSmall.up (C := Cᵒᵖ)).obj (op a)))) :=
    SSet.Edge.mk ((CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (pointHom t)))
      (SpacesPoint.vertex_ext _ _ rfl) (SpacesPoint.vertex_ext _ _ rfl)
  have hu : IsUniversalArrow P η₀ :=
    isUniversalArrow_of_corepresentable (G ⋙ discreteKanComplex) G (𝟙 _)
      (fun b => isHomotopyEquivalence_of_isIso _) (op a) t h η₀
      (congrArg (fun q => (CoherentNerve.ofNerve InfinityCat.Kan.{u}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ q)) (Category.comp_id (pointHom t)).symm)
  obtain ⟨ψ, hψ, hψu⟩ := InfinityCat.exists_universalArrow_evalAt_of_isUniversalArrow
    (opVertex a) P η₀ hu
    (fun F => hasColimitsAlong_of_hasColimitsOfShape _ hasSmallSimplices_of_small
      (fun _ hK => hasColimitsOfShape_kanComplexNerve hK) F)
    (fun d χ hχ => isColimitCylinder_of_isWeakEquivalence_points _ _ χ rfl
      ((HigherCat.Bridge.isWeakEquivalence_iff _).1 hχ))
  obtain rfl : ψ = elementEdge G a t := SSet.Edge.ext hψ
  exact hψu

end DerivedGeometry
