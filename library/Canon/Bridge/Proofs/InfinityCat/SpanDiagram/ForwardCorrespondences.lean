import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.Kernel
import Canon.Lemmas.InfinityCat.SpanDiagram.Forward

/-!
# Forward correspondences act by the functor

A chain of maps is a chain of correspondences whose backward legs are identities.  Along these the
descended map of infinity-categories is the diagram of the functor: the sections of images of
objects over the starts of chains are a transformation by equivalences.

## Main definitions and results

* `InfinityCat.spanDiagramsOver.forwardCorrespondences`.
* `InfinityCat.spanDiagramsOver.natEquiv_forwardCorrespondences`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent

noncomputable section

namespace InfinityCat.spanDiagramsOver

variable {O : Type (u + 1)} [Category.{u} O] {F : O ⥤ SSet.{u}} {B : Type (u + 1)}
  [Category.{0} B] {P : O ⥤ B} (hF : ∀ X, Quasicategory (F.obj X))

/-- The chains of maps, as correspondences with identities as backward legs. -/
def forwardCorrespondences : nerve O ⟶ spanDiagramsOver F P where
  app n := ↾fun a =>
    ⟨(⟨SpanShape.lastFunctor n.unop.len ⋙ (show ComposableArrows O _ from a),
      SpanShape.isAdmissible_lastFunctor_comp _⟩, (show ComposableArrows O _ from a) ⋙ P), rfl⟩
  naturality _ _ _ := rfl

/-- **On forward correspondences the descended map is the diagram of the functor.** -/
theorem natEquiv_forwardCorrespondences {Φ₀ : spanDiagramsOver F P ⟶ CatInfty.{u}}
    (hΦ : NatEquiv (firstVertex (spanDiagramsOver F P) ≫ Φ₀)
      (diagram (sectionsFunctor F P) fun _ => spanDiagrams.quasicategory_sectionsFunctor hF _)) :
    NatEquiv (forwardCorrespondences hF ≫ Φ₀)
      (nerveMap (catObjFunctor F hF) ≫ CoherentNerve.ofNerve CatObj.{u}) := by
  let f : nerve O ⟶ spanDiagramsOver F P := forwardCorrespondences hF
  let M := CategoryOfElements.map f ⋙ sectionsFunctor F P
  have hd : elementsMap f ≫ diagram (sectionsFunctor F P)
      (fun _ => spanDiagrams.quasicategory_sectionsFunctor hF _) =
      diagram M fun _ => spanDiagrams.quasicategory_sectionsFunctor hF _ :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  have h₁ := natEquiv_comp_left (elementsMap f) hΦ
  rw [hd, ← Category.assoc, firstVertex_naturality, Category.assoc] at h₁
  have h₂ : firstVertex (nerve O) ≫ nerveMap (catObjFunctor F hF) ≫
      CoherentNerve.ofNerve CatObj.{u} = diagram (firstObject O ⋙ F) fun _ => hF _ :=
    SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun c =>
      congrArg (fun t : ComposableArrows O l.unop.len =>
        (CoherentNerve.ofNerve CatObj.{u}).app l (t ⋙ catObjFunctor F hF)) (comp_firstObject c).symm
  let α : firstObject O ⋙ F ⟶ M :=
    { app := fun x => SpanShape.forwardSection hF (x.2 : ComposableArrows O x.1.unop.len)
      naturality := fun x y g => (SpanShape.forwardSection_restrict hF g.1.unop _
        (c' := (y.2 : ComposableArrows O y.1.unop.len)) g.2 _).symm }
  refine natEquiv_symm (natEquiv_transformation α (hM := fun _ => hF _) (fun x => ?_) ?_ h₁)
  · let x' := (CategoryOfElements.map (forget F P)).obj ((CategoryOfElements.map f).obj x)
    have := hF ((x.2 : ComposableArrows O x.1.unop.len).obj 0)
    exact (spanDiagrams.isEquivalence_evaluation hF x').of_comp_right
      ((congrArg IsEquivalence (SpanShape.forwardSection_evaluation hF _)).mpr
        (isEquivalence_of_isIso (𝟙 _)))
  · exact (congrArg (NatEquiv · _) h₂).mpr ⟨Iso.refl _⟩

end InfinityCat.spanDiagramsOver
