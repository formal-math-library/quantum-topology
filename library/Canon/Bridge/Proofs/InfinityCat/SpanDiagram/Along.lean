import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.Kernel

/-!
# Correspondences along a functor

A functor `G` to a category `O` carries correspondences for the composite of `G` with a functor on
`O` to correspondences in `O`, with the same marked sections.  So the descended map of
infinity-categories on correspondences in `O` gives the one for the composite.

## Main definitions and results

* `InfinityCat.spanDiagramsOver.along`
* `InfinityCat.spanDiagramsOver.natEquiv_along`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent

noncomputable section

namespace InfinityCat.spanDiagramsOver

theorem nerveMap_comp_diagram {K K' : SSet.{u + 1}} (Ψ : K'.Elements ⥤ K.Elements)
    (M : K.Elements ⥤ SSet.{u}) (hM : ∀ x, Quasicategory (M.obj x)) :
    nerveMap Ψ ≫ diagram M hM = diagram (Ψ ⋙ M) fun _ => hM _ :=
  rfl

variable {O O' : Type (u + 1)} [Category.{u} O] [Category.{u} O'] (G : O' ⥤ O) {F : O ⥤ SSet.{u}}
  {B : Type (u + 1)} [Category.{0} B] {P : O ⥤ B}

variable (F P) in
/-- A functor acts on correspondences. -/
def along : spanDiagramsOver (G ⋙ F) (G ⋙ P) ⟶ spanDiagramsOver F P where
  app _ := ↾fun p => ⟨(⟨p.1.1.1 ⋙ G, ⟨p.1.1.2.terminal, p.1.1.2.exchange⟩⟩, p.1.2), p.2⟩
  naturality _ _ _ := rfl

variable (F P) in
theorem firstVertex_along : firstVertex (spanDiagramsOver (G ⋙ F) (G ⋙ P)) ≫ along G F P =
    nerveMap (CategoryOfElements.map (along G F P)) ≫ firstVertex (spanDiagramsOver F P) :=
  rfl

/-- **The descended map for a composite** is the one for the functor on the images. -/
theorem natEquiv_along (hF : ∀ X, Quasicategory (F.obj X))
    {Φ : spanDiagramsOver F P ⟶ CatInfty.{u}}
    (hΦ : NatEquiv (firstVertex (spanDiagramsOver F P) ≫ Φ) (diagram (sectionsFunctor F P)
      fun _ => spanDiagrams.quasicategory_sectionsFunctor hF _)) :
    NatEquiv (firstVertex (spanDiagramsOver (G ⋙ F) (G ⋙ P)) ≫ along G F P ≫ Φ)
      (diagram (sectionsFunctor (G ⋙ F) (G ⋙ P))
        fun _ => spanDiagrams.quasicategory_sectionsFunctor (fun X => hF (G.obj X)) _) := by
  have h := natEquiv_comp_left (nerveMap (CategoryOfElements.map (along G F P))) hΦ
  rw [nerveMap_comp_diagram, ← Category.assoc, ← firstVertex_along, Category.assoc] at h
  exact h

end InfinityCat.spanDiagramsOver

end
