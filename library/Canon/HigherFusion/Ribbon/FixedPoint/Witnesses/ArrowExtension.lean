import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.PartialDiagram

/-!
# Weak equivalences of diagrams on a part of the elements

A weak equivalence from a diagram on a part of the elements of a diagram of sets to the restriction
of an injectively fibrant diagram on all elements extends to a weak equivalence to the latter.

## Main definition

* `Supplements.arrowFunctor u`: a transformation as a diagram of arrows.

## Main result

* `Supplements.exists_arrowExtension`
-/

open CategoryTheory Simplicial Opposite HigherCat
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace Supplements

section ArrowFunctor

variable {D E : Type*} [Category* D] [Category* E]

/-- The diagram of arrows of a natural transformation. -/
@[simps]
def arrowFunctor {F F' : D ⥤ E} (u : F ⟶ F') : D ⥤ Arrow E where
  obj d := Arrow.mk (u.app d)
  map f := Arrow.homMk (F.map f) (F'.map f) (u.naturality f)

/-- Transformations with the same functors up to equality give the same diagram of arrows. -/
theorem arrowFunctor_eq {F F' G G' : D ⥤ E} (h : G = F) (h' : F' = G') (u : F ⟶ F') :
    arrowFunctor (eqToHom h ≫ u ≫ eqToHom h') = arrowFunctor u := by
  subst h h'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

end ArrowFunctor

variable {C : Type} [SmallCategory C] {Q : C ⥤ Type}

/-- **Extension of weak equivalences**: a diagram of weak equivalences between injectively fibrant
diagrams on a part of the elements extends to all elements when its target does. -/
theorem exists_arrowExtension (U : Subfunctor Q) {G : U.toFunctor.Elements ⥤ Arrow SSet.{0}}
    {M : Q.Elements ⥤ SSet.{0}} (hG : G ⋙ Arrow.rightFunc = CategoryOfElements.map U.ι ⋙ M)
    (hF : IsInjectivelyFibrant (G ⋙ Arrow.leftFunc)) (hM : IsInjectivelyFibrant M)
    (hw : ∀ x, IsWeakEquivalence (G.obj x).hom) :
    ∃ G' : Q.Elements ⥤ Arrow SSet.{0}, CategoryOfElements.map U.ι ⋙ G' = G ∧
      G' ⋙ Arrow.rightFunc = M ∧ IsInjectivelyFibrant (G' ⋙ Arrow.leftFunc) ∧
        ∀ x, IsWeakEquivalence (G'.obj x).hom := by
  obtain ⟨N, u, hN, hu, h, hv⟩ := exists_extension_of_isWeakEquivalence U hF hM
    (Functor.whiskerLeft G Arrow.leftToRight ≫ eqToHom hG) fun x =>
      (hw x).comp (isWeakEquivalence_of_isIso ((eqToIso hG).app x).hom)
  refine ⟨arrowFunctor u, ?_, rfl, hN, hu⟩
  exact (congrArg arrowFunctor hv).trans (arrowFunctor_eq h hG _)

end Supplements

end
