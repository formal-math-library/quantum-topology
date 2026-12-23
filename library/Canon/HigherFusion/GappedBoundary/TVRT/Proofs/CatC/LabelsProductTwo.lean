import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.NerveSpans
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StringLabels

/-!
# Labels of strings: products of 2-morphisms

The products of transformations that a labelling of the strings of a diagram of categories has are
the products of the 2-morphisms that they label.

* `FurtherProofs.CatC.IsStringLabelling.isProductTwo`
-/

open CategoryTheory Bicategory HigherCat Simplicial Opposite HigherCat.NUpleSimplicialSpace
open HigherFusion
open TensorCat (foldMorphism)
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)

noncomputable section

namespace FurtherProofs.CatC

/-- Functors and transformations that label the nerves of categories, which map to the spaces of
arrows of a functor from `Γ`, have products in it if they have them in the categories. -/
theorem isProductTwo_of_nerves {N : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}
    {E : CatCObj → CatCObj → Cat.{1, 1}} {L : ∀ A B : CatCObj, (A ⟶ B) ⥤ E A B}
    {x : CatCObj → (catCCells N).Obj}
    (v : ∀ A B, chainNerve.obj (E A B) ⟶ (catCCells N).homSpace (x A) (x B))
    {S : CatCProducts → CatCProducts → Cat.{1, 1}}
    (u : ∀ τ τ', chainNerve.obj (S τ τ') ⟶ (N ⋙ arrowsFunctor 1).obj (2 : ℕ))
    {f₁ : ∀ τ τ', S τ τ' ⟶ E τ.1 τ'.1} {f₂ : ∀ τ τ', S τ τ' ⟶ E τ.2.1 τ'.2.1}
    {f₃ : ∀ τ τ', S τ τ' ⟶ E τ.2.2.1 τ'.2.2.1}
    (h₁ : ∀ τ τ', u τ τ' ≫ (N ⋙ arrowsFunctor 1).map (SegalGamma.segalMorphism 2 0) =
      chainNerve.map (f₁ τ τ') ≫ v _ _ ≫ homSpaceArrow _ _ _)
    (h₂ : ∀ τ τ', u τ τ' ≫ (N ⋙ arrowsFunctor 1).map (SegalGamma.segalMorphism 2 1) =
      chainNerve.map (f₂ τ τ') ≫ v _ _ ≫ homSpaceArrow _ _ _)
    (h₃ : ∀ τ τ', u τ τ' ≫ (N ⋙ arrowsFunctor 1).map foldMorphism =
      chainNerve.map (f₃ τ τ') ≫ v _ _ ≫ homSpaceArrow _ _ _)
    (h : ∀ τ τ', ∃ (T : CatCProductHom τ τ' → S τ τ')
      (a : ∀ p, (f₁ τ τ').toFunctor.obj (T p) ≅ (L _ _).obj p.1)
      (b : ∀ p, (f₂ τ τ').toFunctor.obj (T p) ≅ (L _ _).obj p.2.1)
      (c : ∀ p, (f₃ τ τ').toFunctor.obj (T p) ≅ (L _ _).obj p.2.2.1),
      ∀ {p q : CatCProductHom τ τ'} (s : CatCProductHomTwo p q), ∃ w : T p ⟶ T q,
        (f₁ τ τ').toFunctor.map w ≫ (a q).hom = (a p).hom ≫ (L _ _).map s.1.1 ∧
          (f₂ τ τ').toFunctor.map w ≫ (b q).hom = (b p).hom ≫ (L _ _).map s.1.2.1 ∧
            (f₃ τ τ').toFunctor.map w ≫ (c q).hom = (c p).hom ≫ (L _ _).map s.1.2.2) :
    IsProductTwo (N ⋙ arrowsFunctor 1)
      (fun {A B} F => objMap (homSpaceArrow _ (x A) (x B))
        (objMap (v A B) (chainVertex ((L A B).obj F))))
      (fun {A B} {_ _} η => objMap (homSpaceMap (homSpaceArrow _ (x A) (x B)) _ _)
        (objMap (homSpaceMap (n := 0) (v A B) _ _) (chainArrow ((L A B).map η)))) := by
  intro τ τ'
  have key := exists_span_chainNerve_comp (u τ τ') (v _ _) (v _ _) (v _ _) (homSpaceArrow _ _ _)
    (homSpaceArrow _ _ _) (homSpaceArrow _ _ _) (h₁ τ τ') (h₂ τ τ') (h₃ τ τ') (h τ τ')
  obtain ⟨t, a, b, c, h⟩ := key
  exact ⟨fun p => hoCat.mk (t p), a, b, c, h, fun β => β.elim⟩

variable {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{1, 1}}
    {o : CatCObj → (column Q (1 : ℕ)).obj (op ⦋0⦌)}
    {L : ∀ A B : CatCObj, (A ⟶ B) ⥤ Strings ![o A, o B]}
    {t : CatCProducts → (column Q (2 : ℕ)).obj (op ⦋0⦌)}

/-- The strings with given ends over a finite pointed set, as objects of the space of arrows. -/
def arrowLabel {m : SegalGamma} (v : Fin 2 → (column Q m).obj (op ⦋0⦌)) :
    chainNerve.obj (Cat.of (Strings v)) ⟶ (nerveGamma Q ⋙ arrowsFunctor 1).obj m :=
  stringsSpace v

variable [Quiver.IsThin ((column Q (1 : ℕ)).obj (op ⦋0⦌))]

theorem arrowLabel_map {m : SegalGamma} (f : m ⟶ (1 : ℕ))
    {v : Fin 2 → (column Q m).obj (op ⦋0⦌)} {A B : CatCObj}
    (h : ∀ i, (columnMap Q f _).obj (v i) = ![o A, o B] i) :
    arrowLabel v ≫ (nerveGamma Q ⋙ arrowsFunctor 1).map f =
      chainNerve.map (stringsLift ((Functor.curry.obj Q).map f) h).toCatHom ≫
        labelMap o A B ≫ homSpaceArrow _ (objLabel o A) (objLabel o B) :=
  (stringsSpace_map ((Functor.curry.obj Q).map f) h).trans
    (congrArg (chainNerve.map _ ≫ ·) (edgesMap_homSpaceArrow _ _).symm)

/-- The product of 2-morphisms is that of transformations. -/
theorem IsStringLabelling.isProductTwo (h : IsStringLabelling Q o L t) :
    IsProductTwo (nerveGamma Q ⋙ arrowsFunctor 1)
      (fun {A B} F => objMap (homSpaceArrow _ (objLabel o A) (objLabel o B)) (oneLabel L F))
      (fun {A B} {_ _} η => objMap (homSpaceMap (homSpaceArrow _ (objLabel o A) (objLabel o B)) _ _)
        (twoLabel L η)) :=
  have h₁ τ τ' := forall_fin_two_eq (h.first τ) (h.first τ')
  have h₂ τ τ' := forall_fin_two_eq (h.second τ) (h.second τ')
  have h₃ τ τ' := forall_fin_two_eq (h.total τ) (h.total τ')
  isProductTwo_of_nerves (fun A B => labelMap o A B)
    (S := fun τ τ' => Cat.of (Strings ![t τ, t τ'])) (fun τ τ' => arrowLabel ![t τ, t τ'])
    (f₁ := fun τ τ' => (stringsLift _ (h₁ τ τ')).toCatHom)
    (f₂ := fun τ τ' => (stringsLift _ (h₂ τ τ')).toCatHom)
    (f₃ := fun τ τ' => (stringsLift _ (h₃ τ τ')).toCatHom)
    (fun τ τ' => arrowLabel_map _ (h₁ τ τ')) (fun τ τ' => arrowLabel_map _ (h₂ τ τ'))
    (fun τ τ' => arrowLabel_map _ (h₃ τ τ'))
    (fun τ τ' => exists_span_stringsLift (h₁ τ τ') (h₂ τ τ') (h₃ τ τ') (h.product τ τ'))

end FurtherProofs.CatC
