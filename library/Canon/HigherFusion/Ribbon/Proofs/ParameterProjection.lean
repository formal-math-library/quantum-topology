import Canon.HigherFusion.Ribbon.Proofs.Currying
import Canon.HigherFusion.Ribbon.Proofs.SingularFreeness
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp

/-!
# Forgetting a simplex of parameters

For presheaves of Kan complexes with invariant lifts, forgetting an operator from the parameters
to `[n]` is inverted by coherent transformations, in products with every diagram: by Yoneda this
is the projection of a prism.  So a map is inverted times the operators to `[n]` as soon as it is
inverted.

## Main results

* `HigherFusion.isWeakEquivalence_precomp_whiskerRight_operators`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open Canon (mapSpace)

noncomputable section

namespace HigherFusion

variable {C : Type} [SmallCategory C] (p : C ⥤ SimplexCategory)

/-- The operators from the parameters to `[n]`. -/
def operators (n : SimplexCategory) : Cᵒᵖ ⥤ Type :=
  p.op ⋙ yoneda.obj n

variable {p}

/-- Forgetting the operators is a weak equivalence of maps out of a product with any diagram. -/
theorem isWeakEquivalence_precomp_toUnit_operators {Z : Cᵒᵖ ⥤ SSet.{0}}
    (hZ : Canon.IsInjectivelyFibrant Z) (hL : HasInvariantLifts p Z) (n : SimplexCategory)
    (W : Cᵒᵖ ⥤ SSet.{0}) :
    Canon.IsWeakEquivalence (mapSpace.precomp
      (CartesianMonoidalCategory.toUnit (discreteDiagram (operators p n)) ▷ W) Z) := by
  refine mapSpace.isWeakEquivalence_precomp_whiskerRight hZ (fun d =>
    (mapSpace.isWeakEquivalence_precomp_whiskerRight_corep_iff _ Z d).2 ?_) W
  let e : discreteDiagram (operators p n) ⊗ mapSpace.corep d ⟶
      prism p d n ⋙ Functor.const SimplexCategoryᵒᵖ :=
    { app := fun K => { app := fun _ => ↾fun x => (x.2, x.1), naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  let e' : prism p d n ⋙ Functor.const SimplexCategoryᵒᵖ ⟶
      discreteDiagram (operators p n) ⊗ mapSpace.corep d :=
    { app := fun K => { app := fun _ => ↾fun x => (x.2, x.1), naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  have : IsIso e := ⟨e', rfl, rfl⟩
  have hi : ∀ {A A' : Cᵒᵖ ⥤ SSet.{0}} (f : A ⟶ A') [IsIso f],
      Canon.IsWeakEquivalence (mapSpace.precomp f Z) := fun f _ =>
    have : IsIso (mapSpace.precomp f Z) :=
      ⟨mapSpace.precomp (inv f) Z,
        by rw [← mapSpace.precomp_comp, IsIso.inv_hom_id, mapSpace.precomp_id],
        by rw [← mapSpace.precomp_comp, IsIso.hom_inv_id, mapSpace.precomp_id]⟩
    Canon.IsWeakEquivalence.of_isIso _
  have h : CartesianMonoidalCategory.toUnit (discreteDiagram (operators p n)) ▷ mapSpace.corep d =
      e ≫ prismProj p d n ≫ (λ_ (mapSpace.corep d)).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact NatTrans.ext (funext fun K => SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _
      fun x => rfl)
  rw [h, mapSpace.precomp_comp, mapSpace.precomp_comp]
  exact ((hi _).comp (isWeakEquivalence_precomp_prismProj hZ hL d n)).comp (hi e)

/-- A map inverted by maps into `Z` stays so in products with the operators. -/
theorem isWeakEquivalence_precomp_whiskerRight_operators {Z : Cᵒᵖ ⥤ SSet.{0}}
    (hZ : Canon.IsInjectivelyFibrant Z) (hL : HasInvariantLifts p Z) (n : SimplexCategory)
    {X Y : Cᵒᵖ ⥤ SSet.{0}} (m : X ⟶ Y) (hm : Canon.IsWeakEquivalence (mapSpace.precomp m Z)) :
    Canon.IsWeakEquivalence (mapSpace.precomp (m ▷ discreteDiagram (operators p n)) Z) := by
  let Q := discreteDiagram (operators p n)
  let π : ∀ W : Cᵒᵖ ⥤ SSet.{0}, W ⊗ Q ⟶ W := fun W =>
    (β_ W Q).hom ≫ CartesianMonoidalCategory.toUnit Q ▷ W ≫ (λ_ W).hom
  have hπ : ∀ W, Canon.IsWeakEquivalence (mapSpace.precomp (π W) Z) := fun W => by
    have : IsIso (mapSpace.precomp (β_ W Q).hom Z) :=
      ⟨mapSpace.precomp (β_ W Q).inv Z,
        by rw [← mapSpace.precomp_comp, Iso.inv_hom_id, mapSpace.precomp_id],
        by rw [← mapSpace.precomp_comp, Iso.hom_inv_id, mapSpace.precomp_id]⟩
    have : IsIso (mapSpace.precomp (λ_ W).hom Z) :=
      ⟨mapSpace.precomp (λ_ W).inv Z,
        by rw [← mapSpace.precomp_comp, Iso.inv_hom_id, mapSpace.precomp_id],
        by rw [← mapSpace.precomp_comp, Iso.hom_inv_id, mapSpace.precomp_id]⟩
    change Canon.IsWeakEquivalence (mapSpace.precomp
      ((β_ W Q).hom ≫ CartesianMonoidalCategory.toUnit Q ▷ W ≫ (λ_ W).hom) Z)
    rw [mapSpace.precomp_comp, mapSpace.precomp_comp]
    exact ((Canon.IsWeakEquivalence.of_isIso _).comp
      (isWeakEquivalence_precomp_toUnit_operators hZ hL n W)).comp
        (Canon.IsWeakEquivalence.of_isIso _)
  have e : (m ▷ Q) ≫ π Y = π X ≫ m :=
    NatTrans.ext (funext fun K => SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x => rfl)
  refine (Canon.IsWeakEquivalence.comp_iff_right (hπ Y)).1 ?_
  rw [← mapSpace.precomp_comp, e, mapSpace.precomp_comp]
  exact hm.comp (hπ X)

end HigherFusion

end
