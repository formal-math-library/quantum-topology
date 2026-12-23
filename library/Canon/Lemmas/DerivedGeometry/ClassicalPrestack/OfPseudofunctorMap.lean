import Canon.DerivedGeometry.ClassicalStack.OfPseudofunctor
import Canon.Lemmas.CategoryTheory.Bicategory.GrothendieckEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration

/-!
# Morphisms of the prestacks of pseudofunctors

A strong transformation of pseudofunctors to groupoids gives a morphism of their prestacks.  It
is fully faithful where the transformation is, and an equivalence of D-modules if the
transformation is an equivalence on every reduced algebra.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.ofPseudofunctorMap α`.

## Main results

* `DerivedGeometry.ClassicalPrestack.bijective_ofPseudofunctorMap_map`,
  `DerivedGeometry.ClassicalPrestack.isEquivalence_dmodPullback_ofPseudofunctorMap`.
-/

universe u

open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {F G : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1}}
  {hF : ∀ R, IsGroupoid (F.obj R)} {hG : ∀ R, IsGroupoid (G.obj R)}
  (α : Pseudofunctor.StrongTrans F G)

/-- The morphism of prestacks of a strong transformation. -/
def ofPseudofunctorMap :
    (ofPseudofunctor F hF).toBasedCategory ⥤ᵇ (ofPseudofunctor G hG).toBasedCategory where
  toFunctor := Pseudofunctor.Grothendieck.map α
  w := rfl

/-- The morphism of a transformation is bijective on the morphisms into a point at whose algebra
the transformation is fully faithful. -/
theorem bijective_ofPseudofunctorMap_map (a b : Pseudofunctor.Grothendieck F)
    (h : (α.app ⟨b.base⟩).toFunctor.FullyFaithful) :
    Function.Bijective ((Pseudofunctor.Grothendieck.map α).map :
      (a ⟶ b) → ((Pseudofunctor.Grothendieck.map α).obj a ⟶
        (Pseudofunctor.Grothendieck.map α).obj b)) := by
  refine ⟨fun φ ψ e => ?_, fun χ => ?_⟩
  · obtain ⟨f, φ⟩ := φ
    obtain ⟨g, ψ⟩ := ψ
    obtain rfl : f = g := congrArg (·.base) e
    have e' := Pseudofunctor.Grothendieck.Hom.congr e
    simp only [Pseudofunctor.Grothendieck.map] at e'
    exact Pseudofunctor.Grothendieck.Hom.ext _ _ rfl
      ((Category.id_comp _).trans
        (h.map_injective ((cancel_epi _).1 (e'.trans (Category.id_comp _)))))
  · let f : a.base ⟶ b.base := χ.base
    let ψ : (α.app ⟨b.base⟩).toFunctor.obj ((F.map f.toLoc).toFunctor.obj a.fiber) ⟶
        (α.app ⟨b.base⟩).toFunctor.obj b.fiber :=
      (α.naturality f.toLoc).hom.toNatTrans.app a.fiber ≫ χ.fiber
    refine ⟨{ base := f, fiber := h.preimage ψ }, ?_⟩
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
    simp only [Pseudofunctor.Grothendieck.map, h.map_preimage, ψ]
    exact (Category.id_comp _).trans
      ((Cat.Hom.toNatIso (α.naturality f.toLoc)).inv_hom_id_app_assoc a.fiber χ.fiber)

/-- A transformation that is an equivalence on every reduced algebra induces an equivalence of
D-modules. -/
theorem isEquivalence_dmodPullback_ofPseudofunctorMap [Algebra ℚ k]
    (hα : ∀ R : CommAlgCat.{u} k, IsReduced R → (α.app ⟨R⟩).toFunctor.IsEquivalence) :
    InfinityCat.IsEquivalence
      (dmodPullback (ofPseudofunctorMap (hF := hF) (hG := hG) α)) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  refine isEquivalence_pullback_deRhamMap _ fun R hR => ?_
  have := hα R hR
  exact Pseudofunctor.Grothendieck.isEquivalence_inducedFunctor_map R α

end DerivedGeometry.ClassicalPrestack

end
