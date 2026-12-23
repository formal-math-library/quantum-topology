import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.OfPseudofunctorMap

/-!
# Maps from the prestack of a pseudofunctor to a product

Two strong transformations `F ⟶ G` and `F ⟶ H` of pseudofunctors to groupoids give a map from the
prestack of `F` to the product of those of `G` and `H`.

## Main results

* `DerivedGeometry.ClassicalPrestack.isEquivalence_prodLift_ofPseudofunctorMap`: it is an
  equivalence if each `F R ⟶ G R × H R` is one.
-/

universe u

open CategoryTheory
open scoped CategoryTheory.Bicategory

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {F G H : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1}}
  {hF : ∀ R, IsGroupoid (F.obj R)} {hG : ∀ R, IsGroupoid (G.obj R)}
  {hH : ∀ R, IsGroupoid (H.obj R)}

/-- Two transformations that identify each groupoid of `F` with the product of those of `G` and `H`
identify the prestack of `F` with the product of those of `G` and `H`. -/
theorem isEquivalence_prodLift_ofPseudofunctorMap (α : Pseudofunctor.StrongTrans F G)
    (β : Pseudofunctor.StrongTrans F H)
    (h : ∀ R, ((α.app R).toFunctor.prod' (β.app R).toFunctor).IsEquivalence) :
    (prodLift (ofPseudofunctorMap (hF := hF) (hG := hG) α)
      (ofPseudofunctorMap (hF := hF) (hG := hH) β)).toFunctor.IsEquivalence where
  faithful := ⟨fun {a b φ ψ} e => by
    have e₁ := congrArg FiberProductPoint.Hom.fst e
    have e₂ := congrArg FiberProductPoint.Hom.snd e
    obtain ⟨f, φ⟩ := φ
    obtain ⟨g, ψ⟩ := ψ
    obtain rfl : f = g := congrArg Pseudofunctor.Grothendieck.Hom.base e₁
    have e₁' := Pseudofunctor.Grothendieck.Hom.congr e₁
    have e₂' := Pseudofunctor.Grothendieck.Hom.congr e₂
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ((Category.id_comp _).trans
      ((h ⟨b.base⟩).faithful.map_injective (Prod.ext ?_ ?_)))
    · exact (cancel_epi _).1 (e₁'.trans (Category.id_comp _))
    · exact (cancel_epi _).1 (e₂'.trans (Category.id_comp _))⟩
  full := ⟨fun {a b} m => by
    obtain ⟨⟨f, φ⟩, ⟨g, ψ⟩, w⟩ := m
    obtain rfl : f = g := (Category.comp_id f).symm.trans (Eq.trans w (Category.id_comp g))
    obtain ⟨χ, hχ⟩ := (h ⟨b.base⟩).full.map_surjective
      (X := (F.map f.toLoc).toFunctor.obj a.fiber) (Y := b.fiber)
      ((α.naturality f.toLoc).hom.toNatTrans.app a.fiber ≫ φ,
        (β.naturality f.toLoc).hom.toNatTrans.app a.fiber ≫ ψ)
    refine ⟨{ base := f, fiber := χ }, FiberProductPoint.Hom.ext
      (Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_)
      (Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_)⟩
    · refine (Category.id_comp _).trans ((congrArg (_ ≫ ·) (congrArg Prod.fst hχ)).trans ?_)
      exact (Cat.Hom.toNatIso (α.naturality f.toLoc)).inv_hom_id_app_assoc a.fiber φ
    · refine (Category.id_comp _).trans ((congrArg (_ ≫ ·) (congrArg Prod.snd hχ)).trans ?_)
      exact (Cat.Hom.toNatIso (β.naturality f.toLoc)).inv_hom_id_app_assoc a.fiber ψ⟩
  essSurj := ⟨fun P => by
    have hb := P.base_eq
    obtain ⟨⟨R, s⟩, ⟨R', t⟩, i, hi⟩ := P
    obtain rfl : R' = R := hb
    obtain rfl : i = Iso.refl R' :=
      Iso.ext (@IsHomLift.eq_of_isHomLift _ _ _ _ (base k).p R' R' (𝟙 R') i.hom hi).symm
    obtain ⟨a, ⟨e⟩⟩ := (h ⟨R'⟩).essSurj.mem_essImage (s, t)
    let e₁ := (Pseudofunctor.Grothendieck.fibreInclusion G R').mapIso
      ((CategoryTheory.Prod.fst _ _).mapIso e)
    let e₂ := (Pseudofunctor.Grothendieck.fibreInclusion H R').mapIso
      ((CategoryTheory.Prod.snd _ _).mapIso e)
    exact ⟨⟨R', a⟩, ⟨{
      hom := ⟨e₁.hom, e₂.hom, rfl⟩
      inv := ⟨e₁.inv, e₂.inv, rfl⟩
      hom_inv_id := FiberProductPoint.Hom.ext e₁.hom_inv_id e₂.hom_inv_id
      inv_hom_id := FiberProductPoint.Hom.ext e₁.inv_hom_id e₂.inv_hom_id }⟩⟩⟩

end DerivedGeometry.ClassicalPrestack

end
