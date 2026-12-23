import Canon.ClassicalLanglands.Picard.Maps
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.PointsFullyFaithful

/-!
# Schemes as prestacks in groupoids

The points of the prestack of a scheme `X` over an algebra `R` are the morphisms `Spec R ⟶ X`, with
no morphisms but base changes, and the scheme is determined by them: maps between the prestacks of
two schemes are morphisms of schemes.

## Main results

* `DerivedGeometry.ClassicalPrestack.bijective_ofFunctorMap`
* `ClassicalLanglands.bijective_schemePrestackMap`
* `ClassicalLanglands.bijective_schemePrestackPoint`
* `ClassicalLanglands.exists_schemePrestack_hom_iff`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry

namespace DerivedGeometry.ClassicalPrestack

/-- Functors over the base between categories of elements come from natural transformations. -/
private theorem exists_elementsMap_eq {B : Type (u + 1)} [Category.{u} B] {F G : B ⥤ Type u}
    (H : F.Elements ⥤ G.Elements)
    (hH : H ⋙ CategoryOfElements.π G = CategoryOfElements.π F) :
    ∃ α : F ⟶ G, CategoryOfElements.map α = H := by
  have hv (x : F.Elements) : ∃ a : G.obj x.1, H.obj x = G.elementsMk x.1 a := by
    have h : (H.obj x).1 = x.1 := Functor.congr_obj hH x
    generalize H.obj x = y at h
    obtain ⟨b, y⟩ := y
    obtain rfl : b = x.1 := h
    exact ⟨y, rfl⟩
  choose a ha using hv
  have hm {x y : F.Elements} (f : x ⟶ y) :
      (CategoryOfElements.π G).map (eqToHom (ha x).symm ≫ H.map f ≫ eqToHom (ha y)) =
        (CategoryOfElements.π F).map f := by
    have e := CategoryTheory.Functor.congr_hom hH f
    rw [Functor.comp_map] at e
    rw [Functor.map_comp, Functor.map_comp, e, eqToHom_map, eqToHom_map]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    exact (Category.id_comp _).trans (Category.comp_id _)
  have hn {x y : F.Elements} (f : x ⟶ y) : G.map f.1 (a x) = a y :=
    (congrArg (fun g => G.map g (a x)) (hm f).symm).trans
      (eqToHom (ha x).symm ≫ H.map f ≫ eqToHom (ha y)).2
  refine ⟨{ app := fun R => ↾fun x => a (F.elementsMk R x), naturality := fun R S f => ?_ }, ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (hn (CategoryOfElements.homMk (F.elementsMk R x) (F.elementsMk S (F.map f x)) f rfl)).symm
  · refine CategoryTheory.Functor.ext (fun x => (ha x).symm) fun x y f => ?_
    exact (CategoryOfElements.π G).map_injective (hm f).symm

/-- Maps between functors to sets, as prestacks in groupoids, are natural transformations. -/
theorem bijective_ofFunctorMap {k : Type u} [CommRing k] {F G : CommAlgCat.{u} k ⥤ Type u} :
    Function.Bijective (ofFunctorMap :
      (F ⟶ G) → ((ofFunctor F).toBasedCategory ⥤ᵇ (ofFunctor G).toBasedCategory)) := by
  refine ⟨fun α β h => ?_, fun ⟨H, hH⟩ => ?_⟩
  · refine NatTrans.ext (funext fun R => ConcreteCategory.hom_ext _ _ fun x => ?_)
    have e := congrArg (fun H => H.toFunctor.obj (F.elementsMk R x)) h
    exact eq_of_heq (Sigma.ext_iff.1 e).2
  · obtain ⟨α, rfl⟩ := exists_elementsMap_eq H hH
    exact ⟨α, rfl⟩

end DerivedGeometry.ClassicalPrestack

namespace ClassicalLanglands

variable {k : CommRingCat.{u}} (X Y : Over (Spec k))

/-- **Schemes embed fully faithfully in prestacks**: the maps of prestacks between the points of two
schemes over `k` are the morphisms of schemes over `k`. -/
theorem bijective_schemePrestackMap : Function.Bijective fun f : X ⟶ Y =>
    (ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints k).map f) :
      (schemePrestack X).toBasedCategory ⥤ᵇ (schemePrestack Y).toBasedCategory) := by
  refine ClassicalPrestack.bijective_ofFunctorMap.comp ⟨fun f g h => ?_, fun α => ?_⟩
  · refine (bijective_whiskerLeft_algSpec X Y).injective (NatTrans.ext (funext fun R => ?_))
    exact NatTrans.congr_app h R.unop.unop
  · let β : (algSpec k).op ⋙ yoneda.obj X ⟶ (algSpec k).op ⋙ yoneda.obj Y :=
      { app := fun R => α.app R.unop.unop
        naturality := fun _ _ θ => α.naturality θ.unop.unop }
    obtain ⟨f, hf⟩ := (bijective_whiskerLeft_algSpec X Y).surjective β
    exact ⟨f, NatTrans.ext (funext fun R => NatTrans.congr_app hf (op (op R)))⟩

/-- The points of the prestack of `X` over an algebra `R` are the morphisms `Spec R ⟶ X` over
`k`. -/
theorem bijective_schemePrestackPoint (R : CommAlgCat.{u} k) :
    Function.Bijective fun x : (algSpec k).obj (op R) ⟶ X =>
      (⟨((Scheme.schemePoints k).obj X).elementsMk R x, rfl⟩ :
        {p : (schemePrestack X).obj // (schemePrestack X).p.obj p = R}) := by
  refine ⟨fun x y h => eq_of_heq (Sigma.ext_iff.1 (congrArg Subtype.val h)).2, ?_⟩
  rintro ⟨⟨R, x⟩, rfl⟩
  exact ⟨x, rfl⟩

/-- A morphism of points of the prestack of `X` over a map of algebras says that the second point is
the base change of the first. -/
theorem exists_schemePrestack_hom_iff {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (x : (algSpec k).obj (op R) ⟶ X) (y : (algSpec k).obj (op S) ⟶ X) :
    (∃ f : (((Scheme.schemePoints k).obj X).elementsMk R x : (schemePrestack X).obj) ⟶
      ((Scheme.schemePoints k).obj X).elementsMk S y, (schemePrestack X).p.map f = φ) ↔
        (algSpec k).map φ.op ≫ x = y :=
  ⟨fun ⟨f, hf⟩ => by subst hf; exact f.2, fun h => ⟨⟨φ, h⟩, rfl⟩⟩

end ClassicalLanglands

end
