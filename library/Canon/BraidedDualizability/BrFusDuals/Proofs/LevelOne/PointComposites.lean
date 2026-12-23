/-
Composites with a base point and with a base copoint.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.FreeInclusion
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.UnitSurjectiveSnd
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.PointAdjunctions
import Canon.Lemmas.BraidedDualizability.UnitProduct

/-!
# Composites with a base point and with a base copoint

A product of the vector spaces and `Y` is free on the unit over `Y`: the restriction of the product
functor to `Y` is an equivalence, as any two products of the same categories are equivalent. So
composing with the product algebra at the unit is an equivalence.

* `BraidedDualizability.isEquivalence_obj_of_products`: the comparison of two products.
* `BraidedDualizability.LevelOne.isEquivalence_right_productAlg`, `isEquivalence_left_productAlg`:
  the product algebras are free over the other object.
* `BraidedDualizability.LevelOne.isEquivalence_labelComposite_copoint`,
  `isEquivalence_labelComposite_point`: the composites with them.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory PrTensor HigherCat HigherCat.NUpleSimplicialSpace

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability

variable {k : Type u} [Field k] {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]

/-- A partial functor of a Deligne–Kelly product is an equivalence if it is one in another product
of the same two categories. -/
theorem isEquivalence_obj_of_products {T : M ⥤ N ⥤ P} {T₀ : M ⥤ N ⥤ Q}
    (hT : IsDeligneKellyProduct k T) (hT₀ : IsDeligneKellyProduct k T₀) (m : M)
    [(T₀.obj m).IsEquivalence] : (T.obj m).IsEquivalence := by
  have := hT.isLocallyPresentable
  have := hT₀.isLocallyPresentable
  have := hT.isEquivalence P
  have := hT.isEquivalence Q
  have := hT₀.isEquivalence P
  have := hT₀.isEquivalence Q
  let F := postcompBilinear k Q T hT.isCocontinuousBilinear
  let F₀ := postcompBilinear k P T₀ hT₀.isCocontinuousBilinear
  let H := F.objPreimage ⟨T₀, hT₀.isCocontinuousBilinear⟩
  let H' := F₀.objPreimage ⟨T, hT.isCocontinuousBilinear⟩
  let e : T ⋙ (Functor.whiskeringRight N P Q).obj H.obj ≅ T₀ :=
    (ObjectProperty.ι _).mapIso (F.objObjPreimageIso _)
  let e' : T₀ ⋙ (Functor.whiskeringRight N Q P).obj H'.obj ≅ T :=
    (ObjectProperty.ι _).mapIso (F₀.objObjPreimageIso _)
  let a : (⟨H.obj ⋙ H'.obj, H.property.comp k H'.property⟩ :
      (cocontinuousLinear k P P).FullSubcategory) ≅
        ⟨𝟭 P, ⟨inferInstance, inferInstance, inferInstance⟩⟩ :=
    (postcompBilinear k P T hT.isCocontinuousBilinear).preimageIso
      (ObjectProperty.isoMk _ (NatIso.ofComponents
        (fun x => (Functor.isoWhiskerRight e ((Functor.whiskeringRight N Q P).obj H'.obj) ≪≫
          e').app x)
        fun {x y} f => (Functor.isoWhiskerRight e ((Functor.whiskeringRight N Q P).obj H'.obj) ≪≫
          e').hom.naturality f))
  let b : (⟨H'.obj ⋙ H.obj, H'.property.comp k H.property⟩ :
      (cocontinuousLinear k Q Q).FullSubcategory) ≅
        ⟨𝟭 Q, ⟨inferInstance, inferInstance, inferInstance⟩⟩ :=
    (postcompBilinear k Q T₀ hT₀.isCocontinuousBilinear).preimageIso
      (ObjectProperty.isoMk _ (NatIso.ofComponents
        (fun x => (Functor.isoWhiskerRight e' ((Functor.whiskeringRight N P Q).obj H.obj) ≪≫
          e).app x)
        fun {x y} f => (Functor.isoWhiskerRight e' ((Functor.whiskeringRight N P Q).obj H.obj) ≪≫
          e).hom.naturality f))
  have : H'.obj.IsEquivalence := (CategoryTheory.Equivalence.mk H'.obj H.obj
    ((ObjectProperty.ι _).mapIso b).symm ((ObjectProperty.ι _).mapIso a)).isEquivalence_functor
  exact Functor.isEquivalence_of_iso (F := T₀.obj m ⋙ H'.obj) (e'.app m)

namespace LevelOne

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {A W : BrTensCat k}

/-- The product algebra of the vector spaces and `A` is free over `A`. -/
theorem isEquivalence_right_productAlg
    (π : BrTensCat.Product (BrTensCat.vect k) A.bop W) :
    ((TwoCells.productAlg π).right ⋙
      Center.forget (TwoCells.productAlg π).carrier).IsEquivalence := by
  obtain ⟨U, ψ, hψ, -, -⟩ := exists_brLeftUnitProduct A.bop
  have : ((Functor.curry.obj U.functor).obj (𝟙_ (BrTensCat.vect k).carrier)).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := 𝟭 A.bop.carrier)
      (NatIso.ofComponents (fun x => (ψ x).symm) fun {x y} f => by
        refine (Iso.eq_inv_comp (ψ x)).2 ?_
        exact (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq (ψ y)).2 (hψ f).symm))
  exact isEquivalence_obj_of_products π.isDeligneKellyProduct U.isDeligneKellyProduct _

/-- The product algebra of `A` and the vector spaces is free over `A`. -/
theorem isEquivalence_left_productAlg
    (π : BrTensCat.Product A (BrTensCat.vect k).bop W) :
    ((TwoCells.productAlg π).left ⋙
      Center.forget (TwoCells.productAlg π).carrier).IsEquivalence := by
  obtain ⟨U, ψ, hψ, -, -⟩ := exists_brLeftUnitProduct A
  have : ((Functor.curry.obj U.functor).obj (𝟙_ (BrTensCat.vect k).carrier)).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := 𝟭 A.carrier)
      (NatIso.ofComponents (fun x => (ψ x).symm) fun {x y} f => by
        refine (Iso.eq_inv_comp (ψ x)).2 ?_
        exact (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq (ψ y)).2 (hψ f).symm))
  exact isEquivalence_obj_of_products (isDeligneKellyProduct_flip π.isDeligneKellyProduct)
    U.isDeligneKellyProduct (𝟙_ (BrTensCat.vect k).carrier)

section Labels

open Reading

variable {S : SubBrTens k} {G : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P₀ : BrTensPresentation S G} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P₀.complete B} {i j : (oneLabels P₀).Bicat C₀} {W : BrTensCat k}

/-- Composing with a base copoint at the unit is an equivalence. -/
theorem isEquivalence_labelComposite_copoint
    (π : BrTensCat.Product j.val.1 (BrTensCat.vect k).bop W) {q : j ⟶ vectObj P₀ C₀}
    (hq : ((oneLabels P₀).label C₀ q).1 = TwoCells.productAlg π) (f : i ⟶ j) :
    ((labelComposite f q).balanced.functor.flip.obj (𝟙_ _)).IsEquivalence := by
  have h : (((oneLabels P₀).label C₀ q).1.left ⋙
      Center.forget ((oneLabels P₀).label C₀ q).1.carrier).IsEquivalence := by
    rw [hq]
    exact isEquivalence_left_productAlg π
  have h' := isEquivalence_fstInclusion h (labelComposite f q)
  exact @Functor.isEquivalence_of_iso _ _ _ _ (fstInclusion (labelComposite f q)) _
    (NatIso.ofComponents (fun _ => Iso.refl _) fun {x y} g => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact (congrArg (_ ≫ ·) (((labelComposite f q).balanced.functor.obj y).map_id _)).trans
        (Category.comp_id _)) h'

/-- Composing with a base point at the unit is an equivalence. -/
theorem isEquivalence_labelComposite_point
    (π : BrTensCat.Product (BrTensCat.vect k) j.val.1.bop W) {p : vectObj P₀ C₀ ⟶ j}
    (hp : ((oneLabels P₀).label C₀ p).1 = TwoCells.productAlg π) (g : j ⟶ i) :
    ((labelComposite p g).balanced.functor.obj (𝟙_ _)).IsEquivalence := by
  have h : (((oneLabels P₀).label C₀ p).1.right ⋙
      Center.forget ((oneLabels P₀).label C₀ p).1.carrier).IsEquivalence := by
    rw [hp]
    exact isEquivalence_right_productAlg π
  have h' := isEquivalence_sndInclusion h (labelComposite p g)
  exact @Functor.isEquivalence_of_iso _ _ _ _ (sndInclusion (labelComposite p g)) _
    (NatIso.ofComponents (fun _ => Iso.refl _) fun {x y} f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact (congrArg (fun t : NatTrans _ _ => t.app x ≫ _)
        ((labelComposite p g).balanced.functor.map_id _)).trans (Category.id_comp _)) h'

end Labels

end LevelOne

end BraidedDualizability

end
