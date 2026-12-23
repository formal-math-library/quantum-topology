import Canon.BraidedDualizability.Invertible
import Canon.Lemmas.BraidedDualizability.AlgebraUnitEnd
import Canon.Lemmas.BraidedDualizability.UnitEndScalar
import Canon.Lemmas.BraidedDualizability.UnitEndTransfer
import Canon.Lemmas.PrTensor.UnitFunctor

/-!
# The unit object of an invertible braided tensor category

An object `P` of the Morita 4-category that is equivalent to the vector spaces has only scalars as
endomorphisms of its unit and a cocontinuous linear functor to the vector spaces that does not
vanish there. If `P` is the product of `X` and `Y`, restricting that functor to `Y` gives a
functor from the product back to `X`, so an endomorphism of the unit of `X` that dies in `P` is
zero: the endomorphisms of the unit of an invertible object are the scalars.

## Main results

* `HigherFusion.unit_eq_smul_id_of_isInvertibleObject`
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor BraidedDualizability
open PrTensorLemmas (unitFunctor isIso_η_unitFunctor unitFunctorOplaxMonoidal)

noncomputable section

namespace HigherFusion

variable {k : Type u} [Field k] {S : SubBrTens k}

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
    CentralAlg.Composite.monoidal
  unitFunctorOplaxMonoidal

/-- An object equivalent to the vector spaces has scalar endomorphisms of the unit and a
functor to the vector spaces that does not vanish at the unit. -/
theorem unit_of_isEquivalentObject_vect {P : S.Obj}
    (h : IsEquivalentObject S P ⟨BrTensCat.vect k, S.obj_vect⟩) :
    (∀ s : 𝟙_ P.1.carrier ⟶ 𝟙_ P.1.carrier, ∃ z : k, s = z • 𝟙 (𝟙_ P.1.carrier)) ∧
      ∃ L : P.1.carrier ⥤ ModuleCat.{u} k,
        IsCocontinuousLinear k L ∧ ¬ IsZero (L.obj (𝟙_ P.1.carrier)) := by
  obtain ⟨C, D, E, F, ⟨cE⟩, ⟨_, _, _, _, ⟨cQ⟩, ⟨e, -, -⟩, ⟨cQ'⟩, ⟨e', -, -⟩⟩, ⟨cF⟩,
    ⟨_, _, _, _, -, -, ⟨cG⟩, ⟨eG, -, -⟩⟩⟩ := h
  refine ⟨fun s => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := exists_smul_of_composites cE cF s
      (functor_map_eq_of_invertible cQ e (regular_map_unit_left_eq_right s)) cG eG
    have hC := C.1.isCocontinuousBilinear.1 (𝟙_ P.1.carrier)
    have := hC.1
    have h0 : (C.1.functor.map (Prod.mkHom (𝟙 (𝟙_ P.1.carrier))
        (0 : 𝟙_ (BrTensCat.vect k).bop.carrier ⟶ 𝟙_ (BrTensCat.vect k).bop.carrier))).f = 0 :=
      ((Functor.curry.obj (C.1.functor ⋙ Center.forget C.1.carrier)).obj _).map_zero _ _
    exact ⟨z, sub_eq_zero.1 (eq_zero_of_regular (functor_map_eq_zero_of_invertible cQ' e'
      (functor_map_eq_zero_composite_left cE (hz.trans h0.symm) (functor_map_mkHom_zero D.1 _))))⟩
  · obtain ⟨W, hW, hW1⟩ := exists_functor_not_isZero_of_invertible cG eG
    let d₁ : D.1.carrier := (D.1.right.obj (𝟙_ P.1.bop.carrier)).1
    let A : P.1.carrier ⥤ C.1.carrier :=
      (Functor.curry.obj (C.1.functor ⋙ Center.forget C.1.carrier)).flip.obj
        (𝟙_ (BrTensCat.vect k).bop.carrier)
    refine ⟨A ⋙ cF.balanced.functor.obj d₁ ⋙ W, (C.1.isCocontinuousBilinear.2 _).comp k
      ((cF.isRelativeDeligneKellyProduct.isCocontinuousBilinear.1 d₁).comp k hW),
      fun h => hW1 (h.of_iso (W.mapIso
        (Functor.Monoidal.εIso (Functor.uncurry.obj cF.balanced.functor) ≪≫
          (Functor.uncurry.obj cF.balanced.functor).mapIso
            (Iso.prod ((Center.forget D.1.carrier).mapIso (Functor.Monoidal.εIso D.1.functor))
              ((Center.forget C.1.carrier).mapIso (Functor.Monoidal.εIso C.1.functor))))))⟩

/-- A morphism that dies in a product with a nonzero vector space is zero, when the other factor
is read through a cocontinuous linear functor that does not vanish at the unit. -/
theorem eq_zero_of_product_map_eq_zero {X Y P : BrTensCat k} (T : BrTensCat.Product X Y P)
    {G : Y.carrier ⥤ ModuleCat.{u} k} (hG : IsCocontinuousLinear k G)
    (hG₁ : ¬ IsZero (G.obj (𝟙_ Y.carrier))) (t : 𝟙_ X.carrier ⟶ 𝟙_ X.carrier)
    (ht : T.functor.map (Prod.mkHom t (𝟙 (𝟙_ Y.carrier))) = 0) : t = 0 := by
  have := X.isPrTensor.locallyPresentable
  have := X.isPrTensor.monoidalPreadditiveB
  have := X.isPrTensor.monoidalLinear
  have := X.isPrTensor.preservesColimits_tensorLeft
  have := X.isPrTensor.preservesColimits_tensorRight
  have : HasColimitsOfSize.{u, u} X.carrier :=
    PrTensorLemmas.hasColimits_of_isLocallyPresentable X.isPrTensor.locallyPresentable
  have : HasCoproducts.{u} X.carrier := fun _ => inferInstance
  let J : Y.carrier ⥤ X.carrier := G ⋙ unitFunctor k X.carrier
  let B : X.carrier ⥤ Y.carrier ⥤ X.carrier := (J ⋙ curriedTensor X.carrier).flip
  have hJ : IsCocontinuousLinear k J := hG.comp k ⟨inferInstance, inferInstance, inferInstance⟩
  have hB : IsCocontinuousBilinear k B :=
    ⟨fun x => hJ.comp k (G := tensorRight x) ⟨inferInstance, inferInstance, inferInstance⟩,
      fun y => (⟨inferInstance, inferInstance, inferInstance⟩ :
        IsCocontinuousLinear k (tensorLeft (J.obj y)))⟩
  have hU := T.isDeligneKellyProduct
  have := hU.isEquivalence X.carrier
  let R := postcompBilinear k X.carrier (Functor.curry.obj T.functor) hU.isCocontinuousBilinear
  let H := R.objPreimage ⟨B, hB⟩
  let i : (R.obj H).obj ≅ B := (ObjectProperty.ι _).mapIso (R.objObjPreimageIso ⟨B, hB⟩)
  have hn := congr_app (i.hom.naturality t) (𝟙_ Y.carrier)
  have h0 : ((R.obj H).obj.map t).app (𝟙_ Y.carrier) = 0 := by
    have := H.property.1
    change H.obj.map (T.functor.map (Prod.mkHom t (𝟙 _))) = 0
    rw [ht, Functor.map_zero]
  have hz : J.obj (𝟙_ Y.carrier) ◁ t = 0 := by
    rw [NatTrans.comp_app, NatTrans.comp_app, h0, zero_comp] at hn
    exact (cancel_epi ((i.hom.app _).app _)).1 (hn.symm.trans comp_zero.symm)
  obtain ⟨v, l, hvl⟩ := exists_retract_of_not_isZero hG₁
  let U := unitFunctor k X.carrier
  let := unitFunctorOplaxMonoidal k X.carrier
  have := isIso_η_unitFunctor k X.carrier
  let p : J.obj (𝟙_ Y.carrier) ⟶ 𝟙_ X.carrier := U.map l ≫ Functor.OplaxMonoidal.η U
  let q : 𝟙_ X.carrier ⟶ J.obj (𝟙_ Y.carrier) := inv (Functor.OplaxMonoidal.η U) ≫ U.map v
  have hqp : q ≫ p = 𝟙 _ := by
    simp only [p, q, Category.assoc, ← Functor.map_comp_assoc, hvl]
    simp
  have h1 : 𝟙_ X.carrier ◁ t = 0 := by
    calc 𝟙_ X.carrier ◁ t = (q ≫ p) ▷ _ ≫ 𝟙_ X.carrier ◁ t := by rw [hqp]; simp
      _ = q ▷ _ ≫ J.obj (𝟙_ Y.carrier) ◁ t ≫ p ▷ _ := by
        rw [comp_whiskerRight, Category.assoc, ← whisker_exchange]
      _ = 0 := by rw [hz, zero_comp, comp_zero]
  rw [← cancel_epi (λ_ (𝟙_ X.carrier)).hom, ← leftUnitor_naturality, h1, zero_comp, comp_zero]

/-- **The unit of an invertible object**: it is nonzero and its endomorphisms are scalars. -/
theorem unit_eq_smul_id_of_isInvertibleObject {X : S.Obj} (h : IsInvertibleObject S X) :
    ¬ IsZero (𝟙_ X.1.carrier) ∧
      ∀ t : 𝟙_ X.1.carrier ⟶ 𝟙_ X.1.carrier, ∃ z : k, t = z • 𝟙 (𝟙_ X.1.carrier) := by
  obtain ⟨Y, P, ⟨T⟩, hP⟩ := h
  obtain ⟨hs, L, hL, hL₁⟩ := unit_of_isEquivalentObject_vect hP
  have := hL.1
  have hT := T.isDeligneKellyProduct.isCocontinuousBilinear
  refine ⟨fun h0 => hL₁ (L.map_isZero (IsZero.of_iso ?_ (Functor.Monoidal.εIso T.functor))),
    fun t => ?_⟩
  · have := (hT.2 (𝟙_ Y.1.carrier)).1
    exact ((Functor.curry.obj T.functor).flip.obj (𝟙_ Y.1.carrier)).map_isZero h0
  let e := Functor.Monoidal.εIso T.functor
  let φ := TensorCat.unitEndMap T.functor (Prod.mkHom t (𝟙 (𝟙_ Y.1.carrier)))
  obtain ⟨z, hz⟩ := hs φ
  refine ⟨z, sub_eq_zero.1 (eq_zero_of_product_map_eq_zero T ((hT.1 (𝟙_ X.1.carrier)).comp k hL)
    (fun h0 => hL₁ (h0.of_iso (L.mapIso e))) _ ?_)⟩
  have h1 : TensorCat.unitEndMap T.functor (Prod.mkHom (t - z • 𝟙 _) (𝟙 (𝟙_ Y.1.carrier))) = 0 :=
    (unitEndMap_sub_smul_of_linear_left T.functor (hT.2 _) t z).trans (sub_eq_zero.2 hz)
  simp only [TensorCat.unitEndMap] at h1
  rw [← cancel_epi (Functor.LaxMonoidal.ε T.functor),
    ← cancel_mono (Functor.OplaxMonoidal.η T.functor), Category.assoc]
  simpa using h1

end HigherFusion
