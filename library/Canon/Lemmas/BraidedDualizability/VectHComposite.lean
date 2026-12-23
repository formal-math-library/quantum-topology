/-
Horizontal composites along the vector spaces of bimodule categories free of rank one.
-/
import Canon.Lemmas.BraidedDualizability.VectRelativeProduct
import Canon.Lemmas.PrTensor.DeligneKellyPrecomp
import Canon.Lemmas.PrTensor.RigidBrTensClosure
import Canon.PrTensor.HComposite

/-!
# Free bimodule categories composed along the vector spaces

A horizontal composite along the vector spaces of bimodule categories with left generators `m`
and `n` has the left generator `m ⊠ n`; the same holds for right generators.

* `BraidedDualizability.hcomposite_left_generator`, `hcomposite_right_generator`.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

section Product

variable {k : Type u} [Field k]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
variable {M' : Type (u + 1)} [Category.{u} M'] [Preadditive M'] [Linear k M']
variable {N' : Type (u + 1)} [Category.{u} N'] [Preadditive N'] [Linear k N']
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]

/-- A cocontinuous linear functor between two Deligne–Kelly products that comes from
equivalences of the factors is an equivalence. -/
theorem isEquivalence_of_deligneKellyProduct {T : M ⥤ N ⥤ P} (hT : IsDeligneKellyProduct k T)
    {U : M' ⥤ N' ⥤ Q} (hU : IsDeligneKellyProduct k U) {a : M ⥤ M'} [a.IsEquivalence]
    (ha : IsCocontinuousLinear k a) {b : N ⥤ N'} [b.IsEquivalence]
    (hb : IsCocontinuousLinear k b) {F : P ⥤ Q} (hF : IsCocontinuousLinear k F)
    (i : T ⋙ (Functor.whiskeringRight N P Q).obj F ≅
      a ⋙ U ⋙ (Functor.whiskeringLeft N N' Q).obj b) :
    F.IsEquivalence := by
  have : a.asEquivalence.functor.Additive := ha.1
  have : a.asEquivalence.functor.Linear k := ha.2.1
  have : b.asEquivalence.functor.Additive := hb.1
  have : b.asEquivalence.functor.Linear k := hb.2.1
  have := hU.isLocallyPresentable
  have := hT.isLocallyPresentable
  let hV := hU.precomp_equivalence a.asEquivalence b.asEquivalence
  let V := a ⋙ U ⋙ (Functor.whiskeringLeft N N' Q).obj b
  have : (postcompBilinear k P V hV.isCocontinuousBilinear).IsEquivalence := hV.isEquivalence P
  have : (postcompBilinear k Q V hV.isCocontinuousBilinear).IsEquivalence := hV.isEquivalence Q
  have := hT.isEquivalence P
  let Φ := postcompBilinear k P V hV.isCocontinuousBilinear
  let G := Φ.objPreimage ⟨T, hT.isCocontinuousBilinear⟩
  let j : V ⋙ (Functor.whiskeringRight N Q P).obj G.obj ≅ T :=
    (cocontinuousBilinear k M N P).ι.mapIso (Φ.objObjPreimageIso _)
  have hG := G.property
  let u : (⟨F ⋙ G.obj, hF.comp k hG⟩ : (cocontinuousLinear k P P).FullSubcategory) ≅
      ⟨𝟭 P, isCocontinuousLinear_id k⟩ :=
    (postcompBilinear k P T hT.isCocontinuousBilinear).preimageIso
      (ObjectProperty.isoMk _ (Functor.isoWhiskerRight i
        ((Functor.whiskeringRight N Q P).obj G.obj) ≪≫ j))
  let v : (⟨G.obj ⋙ F, hG.comp k hF⟩ : (cocontinuousLinear k Q Q).FullSubcategory) ≅
      ⟨𝟭 Q, isCocontinuousLinear_id k⟩ :=
    (postcompBilinear k Q V hV.isCocontinuousBilinear).preimageIso
      (ObjectProperty.isoMk _ (Functor.isoWhiskerRight j
        ((Functor.whiskeringRight N P Q).obj F) ≪≫ i))
  exact (CategoryTheory.Equivalence.mk F G.obj ((cocontinuousLinear k P P).ι.mapIso u).symm
    ((cocontinuousLinear k Q Q).ι.mapIso v)).isEquivalence_functor

end Product

variable {k : Type u} [Field k] {A B : BrTensCat k}

variable {C₁ D₁ : CentralAlg A (BrTensCat.vect k)} {C₂ D₂ : CentralAlg (BrTensCat.vect k) B}
  {CC DD : CentralAlg A B} {M : CenteredBimod C₁ D₁} {N : CenteredBimod C₂ D₂}
  {cC : CentralAlg.Composite C₁ C₂ CC} {cD : CentralAlg.Composite D₁ D₂ DD}
  {Q : CenteredBimod CC DD}

/-- The functor of a composite along the vector spaces is a Deligne–Kelly product. -/
theorem isDeligneKellyProduct_composite (c : CentralAlg.Composite C₁ C₂ CC) :
    IsDeligneKellyProduct k c.balanced.functor :=
  let : MonoidalRightAction (ModuleCat.{u} k) C₁.carrier := CentralAlg.rightAction C₁
  let : MonoidalLeftAction (ModuleCat.{u} k) C₂.carrier := CentralAlg.leftAction C₂
  isDeligneKellyProduct_of_isRelativeDeligneKellyProduct (k := k) c.isRelativeDeligneKellyProduct
    (fun x => C₁.isCocontinuousLinear_right_forget.comp k
      (C₁.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.1 x))
    (fun y => (PrTensorLemmas.isCocontinuousLinear_left_forget C₂).comp k
      (C₂.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.2 y))

/-- The functor of a horizontal composite along the vector spaces is a Deligne–Kelly product. -/
theorem isDeligneKellyProduct_hcomposite (c : CenteredBimod.HComposite M N cC cD Q) :
    IsDeligneKellyProduct k c.functor.functor :=
  let : MonoidalRightAction (ModuleCat.{u} k) M.carrier := CenteredBimod.rightAction M
  let : MonoidalLeftAction (ModuleCat.{u} k) N.carrier := CenteredBimod.leftAction N
  isDeligneKellyProduct_of_isRelativeDeligneKellyProduct (k := k) c.isRelativeDeligneKellyProduct
    (fun x => D₁.isCocontinuousLinear_right_forget.comp k
      (M.toBimodCatB.rightAction_bilinear.2 x))
    (fun y => (PrTensorLemmas.isCocontinuousLinear_left_forget C₂).comp k
      (N.toBimodCatB.leftAction_bilinear.2 y))

/-- Left generators of the factors of a horizontal composite along the vector spaces give a left
generator. -/
theorem hcomposite_left_generator (c : CenteredBimod.HComposite M N cC cD Q) (m : M.carrier)
    [((MonoidalLeftAction.curriedAction C₁.carrier M.carrier).flip.obj m).IsEquivalence]
    (n : N.carrier)
    [((MonoidalLeftAction.curriedAction C₂.carrier N.carrier).flip.obj n).IsEquivalence] :
    ((MonoidalLeftAction.curriedAction CC.carrier Q.carrier).flip.obj
      ((c.functor.functor.obj m).obj n)).IsEquivalence := by
  refine isEquivalence_of_deligneKellyProduct (isDeligneKellyProduct_composite cC)
    (isDeligneKellyProduct_hcomposite c) (M.toBimodCatB.leftAction_bilinear.2 m) (N.toBimodCatB.leftAction_bilinear.2 n)
    (Q.toBimodCatB.leftAction_bilinear.2 _) ?_
  refine NatIso.ofComponents (fun c₁ => NatIso.ofComponents
    (fun c₂ => (c.leftIso c₁ c₂ m n).symm) fun {c₂ c₂'} f => ?_) fun {c₁ c₁'} f => ?_
  · have h := c.leftIso_naturality (𝟙 c₁) f (𝟙 m) (𝟙 n)
    simp at h
    refine (Iso.comp_inv_eq _).2 ?_
    rw [Category.assoc]
    refine (Iso.eq_inv_comp _).2 ?_
    exact h.symm
  · ext c₂
    have h := c.leftIso_naturality f (𝟙 c₂) (𝟙 m) (𝟙 n)
    simp at h
    change ((cC.balanced.functor.map f).app c₂ ⊵ₗ (c.functor.functor.obj m).obj n) ≫
        (c.leftIso c₁' c₂ m n).inv =
      (c.leftIso c₁ c₂ m n).inv ≫ (c.functor.functor.map (f ⊵ₗ m)).app (c₂ ⊙ₗ n)
    refine (Iso.comp_inv_eq _).2 ?_
    rw [Category.assoc]
    refine (Iso.eq_inv_comp _).2 ?_
    exact h.symm

/-- Right generators of the factors of a horizontal composite along the vector spaces give a
right generator. -/
theorem hcomposite_right_generator (c : CenteredBimod.HComposite M N cC cD Q) (m : M.carrier)
    [((MonoidalRightAction.curriedAction D₁.carrier M.carrier).flip.obj m).IsEquivalence]
    (n : N.carrier)
    [((MonoidalRightAction.curriedAction D₂.carrier N.carrier).flip.obj n).IsEquivalence] :
    ((MonoidalRightAction.curriedAction DD.carrier Q.carrier).flip.obj
      ((c.functor.functor.obj m).obj n)).IsEquivalence := by
  refine isEquivalence_of_deligneKellyProduct (isDeligneKellyProduct_composite cD)
    (isDeligneKellyProduct_hcomposite c) (M.toBimodCatB.rightAction_bilinear.2 m)
    (N.toBimodCatB.rightAction_bilinear.2 n) (Q.toBimodCatB.rightAction_bilinear.2 _) ?_
  refine NatIso.ofComponents (fun d₁ => NatIso.ofComponents
    (fun d₂ => (c.rightIso m n d₁ d₂).symm) fun {d₂ d₂'} f => ?_) fun {d₁ d₁'} f => ?_
  · have h := c.rightIso_naturality (𝟙 m) (𝟙 n) (𝟙 d₁) f
    simp at h
    refine (Iso.comp_inv_eq _).2 ?_
    rw [Category.assoc]
    refine (Iso.eq_inv_comp _).2 ?_
    exact h.symm
  · ext d₂
    have h := c.rightIso_naturality (𝟙 m) (𝟙 n) f (𝟙 d₂)
    simp at h
    change ((c.functor.functor.obj m).obj n ⊴ᵣ (cD.balanced.functor.map f).app d₂) ≫
        (c.rightIso m n d₁' d₂).inv =
      (c.rightIso m n d₁ d₂).inv ≫ (c.functor.functor.map (m ⊴ᵣ f)).app (n ⊙ᵣ d₂)
    refine (Iso.comp_inv_eq _).2 ?_
    rw [Category.assoc]
    refine (Iso.eq_inv_comp _).2 ?_
    exact h.symm

end BraidedDualizability
