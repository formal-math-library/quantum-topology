/-
Whiskering on the left and composing with the unit of a base point is injective.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.ProductModule
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.UnitSurjectiveSnd

/-!
# Injectivity of the unit under whiskering on the left

Out of a product algebra a 2-morphism is given by its right module category. For a unit free of
rank one on the right and a candidate `p` on which `Y` acts freely on the unit, the right module
category of `t` is that of `η ≫ p ◁ t`, restricted along the inclusion of the second factor.

* `BraidedDualizability.LevelOne.rightLinearRestrict`: restriction of a linear functor.
* `BraidedDualizability.LevelOne.twoClass_eq_productAlg`: classes out of a product algebra with
  equivalent right module categories are equal.
* `BraidedDualizability.LevelOne.injective_unit_whiskerLeft`: the injectivity.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory PrTensor
open HigherCat HigherCat.NUpleSimplicialSpace

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxRightLinear Functor.OplaxMonoidal

namespace BraidedDualizability.LevelOne

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

section Restrict

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {W : Type u₂} [Category.{v₂} W] [MonoidalCategory W] (U : X ⥤ W) [U.Monoidal]
  {M : Type u₃} [Category.{v₃} M] [MonoidalRightAction W M]
  {N : Type u₄} [Category.{v₄} N] [MonoidalRightAction W N] (F : M ⥤ N) [F.RightLinear W]

/-- A linear functor is linear for the actions restricted along a monoidal functor. -/
@[instance_reducible]
def rightLinearRestrict :
    letI := Canon.restrictRightAction U M
    letI := Canon.restrictRightAction U N
    F.RightLinear X :=
  letI := Canon.restrictRightAction U M
  letI := Canon.restrictRightAction U N
  TensorCat.rightLinearOfLineator F
    (fun m x => (Functor.RightLinear.μᵣIso F m (U.obj x)).symm)
    (fun m {x x'} f => δᵣ_naturality_right F m (U.map f))
    (fun g x => δᵣ_naturality_left F g (U.obj x))
    (fun m x x' => by
      change δᵣ F m (U.obj (x ⊗ x')) ≫ F.obj m ⊴ᵣ δ U x x' ≫
          (αᵣ (F.obj m) (U.obj x) (U.obj x')).hom =
        F.map (m ⊴ᵣ δ U x x' ≫ (αᵣ m (U.obj x) (U.obj x')).hom) ≫
          δᵣ F (m ⊙ᵣ U.obj x) (U.obj x') ≫ δᵣ F m (U.obj x) ⊵ᵣ U.obj x'
      rw [F.map_comp, Category.assoc, ← δᵣ_associativity, δᵣ_naturality_right_assoc])
    (fun m => by
      change δᵣ F m (U.obj (𝟙_ X)) ≫ F.obj m ⊴ᵣ η U ≫ (ρᵣ (F.obj m)).hom =
        F.map (m ⊴ᵣ η U ≫ (ρᵣ m).hom)
      rw [F.map_comp, ← δᵣ_naturality_right_assoc, δᵣ_unitality_hom])

end Restrict

variable {k : Type u} [Field k] {S : SubBrTens k} (hS : S.IsBrFus)
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)

include hS

/-- Two cells out of a product algebra with equivalent right module categories have one class. -/
theorem twoClass_eq_productAlg {X Y : S.Obj} {W : BrTensCat k}
    (π : BrTensCat.Product X.1 Y.1.bop W) {C D : S.One X Y}
    (hC : C.1 = TwoCells.productAlg π) {M N : S.Two C D} (Φ : M.1.carrier ⥤ N.1.carrier)
    [Φ.IsEquivalence] [Φ.RightLinear D.1.carrier] (hΦ : IsCocontinuousLinear k Φ) :
    Reading.twoClass P M = Reading.twoClass P N := by
  obtain ⟨C, hC'⟩ := C
  subst hC
  obtain ⟨F, hF⟩ := exists_hom_productAlg π (M := M.1) (N := N.1) Φ hΦ
  exact twoClass_eq_of_hom hS P M N
    ⟨F, (congrArg Functor.IsEquivalence hF :).mpr ‹Φ.IsEquivalence›⟩

/-- A cell out of the product algebra is recovered from the unit followed by its whiskering. -/
theorem twoClass_eq_of_whiskerLeft_composite {Y : S.Obj} {W : BrTensCat k}
    (π : BrTensCat.Product Y.1 (BrTensCat.vect k).bop W)
    {C D : S.One Y ⟨BrTensCat.vect k, S.obj_vect⟩} (hC : C.1 = TwoCells.productAlg π)
    {Cp : S.One ⟨BrTensCat.vect k, S.obj_vect⟩ Y}
    (hp : (Cp.1.right ⋙ Center.forget Cp.1.carrier).IsEquivalence)
    {EP ED : S.One ⟨BrTensCat.vect k, S.obj_vect⟩ ⟨BrTensCat.vect k, S.obj_vect⟩}
    (cP : CentralAlg.Composite Cp.1 C.1 EP.1) (cD : CentralAlg.Composite Cp.1 D.1 ED.1)
    (M : S.Two ⟨CentralAlg.regular (BrTensCat.vect k), S.one_regular S.obj_vect⟩ EP)
    (m : M.1.carrier)
    (hm : ((MonoidalRightAction.curriedAction EP.1.carrier M.1.carrier).flip.obj m).IsEquivalence)
    {J₁ J₂ : S.Two C D} {Q₁ Q₂ : S.Two EP ED}
    {R₁ R₂ : S.Two ⟨CentralAlg.regular (BrTensCat.vect k), S.one_regular S.obj_vect⟩ ED}
    (h₁ : CenteredBimod.HComposite (CenteredBimod.regular Cp.1) J₁.1 cP cD Q₁.1)
    (h₂ : CenteredBimod.HComposite (CenteredBimod.regular Cp.1) J₂.1 cP cD Q₂.1)
    (c₁ : CenteredBimod.Composite M.1 Q₁.1 R₁.1) (c₂ : CenteredBimod.Composite M.1 Q₂.1 R₂.1)
    (h : Reading.twoClass P R₁ = Reading.twoClass P R₂) :
    Reading.twoClass P J₁ = Reading.twoClass P J₂ := by
  obtain ⟨C, hC'⟩ := C
  subst hC
  have hδ := isCocontinuousLinear_sndInclusion cD
  obtain ⟨e⟩ := TwoCells.nonempty_pairExtension_productAlg π D.1
  have hN (R : S.Two ⟨CentralAlg.regular (BrTensCat.vect k), S.one_regular S.obj_vect⟩ ED) :
      IsFiniteSemisimple k
        (TensBridge.restrictRight (sndInclusion cD) hδ R.1.toBimodCatB).carrier :=
    (hS.2.2.2.1 R.1).1 R.2
  let T (R : S.Two ⟨CentralAlg.regular (BrTensCat.vect k), S.one_regular S.obj_vect⟩ ED) :
      S.Two (⟨TwoCells.productAlg π, hC'⟩ : S.One Y ⟨BrTensCat.vect k, S.obj_vect⟩) D :=
    ⟨moduleCell e (TensBridge.restrictRight (sndInclusion cD) hδ R.1.toBimodCatB),
      two_moduleCell e (TensBridge.restrictRight (sndInclusion cD) hδ R.1.toBimodCatB) hS Y.2
        S.obj_vect D.2 (hN R)⟩
  have key : ∀ {J : S.Two (⟨TwoCells.productAlg π, hC'⟩ :
      S.One Y ⟨BrTensCat.vect k, S.obj_vect⟩) D} {Q : S.Two EP ED}
      {R : S.Two ⟨CentralAlg.regular (BrTensCat.vect k), S.one_regular S.obj_vect⟩ ED},
      CenteredBimod.HComposite (CenteredBimod.regular Cp.1) J.1 cP cD Q.1 →
        CenteredBimod.Composite M.1 Q.1 R.1 →
          Reading.twoClass P J = Reading.twoClass P (T R) := by
    intro J Q R h c
    let one : (CenteredBimod.regular Cp.1).carrier := 𝟙_ Cp.1.carrier
    let G₁ : J.1.carrier ⥤ Q.1.carrier := h.functor.functor.obj one
    have : G₁.IsEquivalence := isEquivalence_hcomposite_snd hp h
    let r := hcompositeSndRightLinearOver h one
    let : MonoidalRightAction D.1.carrier Q.1.carrier :=
      Canon.restrictRightAction (sndInclusion cD) Q.1.carrier
    let : MonoidalRightAction D.1.carrier R.1.carrier :=
      Canon.restrictRightAction (sndInclusion cD) R.1.carrier
    let : G₁.RightLinear D.1.carrier :=
      TensorCat.rightLinearOfLineator G₁ r.iso (fun y _ _ f => r.naturality_right y f)
        (fun g x => r.naturality_left g x) (fun y x x' => r.associativity y x x')
        (fun y => r.unitality y)
    let G₂ : Q.1.carrier ⥤ R.1.carrier := c.toComposite.functor.functor.obj m
    have := Q.1.toBimodCatB.isLocallyPresentable
    have : G₂.IsEquivalence :=
      isEquivalence_obj_generator c.toComposite.isRelativeDeligneKellyProduct
        M.1.toBimodCatB.rightAction_bilinear Q.1.toBimodCatB.leftAction_bilinear m
    let : G₂.RightLinear ED.1.carrier := c.toComposite.rightLinear m
    let : G₂.RightLinear D.1.carrier := rightLinearRestrict (sndInclusion cD) G₂
    let Φ : J.1.carrier ⥤ (T R).1.carrier := G₁ ⋙ G₂
    let : Φ.RightLinear D.1.carrier := TensorCat.rightLinearComp G₁ G₂
    have : Φ.IsEquivalence := inferInstanceAs (G₁ ⋙ G₂).IsEquivalence
    exact twoClass_eq_productAlg hS P π rfl Φ
      ((h.isRelativeDeligneKellyProduct.isCocontinuousBilinear.1 one).comp k
        (c.toComposite.isRelativeDeligneKellyProduct.isCocontinuousBilinear.1 m))
  rw [key h₁ c₁, key h₂ c₂]
  obtain ⟨f⟩ := exists_equivalence_of_twoClass_eq P h
  let F : R₁.1.carrier ⥤ R₂.1.carrier := f.hom.toHom.toBimoduleFunctor.toFunctor
  have : F.IsEquivalence := isEquivalence_toFunctor f
  let : F.RightLinear ED.1.carrier := f.hom.toHom.toBimoduleFunctor.rightLinear
  let Φ : (T R₁).1.carrier ⥤ (T R₂).1.carrier := F
  let : Φ.RightLinear D.1.carrier := rightLinearRestrict (sndInclusion cD) F
  have : Φ.IsEquivalence := inferInstanceAs F.IsEquivalence
  exact twoClass_eq_productAlg hS P π rfl Φ
    ⟨f.hom.toHom.toBimoduleFunctor.isRightExactLinear.1,
      f.hom.toHom.toBimoduleFunctor.isRightExactLinear.2.1, f.hom.toHom.preservesColimits⟩

variable {B : Type u'} [Bicategory.{w, w'} B] (C₀ : Reading.Comparison P.complete B)

open Reading in
/-- At a base point with a free candidate and a unit free of rank one on the right, whiskering on
the left by the candidate and composing with the unit is injective. -/
theorem injective_unit_whiskerLeft {j : (oneLabels P).Bicat C₀} {W : BrTensCat k}
    (π : BrTensCat.Product j.val.1 (BrTensCat.vect k).bop W) {p : vectObj P C₀ ⟶ j}
    (hp : (((oneLabels P).label C₀ p).1.right ⋙
      Center.forget ((oneLabels P).label C₀ p).1.carrier).IsEquivalence)
    {q : j ⟶ vectObj P C₀} (hq : ((oneLabels P).label C₀ q).1 = TwoCells.productAlg π)
    {η : 𝟙 (vectObj P C₀) ⟶ p ≫ q} (hη : HasRightGenerator P η) (D : j ⟶ vectObj P C₀) :
    Function.Injective fun t : q ⟶ D => η ≫ p ◁ t := by
  intro t₁ t₂ ht
  obtain ⟨M, rfl, m, hm⟩ := hη
  obtain ⟨J₁, rfl⟩ := exists_twoMor_eq P t₁
  obtain ⟨J₂, rfl⟩ := exists_twoMor_eq P t₂
  obtain ⟨Q₁, ⟨h₁⟩, hQ₁⟩ := exists_whiskerLeft P C₀ p J₁
  obtain ⟨Q₂, ⟨h₂⟩, hQ₂⟩ := exists_whiskerLeft P C₀ p J₂
  change twoMor P C₀ M ≫ p ◁ twoMor P C₀ J₁ = twoMor P C₀ M ≫ p ◁ twoMor P C₀ J₂ at ht
  rw [hQ₁, hQ₂] at ht
  have h := ((twoMor_comp P (M := M) (N := Q₁) (twoComposite M Q₁).2).symm.trans ht).trans
    (twoMor_comp P (M := M) (N := Q₂) (twoComposite M Q₂).2)
  exact congrArg ((oneLabels P).cell C₀) (twoClass_eq_of_whiskerLeft_composite hS P π hq hp
    (oneComposite S ((oneLabels P).label C₀ p) ((oneLabels P).label C₀ q)).2
    (oneComposite S ((oneLabels P).label C₀ p) ((oneLabels P).label C₀ D)).2 M m hm
    (J₁ := J₁) (J₂ := J₂) h₁ h₂ (twoComposite M Q₁).2 (twoComposite M Q₂).2
    (congrArg ((oneLabels P).cellHom C₀) h))

end BraidedDualizability.LevelOne

end
