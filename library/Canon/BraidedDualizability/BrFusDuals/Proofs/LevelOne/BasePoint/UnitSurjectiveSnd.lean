/-
Cells out of the identity of the vector spaces factor through the unit, whiskered on the left.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.CounitInclusionSnd
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.Lift
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.ModuleCell
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.VectCells
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Whiskers
import Canon.Lemmas.BraidedDualizability.FreeRelativeProduct
import Canon.Lemmas.PrTensor.CompositeUnit
import Canon.Lemmas.TensorCat.LineatorComp

/-!
# Surjectivity of the unit under whiskering on the left

Let `q` be the product algebra of `Y` and the vector spaces, back from `Y`, let `p` go to `Y` with
`Y` acting on it freely on the unit, and let `η` be a 2-morphism from the identity of the vector
spaces to the composite, free of rank one on the right. Then every 2-morphism from the identity to
a composite `p ≫ D` is `η` followed by one whiskered on the left by `p`.

* `BraidedDualizability.LevelOne.isEquivalence_sndInclusion`,
  `isEquivalence_hcomposite_snd`: the equivalences.
* `BraidedDualizability.LevelOne.exists_two_whiskerLeft_composite`: the statement for cells.
* `BraidedDualizability.LevelOne.surjective_unit_whiskerLeft`: the statement in the bicategory.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory PrTensor
open HigherCat HigherCat.NUpleSimplicialSpace

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.LevelOne

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {k : Type u} [Field k]

section Free

variable {A₁ A₂ A₃ : BrTensCat k} {C₁ : CentralAlg A₁ A₂}
  (hp : (C₁.right ⋙ Center.forget C₁.carrier).IsEquivalence)

include hp

/-- The first factor is free on the unit over the middle braided tensor category. -/
theorem isEquivalence_rightAction_unit :
    ((MonoidalRightAction.curriedAction A₂.carrier C₁.carrier).flip.obj
      (𝟙_ C₁.carrier)).IsEquivalence :=
  @Functor.isEquivalence_of_iso _ _ _ _ _ _
    (Functor.isoWhiskerLeft (C₁.right ⋙ Center.forget C₁.carrier)
      (leftUnitorNatIso C₁.carrier).symm :) hp

/-- The inclusion of the second factor into a composite with a free one is an equivalence. -/
theorem isEquivalence_sndInclusion {C₂ : CentralAlg A₂ A₃} {CC : CentralAlg A₁ A₃}
    (c : CentralAlg.Composite C₁ C₂ CC) : (sndInclusion c).IsEquivalence := by
  have := C₁.toTensCat.isPrTensor.locallyPresentable
  have := C₂.toTensCat.isPrTensor.locallyPresentable
  have := isEquivalence_rightAction_unit hp
  have := isEquivalence_obj_generator c.isRelativeDeligneKellyProduct
    ⟨fun x => C₁.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.2 _,
      fun x => (CentralAlg.isCocontinuousLinear_right_forget C₁).comp k
        (C₁.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.1 x)⟩
    ⟨fun x => C₂.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.1 _,
      fun x => (PrTensorLemmas.isCocontinuousLinear_left_forget C₂).comp k
        (C₂.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.2 x)⟩ (𝟙_ C₁.carrier)
  exact Functor.isEquivalence_of_iso
    (NatIso.ofComponents (F := c.balanced.functor.obj (𝟙_ C₁.carrier))
      (G := sndInclusion c) (fun _ => Iso.refl _) fun {x y} f => by
      change (c.balanced.functor.obj (𝟙_ C₁.carrier)).map f ≫ 𝟙 _ =
        𝟙 _ ≫ ((c.balanced.functor.map (𝟙 (𝟙_ C₁.carrier))).app x ≫
          (c.balanced.functor.obj (𝟙_ C₁.carrier)).map f)
      simp)

/-- A cell paired with the unit of the regular cell of a free factor is the whiskered cell. -/
theorem isEquivalence_hcomposite_snd {C₂ D₂ : CentralAlg A₂ A₃} {CC DD : CentralAlg A₁ A₃}
    {N : CenteredBimod C₂ D₂} {cC : CentralAlg.Composite C₁ C₂ CC}
    {cD : CentralAlg.Composite C₁ D₂ DD} {Q : CenteredBimod CC DD}
    (h : CenteredBimod.HComposite (CenteredBimod.regular C₁) N cC cD Q) :
    (h.functor.functor.obj
      (𝟙_ C₁.carrier : (CenteredBimod.regular C₁).carrier)).IsEquivalence := by
  have := N.toBimodCatB.isLocallyPresentable
  have : ((MonoidalRightAction.curriedAction A₂.carrier
      (CenteredBimod.regular C₁).carrier).flip.obj
      (𝟙_ C₁.carrier : (CenteredBimod.regular C₁).carrier)).IsEquivalence :=
    isEquivalence_rightAction_unit hp
  exact isEquivalence_obj_generator h.isRelativeDeligneKellyProduct
    ⟨fun x => C₁.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.2 _,
      fun x => (CentralAlg.isCocontinuousLinear_right_forget C₁).comp k
        (C₁.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.1 x)⟩
    ⟨fun x => N.toBimodCatB.leftAction_bilinear.1 _,
      fun n => (PrTensorLemmas.isCocontinuousLinear_left_forget C₂).comp k
        (N.toBimodCatB.leftAction_bilinear.2 n)⟩ _

end Free

variable {S : SubBrTens k} (hS : S.IsBrFus)
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)

include hS

/-- Every cell from the identity of the vector spaces to `p ≫ D` is the unit followed by the
whiskering of a cell from the product algebra to `D`. -/
theorem exists_two_whiskerLeft_composite {Y : S.Obj} {W : BrTensCat k}
    (π : BrTensCat.Product Y.1 (BrTensCat.vect k).bop W)
    {C : S.One Y ⟨BrTensCat.vect k, S.obj_vect⟩} (hC : C.1 = TwoCells.productAlg π)
    (D : S.One Y ⟨BrTensCat.vect k, S.obj_vect⟩)
    {Cp : S.One ⟨BrTensCat.vect k, S.obj_vect⟩ Y}
    (hp : (Cp.1.right ⋙ Center.forget Cp.1.carrier).IsEquivalence)
    {EP ED : S.One ⟨BrTensCat.vect k, S.obj_vect⟩ ⟨BrTensCat.vect k, S.obj_vect⟩}
    (cP : CentralAlg.Composite Cp.1 C.1 EP.1) (cD : CentralAlg.Composite Cp.1 D.1 ED.1)
    (M : S.Two ⟨CentralAlg.regular (BrTensCat.vect k), S.one_regular S.obj_vect⟩ EP)
    (m : M.1.carrier)
    (hm : ((MonoidalRightAction.curriedAction EP.1.carrier M.1.carrier).flip.obj m).IsEquivalence)
    (N : S.Two ⟨CentralAlg.regular (BrTensCat.vect k), S.one_regular S.obj_vect⟩ ED) :
    ∃ J : S.Two C D, ∀ (Q : S.Two EP ED)
      (R : S.Two ⟨CentralAlg.regular (BrTensCat.vect k), S.one_regular S.obj_vect⟩ ED),
      CenteredBimod.HComposite (CenteredBimod.regular Cp.1) J.1 cP cD Q.1 →
        CenteredBimod.Composite M.1 Q.1 R.1 →
          Reading.twoClass P R = Reading.twoClass P N := by
  obtain ⟨C, hC'⟩ := C
  subst hC
  have hδ := isCocontinuousLinear_sndInclusion cD
  have := isEquivalence_sndInclusion hp cD
  obtain ⟨e⟩ := TwoCells.nonempty_pairExtension_productAlg π D.1
  let N' := TensBridge.restrictRight (sndInclusion cD) hδ N.1.toBimodCatB
  have hN : IsFiniteSemisimple k N'.carrier := (hS.2.2.2.1 N.1).1 N.2
  refine ⟨⟨moduleCell e N', two_moduleCell e N' hS Y.2 S.obj_vect D.2 hN⟩, fun Q R h c => ?_⟩
  let one : (CenteredBimod.regular Cp.1).carrier := 𝟙_ Cp.1.carrier
  let G₁ : N.1.carrier ⥤ Q.1.carrier := h.functor.functor.obj one
  have : G₁.IsEquivalence := isEquivalence_hcomposite_snd hp h
  obtain ⟨l₁⟩ := nonempty_rightLinear_of_over (U := sndInclusion cD) (V := G₁)
    (hcompositeSndRightLinearOver h one)
  let G₂ : Q.1.carrier ⥤ R.1.carrier := c.toComposite.functor.functor.obj m
  have := Q.1.toBimodCatB.isLocallyPresentable
  have : G₂.IsEquivalence :=
    isEquivalence_obj_generator c.toComposite.isRelativeDeligneKellyProduct
      M.1.toBimodCatB.rightAction_bilinear Q.1.toBimodCatB.leftAction_bilinear m
  let : G₂.RightLinear ED.1.carrier := c.toComposite.rightLinear m
  let : (G₁ ⋙ G₂).RightLinear ED.1.carrier := TensorCat.rightLinearComp G₁ G₂
  refine (twoClass_eq_of_rightLinear hS P (G₁ ⋙ G₂) ?_).symm
  exact (h.isRelativeDeligneKellyProduct.isCocontinuousBilinear.1 one).comp k
    (c.toComposite.isRelativeDeligneKellyProduct.isCocontinuousBilinear.1 m)

variable {B : Type u'} [Bicategory.{w, w'} B] (C₀ : Reading.Comparison P.complete B)

open Reading in
/-- At a base point with a free candidate and a unit free of rank one on the right, whiskering on
the left by the candidate and composing with the unit is surjective. -/
theorem surjective_unit_whiskerLeft {j : (oneLabels P).Bicat C₀} {W : BrTensCat k}
    (π : BrTensCat.Product j.val.1 (BrTensCat.vect k).bop W) {p : vectObj P C₀ ⟶ j}
    (hp : (((oneLabels P).label C₀ p).1.right ⋙
      Center.forget ((oneLabels P).label C₀ p).1.carrier).IsEquivalence)
    {q : j ⟶ vectObj P C₀} (hq : ((oneLabels P).label C₀ q).1 = TwoCells.productAlg π)
    {η : 𝟙 (vectObj P C₀) ⟶ p ≫ q} (hη : HasRightGenerator P η) (D : j ⟶ vectObj P C₀) :
    Function.Surjective fun t : q ⟶ D => η ≫ p ◁ t := by
  intro ψ
  obtain ⟨M, rfl, m, hm⟩ := hη
  obtain ⟨N, rfl⟩ := exists_twoMor_eq P ψ
  obtain ⟨J, hJ⟩ := exists_two_whiskerLeft_composite hS P π hq ((oneLabels P).label C₀ D) hp
    (oneComposite S ((oneLabels P).label C₀ p) ((oneLabels P).label C₀ q)).2
    (oneComposite S ((oneLabels P).label C₀ p) ((oneLabels P).label C₀ D)).2 M m hm N
  refine ⟨twoMor P C₀ J, ?_⟩
  obtain ⟨Q, ⟨h⟩, hQ⟩ := exists_whiskerLeft P C₀ p J
  change twoMor P C₀ M ≫ p ◁ twoMor P C₀ J = _
  rw [hQ]
  refine (twoMor_comp P (M := M) (N := Q) (twoComposite M Q).2).trans ?_
  exact congrArg ((oneLabels P).cell C₀) (hJ Q _ h (twoComposite M Q).2)

end BraidedDualizability.LevelOne

end
