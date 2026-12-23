/-
Cells into the identity of an object factor through the counit of a base point.
-/
import Canon.BraidedDualizability.Base.Proofs.Bimodule
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.CopointModuleCell
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.CounitSnd
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.FreeRelativeProductLeft
import Canon.Lemmas.BraidedDualizability.FreeBimodule
import Canon.Lemmas.TensorCat.LineatorComp
import Canon.Lemmas.TensorCat.ModuleEquivalenceInverse

/-!
# Surjectivity of the counit of a base point

Let the base point `p` be the product algebra of the vector spaces and `Y`, let `q` go back from
`Y` and let `M` be a cell from `q ≫ p` to the identity of `Y`, free of rank one on the left along
the second factor. For every cell `N` from `q ≫ D` to the identity of `Y` there is a cell `J` from
`D` to `p` whose whiskering followed by `M` has, along the inclusion of `D`, the left module
category of `N`.

* `BraidedDualizability.LevelOne.exists_two_whiskerLeft_counit`
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.LevelOne

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {k : Type u} [Field k]

/-- A whiskered cell followed by one free of rank one along the second factor has, along the
inclusion of the second factor, the left module category of the cell. -/
theorem exists_leftLinear_composite_whiskerLeft {A₁ A₃ : BrTensCat k}
    {Cq : CentralAlg A₁ (BrTensCat.vect k)} {D Cp : CentralAlg (BrTensCat.vect k) A₃}
    {ED EP F : CentralAlg A₁ A₃} {J : CenteredBimod D Cp} {cD : CentralAlg.Composite Cq D ED}
    {cP : CentralAlg.Composite Cq Cp EP} {Q : CenteredBimod ED EP} {M : CenteredBimod EP F}
    {R : CenteredBimod ED F} (h : CenteredBimod.HComposite (CenteredBimod.regular Cq) J cD cP Q)
    (c : BimodCatB.Composite Q.toBimodCatB M.toBimodCatB R.toBimodCatB) (m : M.carrier)
    (hm : (cP.balanced.functor.obj (𝟙_ Cq.carrier) ⋙
      (MonoidalLeftAction.curriedAction EP.carrier M.carrier).flip.obj m).IsEquivalence) :
    letI := Canon.restrictLeftAction (sndInclusion cD) R.carrier
    ∃ Φ : R.carrier ⥤ J.carrier, Φ.IsEquivalence ∧ IsCocontinuousLinear k Φ ∧
      Nonempty (Φ.LeftLinear D.carrier) := by
  let one : (CenteredBimod.regular Cq).carrier := 𝟙_ Cq.carrier
  have : ((MonoidalRightAction.curriedAction Cq.carrier
      (CenteredBimod.regular Cq).carrier).flip.obj one).IsEquivalence :=
    (isFreeOfType_regular Cq.toTensCat).generator
  let V := TensBridge.restrictLeft (sndInclusion cP) (isCocontinuousLinear_sndInclusion cP)
    M.toBimodCatB
  obtain ⟨U, ⟨cW⟩⟩ := exists_bimodComposite J.toBimodCatB V
  obtain ⟨H, hH⟩ := exists_hom_composite_restrict_snd h one c cW
  let G : J.carrier ⥤ U.carrier := cW.functor.functor.flip.obj m
  have : ((MonoidalLeftAction.curriedAction Cp.carrier V.carrier).flip.obj m).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _
      (Functor.isoWhiskerRight (NatIso.ofComponents (F := cP.balanced.functor.obj (𝟙_ Cq.carrier))
        (G := sndInclusion cP) (fun _ => Iso.refl _) fun {x y} f => by
        change (cP.balanced.functor.obj (𝟙_ Cq.carrier)).map f ≫ 𝟙 _ =
          𝟙 _ ≫ ((cP.balanced.functor.map (𝟙 (𝟙_ Cq.carrier))).app x ≫
            (cP.balanced.functor.obj (𝟙_ Cq.carrier)).map f)
        simp) _) hm
  have := J.toBimodCatB.isLocallyPresentable
  have := V.isLocallyPresentable
  have : G.IsEquivalence :=
    isEquivalence_flip_obj_generator cW.isRelativeDeligneKellyProduct
      J.toBimodCatB.rightAction_bilinear V.leftAction_bilinear m
  let : G.asEquivalence.functor.LeftLinear D.carrier := cW.leftLinear m
  let := TensorCat.inverseLeftLinear (C := D.carrier) G.asEquivalence
  have hG : IsCocontinuousLinear k G :=
    cW.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 m
  let := Canon.restrictLeftAction (sndInclusion cD) R.carrier
  refine ⟨H.toBimoduleFunctor.toFunctor ⋙ G.asEquivalence.inverse, ?_, ?_, ?_⟩
  · have : H.toBimoduleFunctor.toFunctor.IsEquivalence := hH
    infer_instance
  · have hH' : IsCocontinuousLinear k H.toBimoduleFunctor.toFunctor :=
      ⟨H.toBimoduleFunctor.isRightExactLinear.1, H.toBimoduleFunctor.isRightExactLinear.2.1,
        H.preservesColimits⟩
    exact hH'.comp k
      (have : G.asEquivalence.functor.Additive := hG.1
       have : G.asEquivalence.functor.Linear k := hG.2.1
       ⟨G.asEquivalence.inverse_additive, inferInstance, inferInstance⟩)
  · exact ⟨TensorCat.leftLinearComp H.toBimoduleFunctor.toFunctor G.asEquivalence.inverse⟩

variable {S : SubBrTens k} (hS : S.IsBrFus)

include hS

/-- A cell into the identity of `Y` has, along the inclusion of the second factor, the left module
category of the counit after a whiskered cell. -/
theorem exists_two_whiskerLeft_counit {Y : S.Obj} {W : BrTensCat k}
    (π : BrTensCat.Product (BrTensCat.vect k) Y.1.bop W)
    {Cp : S.One ⟨BrTensCat.vect k, S.obj_vect⟩ Y} (hCp : Cp.1 = TwoCells.productAlg π)
    (D : S.One ⟨BrTensCat.vect k, S.obj_vect⟩ Y) {Cq : S.One Y ⟨BrTensCat.vect k, S.obj_vect⟩}
    {EP ED F : S.One Y Y} (cP : CentralAlg.Composite Cq.1 Cp.1 EP.1)
    (cD : CentralAlg.Composite Cq.1 D.1 ED.1) (M : S.Two EP F) (m : M.1.carrier)
    (hm : (cP.balanced.functor.obj (𝟙_ Cq.1.carrier) ⋙
      (MonoidalLeftAction.curriedAction EP.1.carrier M.1.carrier).flip.obj m).IsEquivalence)
    (N : S.Two ED F) :
    ∃ J : S.Two D Cp, ∀ (Q : S.Two ED EP) (R : S.Two ED F),
      CenteredBimod.HComposite (CenteredBimod.regular Cq.1) J.1 cD cP Q.1 →
        CenteredBimod.Composite Q.1 M.1 R.1 →
          letI := Canon.restrictLeftAction (sndInclusion cD) R.1.carrier
          letI := Canon.restrictLeftAction (sndInclusion cD) N.1.carrier
          ∃ Φ : R.1.carrier ⥤ N.1.carrier, Φ.IsEquivalence ∧ IsCocontinuousLinear k Φ ∧
            Nonempty (Φ.LeftLinear D.1.carrier) := by
  obtain ⟨Cp, hCp'⟩ := Cp
  subst hCp
  obtain ⟨e⟩ := TwoCells.nonempty_pairExtension_productAlg π D.1
  let N' := TensBridge.restrictLeft (sndInclusion cD) (isCocontinuousLinear_sndInclusion cD)
    N.1.toBimodCatB
  have hN : IsFiniteSemisimple k N'.carrier := (hS.2.2.2.1 N.1).1 N.2
  let J := copointModuleCell e N'
  exact ⟨⟨J, two_copointModuleCell e N' hS S.obj_vect Y.2 D.2 hN⟩, fun Q R h c =>
    exists_leftLinear_composite_whiskerLeft h c.toComposite m hm⟩

end BraidedDualizability.LevelOne

end
