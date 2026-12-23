/-
Left lineators of cocontinuous balanced functors from left lineators on generators.
-/
import Canon.Lemmas.BraidedDualizability.MopDual.BalancedIso
import Canon.Lemmas.PrTensor.Tensor
import Canon.Lemmas.TensorCat.Dual.BalancedLeftLineator
import Canon.PrTensor.Bimodule

/-!
# Left lineators of cocontinuous balanced functors from generators

Let `B : M × N → L` be a cocontinuous `W`-balanced functor, `M` an `A`–`W`-bimodule category and
`L` a locally presentable left `A`-module category. A left lineator of the restriction of `B` to
generators that are dense for cocontinuous functors extends to a left lineator of `B`
(`BraidedDualizability.TensDual.exists_leftLineator`). For each object `a` the isomorphism
`B (a ⊙ₗ m, n) ≅ a ⊙ₗ B (m, n)` is the extension of the one on generators, as a natural
transformation of functors of two variables; each law is an equality of such transformations,
so it is checked on generators.
-/

namespace BraidedDualizability.TensDual

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]
  {X : Type (u + 1)} [Category.{u} X] [MonoidalCategory X]
  {W : Type (u + 1)} [Category.{u} W] [MonoidalCategory W] [Preadditive W] [Linear k W]
  {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  {Y : Type (u + 1)} [Category.{u} Y] [MonoidalRightAction X Y] [MonoidalLeftAction A Y]
  [TensorCat.BimoduleCategory A X Y]
  {Y' : Type (u + 1)} [Category.{u} Y'] [MonoidalLeftAction X Y']
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction W M]
  [MonoidalLeftAction A M] [TensorCat.BimoduleCategory A W M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction W N]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] [MonoidalLeftAction A L]
  [IsLocallyPresentable.{u} L]
  {U : X ⥤ W} [U.Monoidal] {V : Y ⥤ M} {V' : Y' ⥤ N}

/-- The natural isomorphism `(a ⊗ a') ⊙ₗ - ≅ a ⊙ₗ (a' ⊙ₗ -)` of a left action. -/
private def actAssocNatIso (P : Type (u + 1)) [Category.{u} P] [MonoidalLeftAction A P]
    (a a' : A) :
    (MonoidalLeftAction.curriedAction A P).obj (a ⊗ a') ≅
      (MonoidalLeftAction.curriedAction A P).obj a' ⋙
        (MonoidalLeftAction.curriedAction A P).obj a :=
  NatIso.ofComponents (fun p => αₗ a a' p) fun f => by
    change (a ⊗ a') ⊴ₗ f ≫ (αₗ a a' _).hom = (αₗ a a' _).hom ≫ a ⊴ₗ a' ⊴ₗ f
    rw [MonoidalLeftAction.tensor_actionHomRight]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The natural isomorphism `𝟙 ⊙ₗ - ≅ -` of a left action. -/
private def actUnitNatIso (P : Type (u + 1)) [Category.{u} P] [MonoidalLeftAction A P] :
    (MonoidalLeftAction.curriedAction A P).obj (𝟙_ A) ≅ 𝟭 P :=
  NatIso.ofComponents (fun p => λₗ p) fun f => by
    change 𝟙_ A ⊴ₗ f ≫ (λₗ _).hom = (λₗ _).hom ≫ f
    rw [MonoidalLeftAction.unit_actionHomRight]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A left lineator of the restriction of a cocontinuous balanced functor `B` to dense
generators extends to a left lineator of `B`; at the generators it is the given one, up to
the isomorphism `V (a ⊙ₗ y) ≅ a ⊙ₗ V y`. -/
theorem exists_leftLineator
    (hM : PrTensor.IsCocontinuousBilinear k (MonoidalRightAction.curriedAction W M))
    (hN : PrTensor.IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction W N))
    (hAM : ∀ a : A, PrTensor.IsCocontinuousLinear k
      ((MonoidalLeftAction.curriedAction A M).obj a))
    (hAL : ∀ a : A, PrTensor.IsCocontinuousLinear k
      ((MonoidalLeftAction.curriedAction A L).obj a))
    (hU : IsCocontDense k U) (hV : IsCocontDense k V) (hV' : IsCocontDense k V')
    {r : RightLinearOver U V} (l : LeftLinearOver U V') {lo : LeftLinearOver (𝟭 A) V}
    (hlo : IsBilinearOver lo r) (B : BalancedFunctor k W M N L)
    (hB : PrTensor.IsCocontinuousBilinear k B.functor)
    (t : (B.restrictData r l).LeftLineator A) :
    ∃ T : B.toBalancedData.LeftLineator A, ∀ (a : A) (y : Y) (y' : Y'),
      (T.iso a (V.obj y) (V'.obj y')).hom =
        (B.functor.map (lo.iso a y).inv).app (V'.obj y') ≫ (t.iso a y y').hom := by
  let actM := MonoidalLeftAction.curriedAction A M
  let actL := MonoidalLeftAction.curriedAction A L
  let wR : (L ⥤ L) ⥤ (N ⥤ L) ⥤ (N ⥤ L) := Functor.whiskeringRight N L L
  -- the composites whose transformations are compared
  have hpre : ∀ a : A, PrTensor.IsCocontinuousBilinear k (actM.obj a ⋙ B.functor) := fun a =>
    ⟨fun m => hB.1 (a ⊙ₗ m), fun n => (hAM a).comp k (hB.2 n)⟩
  have hpost : ∀ {G : L ⥤ L}, PrTensor.IsCocontinuousLinear k G →
      PrTensor.IsCocontinuousBilinear k (B.functor ⋙ wR.obj G) := fun hG =>
    ⟨fun m => (hB.1 m).comp k hG, fun n => (hB.2 n).comp k hG⟩
  have hφ := fun a => exists_iso_of_restrictData hM hN hU hV hV' r l
    (B.precompLeftAction (fun a => (hAM a).isRightExactLinear) a)
    (B.postcomp _ (hAL a).isRightExactLinear) (hpre a) (hpost (hAL a))
    (B.leftLineatorIso (fun a => (hAM a).isRightExactLinear)
      (fun a => (hAL a).isRightExactLinear) l hlo t a)
  choose φ hφ using hφ
  obtain ⟨δ, hδ, hbal⟩ : ∃ δ : ∀ a : A, actM.obj a ⋙ B.functor ≅ B.functor ⋙ wR.obj (actL.obj a),
      (∀ (a : A) (y : Y) (y' : Y'), ((δ a).hom.app (V.obj y)).app (V'.obj y') =
        (B.functor.map (lo.iso a y).inv).app (V'.obj y') ≫ (t.iso a y y').hom) ∧
      ∀ (a : A) (m : M) (w : W) (n : N),
        ((B.functor.map (BimoduleCategory.middleAssocIso a m w).inv).app n ≫
            (B.balancing (a ⊙ₗ m) w n).hom) ≫ ((δ a).hom.app m).app (w ⊙ₗ n) =
          ((δ a).hom.app (m ⊙ᵣ w)).app n ≫ a ⊴ₗ (B.balancing m w n).hom :=
    ⟨fun a => BalancedFunctor.functorIso (φ a), fun a y y' => hφ a y y',
        fun a m w n => (φ a).hom.comm m w n⟩
  let d : ∀ (a : A) (m : M) (n : N),
      (B.functor.obj (a ⊙ₗ m)).obj n ≅ a ⊙ₗ (B.functor.obj m).obj n :=
    fun a m n => ((δ a).app m).app n
  -- the data on generators, with the values of `B` and of `V` written out
  obtain ⟨ι, τ, hιl, hιa, hιu, hτl, hτa, hτu, hd, hιτ⟩ :
      ∃ (ι : ∀ (a : A) (y : Y), V.obj (a ⊙ₗ y) ≅ a ⊙ₗ V.obj y)
        (τ : ∀ (a : A) (y : Y) (y' : Y'), (B.functor.obj (V.obj (a ⊙ₗ y))).obj (V'.obj y') ≅
          a ⊙ₗ (B.functor.obj (V.obj y)).obj (V'.obj y')),
      (∀ {a a' : A} (f : a ⟶ a') (y : Y),
        f ⊵ₗ V.obj y ≫ (ι a' y).inv = (ι a y).inv ≫ V.map (f ⊵ₗ y)) ∧
      (∀ (a a' : A) (y : Y), (ι (a ⊗ a') y).hom ≫ (αₗ a a' (V.obj y)).hom =
        V.map (αₗ a a' y).hom ≫ (ι a (a' ⊙ₗ y)).hom ≫ a ⊴ₗ (ι a' y).hom) ∧
      (∀ y : Y, (ι (𝟙_ A) y).inv ≫ V.map (λₗ y).hom = (λₗ (V.obj y)).hom) ∧
      (∀ {a a' : A} (f : a ⟶ a') (y : Y) (y' : Y'),
        (B.functor.map (V.map (f ⊵ₗ y))).app (V'.obj y') ≫ (τ a' y y').hom =
          (τ a y y').hom ≫ f ⊵ₗ (B.functor.obj (V.obj y)).obj (V'.obj y')) ∧
      (∀ (a a' : A) (y : Y) (y' : Y'), (τ (a ⊗ a') y y').hom ≫
          (αₗ a a' ((B.functor.obj (V.obj y)).obj (V'.obj y'))).hom =
        (B.functor.map (V.map (αₗ a a' y).hom)).app (V'.obj y') ≫ (τ a (a' ⊙ₗ y) y').hom ≫
          a ⊴ₗ (τ a' y y').hom) ∧
      (∀ (y : Y) (y' : Y'), (τ (𝟙_ A) y y').hom ≫
          (λₗ ((B.functor.obj (V.obj y)).obj (V'.obj y'))).hom =
        (B.functor.map (V.map (λₗ y).hom)).app (V'.obj y')) ∧
      (∀ (a : A) (y : Y) (y' : Y'), (d a (V.obj y) (V'.obj y')).hom =
        (B.functor.map (ι a y).inv).app (V'.obj y') ≫ (τ a y y').hom) ∧
      ∀ (a : A) (y : Y) (y' : Y'), (B.functor.map (ι a y).inv).app (V'.obj y') ≫ (τ a y y').hom =
        (B.functor.map (lo.iso a y).inv).app (V'.obj y') ≫ (t.iso a y y').hom :=
    ⟨fun a y => lo.iso a y, fun a y y' => t.iso a y y',
      fun {a a'} f y => by
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
        exact (lo.naturality_left f y).symm,
      fun a a' y => by simpa using lo.associativity a a' y,
      fun y => (Iso.inv_comp_eq _).2 (by simpa using (lo.unitality y).symm),
      fun f y y' => t.naturality_left f y y', fun a a' y y' => t.associativity a a' y y',
      fun y y' => t.unitality y y', hδ, fun _ _ _ => rfl⟩
  have hdbal : ∀ (a : A) (m : M) (w : W) (n : N),
      ((B.functor.map (BimoduleCategory.middleAssocIso a m w).inv).app n ≫
          (B.balancing (a ⊙ₗ m) w n).hom) ≫ (d a m (w ⊙ₗ n)).hom =
        (d a (m ⊙ᵣ w) n).hom ≫ a ⊴ₗ (B.balancing m w n).hom := hbal
  have hmid : ∀ (a : A) {m m' : M} (g : m ⟶ m') (n : N),
      (B.functor.map (a ⊴ₗ g)).app n ≫ (d a m' n).hom =
        (d a m n).hom ≫ a ⊴ₗ (B.functor.map g).app n :=
    fun a _ _ g n => congrArg (fun t => t.app n) ((δ a).hom.naturality g)
  have hleft : ∀ {a a' : A} (f : a ⟶ a') (m : M) (n : N),
      (B.functor.map (f ⊵ₗ m)).app n ≫ (d a' m n).hom =
        (d a m n).hom ≫ f ⊵ₗ (B.functor.obj m).obj n := by
    intro a a' f m n
    have key : Functor.whiskerRight (actM.map f) B.functor ≫ (δ a').hom =
        (δ a).hom ≫ Functor.whiskerLeft B.functor (wR.map (actL.map f)) := by
      refine hV.natTrans_ext₂ hV' (hpre a) (hpost (hAL a')) fun y y' => ?_
      change (B.functor.map (f ⊵ₗ V.obj y)).app (V'.obj y') ≫
          (d a' (V.obj y) (V'.obj y')).hom =
        (d a (V.obj y) (V'.obj y')).hom ≫
          f ⊵ₗ (B.functor.obj (V.obj y)).obj (V'.obj y')
      rw [hd, hd, ← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp, hιl,
        CategoryTheory.Functor.map_comp, NatTrans.comp_app, Category.assoc, hτl, Category.assoc]
    exact congrArg (fun s => (s.app m).app n) key
  have hassoc : ∀ (a a' : A) (m : M) (n : N),
      (d (a ⊗ a') m n).hom ≫ (αₗ a a' ((B.functor.obj m).obj n)).hom =
        (B.functor.map (αₗ a a' m).hom).app n ≫ (d a (a' ⊙ₗ m) n).hom ≫
          a ⊴ₗ (d a' m n).hom := by
    intro a a' m n
    have key : (δ (a ⊗ a')).hom ≫
          Functor.whiskerLeft B.functor (wR.map (actAssocNatIso L a a').hom) =
        Functor.whiskerRight (actAssocNatIso M a a').hom B.functor ≫
          Functor.whiskerLeft (actM.obj a') (δ a).hom ≫
            Functor.whiskerRight (δ a').hom (wR.obj (actL.obj a)) := by
      refine hV.natTrans_ext₂ hV' (hpre (a ⊗ a')) (hpost ((hAL a').comp k (hAL a))) fun y y' => ?_
      change (d (a ⊗ a') (V.obj y) (V'.obj y')).hom ≫
          (αₗ a a' ((B.functor.obj (V.obj y)).obj (V'.obj y'))).hom =
        (B.functor.map (αₗ a a' (V.obj y)).hom).app (V'.obj y') ≫
          (d a (a' ⊙ₗ V.obj y) (V'.obj y')).hom ≫
            a ⊴ₗ (d a' (V.obj y) (V'.obj y')).hom
      have e1 : (d a (a' ⊙ₗ V.obj y) (V'.obj y')).hom =
          (B.functor.map (a ⊴ₗ (ι a' y).inv)).app (V'.obj y') ≫
            (d a (V.obj (a' ⊙ₗ y)) (V'.obj y')).hom ≫
              a ⊴ₗ (B.functor.map (ι a' y).hom).app (V'.obj y') := by
        rw [← hmid a (ι a' y).hom (V'.obj y'), ← NatTrans.comp_app_assoc,
          ← CategoryTheory.Functor.map_comp, ← MonoidalLeftAction.actionHomRight_comp,
          Iso.inv_hom_id, MonoidalLeftAction.actionHomRight_id,
          CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
      have e2 : (ι (a ⊗ a') y).inv ≫ V.map (αₗ a a' y).hom =
          (αₗ a a' (V.obj y)).hom ≫ a ⊴ₗ (ι a' y).inv ≫ (ι a (a' ⊙ₗ y)).inv := by
        rw [Iso.inv_comp_eq, reassoc_of% (hιa a a' y),
            ← MonoidalLeftAction.actionHomRight_comp_assoc]
        simp
      rw [e1, hd, hd, hd, Category.assoc, hτa]
      simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]
      rw [← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp, e2]
      simp only [CategoryTheory.Functor.map_comp, NatTrans.comp_app, Category.assoc]
      congr 4
      rw [← MonoidalLeftAction.actionHomRight_comp_assoc, ← NatTrans.comp_app,
        ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        NatTrans.id_app, MonoidalLeftAction.actionHomRight_id]
      exact (Category.id_comp _).symm
    exact congrArg (fun s => (s.app m).app n) key
  have hunit : ∀ (m : M) (n : N),
      (d (𝟙_ A) m n).hom ≫ (λₗ ((B.functor.obj m).obj n)).hom =
        (B.functor.map (λₗ m).hom).app n := by
    intro m n
    have key : (δ (𝟙_ A)).hom ≫ Functor.whiskerLeft B.functor (wR.map (actUnitNatIso L).hom) =
        Functor.whiskerRight (actUnitNatIso M).hom B.functor := by
      refine hV.natTrans_ext₂ hV' (hpre (𝟙_ A)) hB fun y y' => ?_
      change (d (𝟙_ A) (V.obj y) (V'.obj y')).hom ≫
          (λₗ ((B.functor.obj (V.obj y)).obj (V'.obj y'))).hom =
        (B.functor.map (λₗ (V.obj y)).hom).app (V'.obj y')
      rw [hd, Category.assoc, hτu, ← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, hιu]
    exact congrArg (fun s => (s.app m).app n) key
  exact ⟨{ iso := d
           naturality_left := hleft
           naturality_middle := hmid
           naturality_right := fun a m _ _ h => ((δ a).hom.app m).naturality h
           associativity := hassoc
           unitality := hunit
           balancing := fun a m w n => by
             change (B.balancing (a ⊙ₗ m) w n).hom ≫ (d a m (w ⊙ₗ n)).hom =
               (B.functor.map (BimoduleCategory.middleAssocIso a m w).hom).app n ≫
                 (d a (m ⊙ᵣ w) n).hom ≫ a ⊴ₗ (B.balancing m w n).hom
             rw [← hdbal, ← cancel_epi
                 ((B.functor.map (BimoduleCategory.middleAssocIso a m w).inv).app n)]
             simp only [Category.assoc]
             rw [← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
               CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] },
    fun a y y' => (hd a y y').trans (hιτ a y y')⟩

end BraidedDualizability.TensDual
