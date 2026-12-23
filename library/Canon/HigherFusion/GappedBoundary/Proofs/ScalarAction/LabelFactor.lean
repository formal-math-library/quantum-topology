/-
Monoidal families of endomorphisms of a label, factored through a regular module.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.CentreAssembly.EndRead
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.CompositeWhisker
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.FreeAgreement
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.ImageFactor
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.RegularReading
import Canon.Lemmas.HigherFusion.GappedBoundary.EndModel

/-!
# Monoidal actions on a label factor through the regular module

The endomorphisms of a semisimple module category out of vector spaces, as a label, are read
monoidally through the regular module category of their multifusion category. So a monoidal
linear functor into them from endomorphisms exhibited by a fusion category is the whiskering of
the endomorphisms of the regular module category of that category along a factorisation.

* `HigherFusion.exists_regularLift`: the reading through the regular module category.
* `HigherFusion.exists_regularWhiskerFactor_of_liftsMonoidally`: the factorisation.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat HigherFusion.ArrowModule
open BraidedDualizability.Reading Simplicial
open FusionFieldTheory
open FusionFieldTheory.Dualizable
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)
  {Ξ : FinTensorCat.{0, 0, 1} ℂ} (N : FinBimodCat ℂ (FinTensorCat.vect ℂ) Ξ)

/-- Whiskering along the composite of the regular module category with the action carries the
class of an object to that of its action, up to the ends. -/
theorem isEquivalentObj_whisker_regular {E : FinTensorCat.{0, 0, 1} ℂ}
    (ι : E.carrier ⥤ (EndMonoidal N)ᴹᵒᵖ) [ι.Monoidal]
    (hor : ∀ n, IsRightExactLinear ℂ (RegularFactor.orbitAt ι n))
    (c : FinBimodCat.Composite (vectRegular E) (RegularFactor.bimodule ι hor) N)
    (hc : ∀ (f : vectRegular E ⟶ vectRegular E) (K : N ⟶ N), c.IsInduced c f (𝟙 _) K →
      Nonempty (K ≅ RegularFactor.actBy ι (f.toFunctor.obj (𝟙_ E.carrier))))
    (H : hoCat (twoHom (A.obj (1 : ℕ)) (P.one (vectRegular E)) (P.one (vectRegular E))) ⥤
      hoCat (twoHom (A.obj (1 : ℕ)) (P.one N) (P.one N)))
    (hcl : ∀ (f : vectRegular E ⟶ vectRegular E) (K : N ⟶ N), c.IsInduced c f (𝟙 _) K →
      IsEquivalentObj ((oneHom (A.obj (1 : ℕ)) (P.obj _) (P.obj Ξ)).curry _⦋1⦌)
        (objMap (homSpaceArrow _ (P.one N) (P.one N))
          (H.obj ((threeFunctor P (vectRegular E) (vectRegular E)).obj f)).as)
        (objMap (homSpaceArrow _ (P.one N) (P.one N)) ((threeFunctor P N N).obj K).as))
    (x : E.carrier) :
    IsEquivalentObj ((oneHom (A.obj (1 : ℕ)) (P.obj _) (P.obj Ξ)).curry _⦋1⦌)
      (objMap (homSpaceArrow _ (P.one N) (P.one N)) ((threeFunctor P N N).obj
        (((endCoord (regularUnit E)).inv ⋙ labelFunctor P H).obj x)).as)
      (objMap (homSpaceArrow _ (P.one N) (P.one N)) ((threeFunctor P N N).obj
        ((ι ⋙ unmopFunctor _).obj x)).as) := by
  let Q := threeFunctor P N N
  have : Q.IsEquivalence := isEquivalence_threeFunctor P N N
  let J := (endCoord (regularUnit E)).inv
  let Y := oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect ℂ)) (P.obj Ξ)
  have hA : IsCompleteNFoldSegal (Y.curry _⦋1⦌) :=
    ZeroUniverse.isCompleteNFoldSegal_curry_obj (isCompleteNFoldSegal_oneHom P _ Ξ) ⦋1⦌
  let T := hoCat.map (homSpaceArrow Y (P.one N) (P.one N))
  obtain ⟨K, hK⟩ := exists_isInduced c c (J.obj x) (𝟙 _)
  obtain ⟨j⟩ := hc _ K hK
  let i : (J.obj x).toFunctor.obj (𝟙_ E.carrier) ≅ x :=
    (endCoordIso (regularUnit E) (J.obj x)).symm ≪≫
      MonoidalCategory.leftUnitor (C := E.carrier) ((endCoord (regularUnit E)).obj (J.obj x)) ≪≫
        (endCoord (regularUnit E)).asEquivalence.counitIso.app x
  refine isEquivalentObj_trans_of_isCompleteNFoldSegal hA ?_
    (isEquivalentObj_trans_of_isCompleteNFoldSegal hA (hcl _ K hK) ?_)
  · exact isEquivalentObj_of_hoCat_iso hA (T.mapIso
      (Q.asEquivalence.counitIso.app (H.obj ((threeFunctor P _ _).obj (J.obj x)))))
  · exact isEquivalentObj_of_hoCat_iso hA (T.mapIso
      (Q.mapIso (j ≪≫ (ι.mapIso i).unmop)))

/-- Read on the objects acting, a functor of 2-morphisms that keeps products is homogeneous. -/
theorem map_smul_endCoord_inv_comp_label {E : FinTensorCat.{0, 0, 1} ℂ}
    [HasBinaryBiproducts (vectRegular E ⟶ vectRegular E)] [HasBinaryBiproducts (N ⟶ N)]
    (H : hoCat (twoHom (A.obj (1 : ℕ)) (P.one (vectRegular E)) (P.one (vectRegular E))) ⥤
      hoCat (twoHom (A.obj (1 : ℕ)) (P.one N) (P.one N)))
    (hm : ∀ {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a) {g g'}
      (η θ : g ⟶ g'), IsUnitMultiple φ η θ → IsUnitMultiple φ (H.map η) (H.map θ))
    (z : ℂ) {X Y : E.carrier} (η : X ⟶ Y) :
    ((endCoord (regularUnit E)).inv ⋙ labelFunctor P H).map (z • η) =
      z • ((endCoord (regularUnit E)).inv ⋙ labelFunctor P H).map η := by
  have h : (endCoord (regularUnit E)).inv.map (z • η) =
      z • (endCoord (regularUnit E)).inv.map η := (endCoord (regularUnit E)).map_injective (by
    rw [endCoord_map_smul]
    simp only [Functor.fun_inv_map, Linear.smul_comp, Linear.comp_smul]
    rfl)
  rw [Functor.comp_map, Functor.comp_map, h]
  exact labelFunctor_map_smul P H hm z _

/-- **The endomorphisms of a label read through a regular module category.** -/
theorem exists_regularLift [IsSemisimple Ξ.carrier] [IsSemisimple N.carrier] :
    ∃ (E : FinTensorCat.{0, 0, 1} ℂ) (ι : E.carrier ⥤ (EndMonoidal N)ᴹᵒᵖ)
      (_ : ι.Monoidal)
      (H : hoCat (twoHom (A.obj (1 : ℕ)) (P.one (vectRegular E)) (P.one (vectRegular E))) ⥤
        hoCat (twoHom (A.obj (1 : ℕ)) (P.one N) (P.one N)))
      (Θ : hoCat (twoHom (A.obj (1 : ℕ)) (P.one N) (P.one N)) ⥤
        hoCat (twoHom (A.obj (1 : ℕ)) (P.one N) (P.one N)))
      (u : hoCat.mk (P.one N) ≅ hoCat.mk (P.one N)),
      IsMultifusion ℂ E.carrier ∧ H.IsEquivalence ∧
      LiftsMonoidally (isCompleteNFoldSegal_oneHom P (FinTensorCat.vect ℂ) E)
        (isCompleteNFoldSegal_oneHom P (FinTensorCat.vect ℂ) Ξ) H ∧
      Θ.IsEquivalence ∧ (labelFunctor P Θ).Additive ∧
      (∀ (z : ℂ) {f f' : N ⟶ N} (η : f ⟶ f'),
        (labelFunctor P Θ).map (z • η) = z • (labelFunctor P Θ).map η) ∧
      Nonempty ((endCoord (regularUnit E)).inv ⋙ threeFunctor P _ _ ⋙ H ⋙ Θ ≅
        (ι ⋙ unmopFunctor _) ⋙ threeFunctor P N N) ∧
      ∀ e, hoCat.homMk (Θ.obj e).as = u.hom ≫ hoCat.homMk e.as ≫ u.inv := by
  let Q := threeFunctor P N N
  have : Q.IsEquivalence := isEquivalence_threeFunctor P N N
  have : LocallySmall.{0} (N ⟶ N) := locallySmall_of_faithful Q
  obtain ⟨E, ι, _, hE, hι, hadd, hsmul, hor⟩ := exists_endModel N
  obtain ⟨c, hc⟩ := RegularFactor.exists_composite_regular ι hor
  obtain ⟨H, hH, hm, hcl⟩ := exists_compositeWhisker P c
  let R := threeFunctor P (vectRegular E) (vectRegular E)
  have : R.IsEquivalence := isEquivalence_threeFunctor P _ _
  let J := (endCoord (regularUnit E)).inv
  let F := J ⋙ labelFunctor P H
  let L := ι ⋙ unmopFunctor (EndMonoidal N)
  have : (unmopFunctor (EndMonoidal N)).IsEquivalence :=
    (MonoidalOpposite.unmopEquiv _).isEquivalence_functor
  have : L.IsEquivalence := inferInstanceAs (ι ⋙ unmopFunctor (EndMonoidal N)).IsEquivalence
  have : L.Additive := ⟨fun {X Y f g} => BimoduleFunctor.hom_ext (NatTrans.ext (funext fun n =>
    hadd f g n))⟩
  have : L.Linear ℂ := ⟨fun {X Y} f z => BimoduleFunctor.hom_ext (NatTrans.ext (funext fun n =>
    hsmul f z n))⟩
  have := hE.toIsSemisimple
  have : IsSemisimple (vectRegular E).carrier := hE.toIsSemisimple
  obtain ⟨hf, -, hb⟩ := isSemisimple_endomorphisms (vectRegular E)
  have hb' : HasBinaryBiproducts (N ⟶ N) := (isSemisimple_endomorphisms N).2.2
  have hF := fun z X Y => @map_smul_endCoord_inv_comp_label A P Ξ N E hb hb' H hm z X Y
  have hx := isEquivalentObj_whisker_regular P N ι hor c hc H hcl
  obtain ⟨hFa, hFl, Θ, hΘ, hΘm, hΘ', ⟨e⟩, w, w', hw, hw', hu⟩ :=
    exists_equivalence_of_freeAgreement P F L hF hx
  have : (F ⋙ labelFunctor P Θ).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  have : F.IsEquivalence := Functor.isEquivalence_of_comp_right F (labelFunctor P Θ)
  have : (labelFunctor P H).IsEquivalence := Functor.isEquivalence_of_comp_left J (labelFunctor P H)
  have : (R ⋙ H ⋙ Q.inv).IsEquivalence := ‹(labelFunctor P H).IsEquivalence›
  have : (H ⋙ Q.inv).IsEquivalence := Functor.isEquivalence_of_comp_left R (H ⋙ Q.inv)
  have : H.IsEquivalence := Functor.isEquivalence_of_comp_right H Q.inv
  let d : J ⋙ R ⋙ H ⋙ Θ ≅ L ⋙ Q :=
    (Functor.isoWhiskerLeft (J ⋙ R ⋙ H) ((Functor.leftUnitor _).symm ≪≫
        Functor.isoWhiskerRight Q.asEquivalence.counitIso.symm Θ ≪≫
        (Functor.rightUnitor _).symm ≪≫
        Functor.isoWhiskerLeft ((Q.inv ⋙ Q) ⋙ Θ) Q.asEquivalence.counitIso.symm) :
      (J ⋙ R ⋙ H) ⋙ Θ ≅ (J ⋙ R ⋙ H) ⋙ ((Q.inv ⋙ Q) ⋙ Θ) ⋙ Q.inv ⋙ Q) ≪≫
      Functor.isoWhiskerRight e Q
  have hww : w ≫ w' = 𝟙 _ := by
    have key : ∀ {a b}, (a ≅ b) → hoCat.homMk (a : hoCat (twoHom (A.obj (1 : ℕ)) (P.one N)
        (P.one N))).as = hoCat.homMk b.as := fun {a b} i =>
      hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso
        (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_oneHom P _ Ξ) _ _) i)
    let e₀ : J.obj (𝟙_ E.carrier) ≅ 𝟙 (vectRegular E) :=
      (endCoord (regularUnit E)).preimageIso
        ((endCoord (regularUnit E)).asEquivalence.counitIso.app (𝟙_ E.carrier) ≪≫
          ((MonoidalCategory.leftUnitor (C := E.carrier)
            ((endCoord (regularUnit E)).obj (𝟙 (vectRegular E)))).symm ≪≫
              endCoordIso (regularUnit E) (𝟙 (vectRegular E))).symm)
    have h₁ : hoCat.homMk (H.obj (R.obj (J.obj (𝟙_ E.carrier)))).as = 𝟙 _ := by
      obtain ⟨β⟩ := nonempty_realizeAt_threeFunctor_id P (vectRegular E)
      obtain ⟨i₁⟩ := hH.nonempty_iso_unit (p := R.obj (J.obj (𝟙_ E.carrier)))
        ⟨(realizeAt _ _).mapIso (R.mapIso e₀) ≪≫ β⟩
      obtain ⟨i₂⟩ := nonempty_realizeAt_threeFunctor_id P N
      exact (key ((realizeAt (isCompleteNFoldSegal_oneHom P _ Ξ) (P.one N)).preimageIso
          (i₁ ≪≫ i₂.symm))).trans
        ((hoCat.homMk_eq_of_isEquivalentObj (P.two_id N)).trans (hoCat.homMk_idHom _))
    have h₂ : hoCat.homMk (Q.obj (L.obj (𝟙_ E.carrier))).as = 𝟙 _ :=
      (key (Q.mapIso (Functor.Monoidal.εIso ι).symm.unmop)).trans
        ((hoCat.homMk_eq_of_isEquivalentObj (P.two_id N)).trans (hoCat.homMk_idHom _))
    have h := (key (d.app (𝟙_ E.carrier))).symm.trans
      (hu (H.obj (R.obj (J.obj (𝟙_ E.carrier)))))
    exact (congrArg (w ≫ ·) (Category.id_comp w').symm).trans
      ((congrArg (fun t => w ≫ t ≫ w') h₁).symm.trans (h.symm.trans h₂))
  have hw'' : w' = inv w := (IsIso.eq_inv_of_hom_inv_id hww)
  refine ⟨E, ι, inferInstance, H, Θ, asIso w, hE, ‹H.IsEquivalence›, hH, hΘ, ?_,
    fun z f f' η => labelFunctor_map_smul P Θ hΘm z η, ⟨d⟩, fun x => ?_⟩
  · obtain ⟨a, -⟩ := (isSemisimple_endomorphisms N).1.abelian
    exact Functor.additive_of_preserves_binary_products _
  · rw [hu, hw'']
    rfl

section Composites

variable {C₁ C₂ C₃ C₄ C₅ C₆ : Type*} [Category C₁] [Category C₂] [Category C₃]
  [Category C₄]
  [Category C₅] [Category C₆] {V : C₁ ⥤ C₂} {F : C₂ ⥤ C₃} {J : C₃ ⥤ C₄}
  {H : C₄ ⥤ C₅}
  {G : C₁ ⥤ C₅} {Θ : C₅ ⥤ C₅} {L : C₃ ⥤ C₆} {Q : C₆ ⥤ C₅} [H.IsEquivalence]

/-- A family read through `H` and a correction of the ends is read through the labels. -/
def readThroughLabels (k : (V ⋙ F) ⋙ J ≅ G ⋙ H.inv) (d : J ⋙ H ⋙ Θ ≅ L ⋙ Q) :
    (V ⋙ F) ⋙ L ⋙ Q ≅ G ⋙ Θ :=
  Functor.isoWhiskerLeft (V ⋙ F) d.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight k (H ⋙ Θ) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft G ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight H.asEquivalence.counitIso Θ ≪≫ Θ.leftUnitor)

variable [V.IsEquivalence] [Q.IsEquivalence]

/-- The functor into the labels under such a family. -/
def labelsIso (l : (V ⋙ F) ⋙ L ⋙ Q ≅ G ⋙ Θ) :
    F ⋙ L ≅ (V.inv ⋙ G ⋙ Q.inv) ⋙ Q ⋙ Θ ⋙ Q.inv :=
  (Functor.isoWhiskerLeft (F ⋙ L) Q.asEquivalence.unitIso ≪≫
    Functor.isoWhiskerRight V.asEquivalence.counitIso.symm ((F ⋙ L) ⋙ Q ⋙ Q.inv) :
    F ⋙ L ≅ V.inv ⋙ ((V ⋙ F) ⋙ L ⋙ Q) ⋙ Q.inv) ≪≫
  Functor.isoWhiskerLeft V.inv (Functor.isoWhiskerRight l Q.inv) ≪≫
  Functor.isoWhiskerLeft (V.inv ⋙ G)
    (Functor.isoWhiskerRight Q.asEquivalence.counitIso.symm (Θ ⋙ Q.inv))

end Composites

/-- A monoidal family of endomorphisms of a regular module category comes from a monoidal functor
into the category itself. -/
theorem exists_monoidal_regularCoord {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    {u x : X.Obj} {f : (X.homSpace u x).Obj} {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (EC : EndComparisons (X.homSpace u x) f Φ.carrier) {E : FinTensorCat.{0, 0, 1} ℂ}
    [IsMultifusion ℂ E.carrier]
    (G : hoCat ((X.homSpace u x).homSpace f f) ⥤
      hoCat (twoHom (A.obj (1 : ℕ)) (P.one (vectRegular E)) (P.one (vectRegular E))))
    (hG : LiftsMonoidally (isCompleteNFoldSegal_homSpace hX u x)
      (isCompleteNFoldSegal_oneHom P (FinTensorCat.vect ℂ) E) G) :
    ∃ (F : Φ.carrier ⥤ E.carrier) (_ : F.Monoidal),
      Nonempty ((EC.realize ⋙ F) ⋙ (endCoord (regularUnit E)).inv ⋙
        threeFunctor P (vectRegular E) (vectRegular E) ≅ G) := by
  have hY := isCompleteNFoldSegal_homSpace hX u x
  have := EC.isEquivalence
  let a := realizeAt hY f
  let b := realizeAt (isCompleteNFoldSegal_oneHom P (FinTensorCat.vect ℂ) E)
    (P.one (vectRegular E))
  obtain ⟨W, _, ⟨eW⟩⟩ := hG
  let T := markedTransfer hY (pt hY f) rfl EC.toReading
  have := markedReading_realize_isEquivalence hY f (pt hY f) rfl
  let eT : a ⋙ T ≅ EC.realize :=
    EndReading.functorIso (markedReading hY f (pt hY f) rfl) EC.toReading
  have : (a ⋙ T).IsEquivalence := Functor.isEquivalence_of_iso eT.symm
  have : T.IsEquivalence := Functor.isEquivalence_of_comp_left a T
  let : T.asEquivalence.functor.Monoidal := markedTransferMonoidal hY (pt hY f) rfl EC.toReading
  let : T.asEquivalence.inverse.Monoidal := T.asEquivalence.inverseMonoidal
  have := E.isFiniteAbelian.abelian
  have : HasFiniteBiproducts E.carrier := Abelian.hasFiniteBiproducts
  obtain ⟨g₀, hg₀⟩ := exists_generatesByRetracts ℂ E.carrier
  obtain ⟨hm, -⟩ := exists_monoidal_regularEnd P hg₀
  let e := (regularEnd P E).asEquivalence
  let : e.functor.Monoidal := hm
  let : e.inverse.Monoidal := e.inverseMonoidal
  let F : Φ.carrier ⥤ E.carrier := T.asEquivalence.inverse ⋙ W ⋙ e.inverse
  refine ⟨F, inferInstanceAs (T.asEquivalence.inverse ⋙ W ⋙ e.inverse).Monoidal,
    ⟨Functor.fullyFaithfulCancelRight b ?_⟩⟩
  exact (Functor.isoWhiskerLeft EC.realize
      (Functor.isoWhiskerLeft (T.asEquivalence.inverse ⋙ W) e.counitIso ≪≫
        Functor.rightUnitor _) :
    ((EC.realize ⋙ F) ⋙ (endCoord (regularUnit E)).inv ⋙
      threeFunctor P (vectRegular E) (vectRegular E)) ⋙ b ≅
        EC.realize ⋙ T.asEquivalence.inverse ⋙ W) ≪≫
    Functor.isoWhiskerRight eT.symm (T.asEquivalence.inverse ⋙ W) ≪≫
    (Functor.isoWhiskerLeft a (Functor.isoWhiskerRight T.asEquivalence.unitIso.symm W ≪≫
      W.leftUnitor) :
    (a ⋙ T) ⋙ T.asEquivalence.inverse ⋙ W ≅ a ⋙ W) ≪≫ eW

-- The composites of readings and labels are compared up to unfolding composition of functors.
set_option maxHeartbeats 400000 in
/-- **Monoidal linear families of endomorphisms of a label factor through a regular module.** -/
theorem exists_regularWhiskerFactor_of_liftsMonoidally [IsSemisimple Ξ.carrier]
    [IsSemisimple N.carrier] {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    {u x : X.Obj} {f : (X.homSpace u x).Obj} {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (hΦ : IsFusionCat Φ)
    (EC : EndComparisons (X.homSpace u x) f Φ.carrier)
    (G : hoCat ((X.homSpace u x).homSpace f f) ⥤
      hoCat (twoHom (A.obj (1 : ℕ)) (P.one N) (P.one N))) [G.IsLeftAdjoint]
    (hG : LiftsMonoidally (isCompleteNFoldSegal_homSpace hX u x)
      (isCompleteNFoldSegal_oneHom P (FinTensorCat.vect ℂ) Ξ) G)
    (hlin : haveI := EC.isEquivalence
      haveI := isEquivalence_threeFunctor P N N
      ∀ (z : ℂ) {c c' : Φ.carrier} (η : c ⟶ c'),
        (EC.realize.inv ⋙ G ⋙ (threeFunctor P N N).inv).map (z • η) =
          z • (EC.realize.inv ⋙ G ⋙ (threeFunctor P N N).inv).map η) :
    ∃ M : FinBimodCat ℂ Φ Ξ, IsSemisimple M.carrier ∧
      HasWhiskerFactor (n := 0) P.complete G (P.one (vectRegular Φ)) (P.one M) := by
  have hY := isCompleteNFoldSegal_homSpace hX u x
  have := EC.isEquivalence
  let Q := threeFunctor P N N
  have : Q.IsEquivalence := isEquivalence_threeFunctor P N N
  obtain ⟨E, ι, _, H, Θ, w, hE, _, hH, _, hΘa, hΘl, ⟨d⟩, hu⟩ := exists_regularLift P N
  let R := threeFunctor P (vectRegular E) (vectRegular E)
  obtain ⟨F, _, ⟨k⟩⟩ := exists_monoidal_regularCoord P hX EC (G ⋙ H.inv) (hG.comp hH.inv)
  let L := ι ⋙ unmopFunctor (EndMonoidal N)
  let l : (EC.realize ⋙ F) ⋙ L ⋙ Q ≅ G ⋙ Θ :=
    readThroughLabels (J := (endCoord (regularUnit E)).inv ⋙ R) k d
  let g := EC.realize.inv ⋙ G ⋙ Q.inv
  let m : F ⋙ L ≅ g ⋙ labelFunctor P Θ := labelsIso l
  have : IsSemisimple Φ.carrier := hΦ.1.toIsSemisimple
  obtain ⟨hf, -, hb⟩ := isSemisimple_endomorphisms N
  have := hb
  have : HasFiniteBiproducts Φ.carrier :=
    IsLocallyFinite.hasFiniteBiproducts ℂ Φ.carrier
  have : g.Additive := by
    have : (EC.realize.inv ⋙ G ⋙ Q.inv).IsLeftAdjoint := inferInstance
    have : g.IsLeftAdjoint := this
    have := hasBinaryBiproducts_of_finite_biproducts Φ.carrier
    have : HasZeroObject Φ.carrier := hasZeroObject_of_hasFiniteBiproducts _
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts g
    exact Functor.additive_of_preservesBinaryBiproducts _
  have : (labelFunctor P Θ).Additive := hΘa
  have : (g ⋙ labelFunctor P Θ).Additive := inferInstance
  have : (F ⋙ L).Additive := Functor.additive_of_iso m.symm
  have : (g ⋙ labelFunctor P Θ).Linear ℂ := ⟨fun {c c'} η z =>
    (congrArg (labelFunctor P Θ).map (hlin z η)).trans (hΘl z _)⟩
  have : (F ⋙ L).Linear ℂ := Functor.linear_of_iso ℂ m.symm
  let ι' : Φ.carrier ⥤ (EndMonoidal N)ᴹᵒᵖ := F ⋙ ι
  let _ : ι'.Monoidal := inferInstanceAs (F ⋙ ι).Monoidal
  have hor : ∀ n, IsRightExactLinear ℂ (RegularFactor.orbitAt ι' n) := fun n => by
    have : (RegularFactor.orbitAt ι' n).Additive :=
      ⟨fun {_ _ η θ} => congrArg (fun t => t.1.app n) ((F ⋙ L).map_add (f := η) (g := θ))⟩
    have : (RegularFactor.orbitAt ι' n).Linear ℂ :=
      ⟨fun η z => congrArg (fun t => t.1.app n) ((F ⋙ L).map_smul z η)⟩
    have : IsLocallyFinite ℂ N.carrier := N.isFiniteAbelian.toIsLocallyFinite
    exact ⟨inferInstance, inferInstance,
      preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite ℂ _⟩
  obtain ⟨c, hc⟩ := RegularFactor.exists_composite_regular ι' hor
  refine ⟨RegularFactor.bimodule ι' hor, ‹IsSemisimple N.carrier›, ?_⟩
  have h : HasWhiskerFactor (n := 0) P.complete (G ⋙ Θ) (P.one (vectRegular Φ))
      (P.one (RegularFactor.bimodule ι' hor)) := by
    let J' := (endCoord (regularUnit Φ)).inv
    refine hasWhiskerFactor_induced P c (EC.realize ⋙ J') (G ⋙ Θ) fun s => ?_
    obtain ⟨K, hK⟩ := exists_isInduced c c (J'.obj (EC.realize.obj s)) (𝟙 _)
    obtain ⟨j⟩ := hc _ K hK
    let i : (J'.obj (EC.realize.obj s)).toFunctor.obj (𝟙_ Φ.carrier) ≅ EC.realize.obj s :=
      (endCoordIso (regularUnit Φ) (J'.obj _)).symm ≪≫
        MonoidalCategory.leftUnitor (C := Φ.carrier)
          ((endCoord (regularUnit Φ)).obj (J'.obj _)) ≪≫
          (endCoord (regularUnit Φ)).asEquivalence.counitIso.app _
    exact ⟨K, hK, ⟨(l.app s).symm ≪≫ (Q.mapIso (j ≪≫ (ι'.mapIso i).unmop)).symm⟩⟩
  exact h.congr (Iso.refl _) (Iso.refl _) w fun s => by
    rw [show hoCat.homMk ((G ⋙ Θ).obj s).as = _ from hu (G.obj s)]
    simp

end HigherFusion

end
