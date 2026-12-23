/-
The double loops at a finite tensor category are labelled by its Drinfeld centre.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.DoubleLoops.PresentationLoops
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.PresentationLinear
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.ScalarExistence
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.LoopExists
import Canon.Lemmas.HigherFusion.GappedBoundary.HomogeneousFunctor
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.RegularEndEquiv
import Canon.Lemmas.TensorCat.CentreFunctor.BimoduleEnd
import Canon.Lemmas.TensorCat.TCSep.RegularActCenterIso

/-!
# Double loops labelled by the Drinfeld centre

The endofunctors `- ⊙ᵣ z` of the regular bimodule category of `C` exhaust its endofunctors, and
an identification of that bimodule category with the identity of `C` conjugates them onto the
double loops at `C`, products with scalars going to products. So a functor from the double loops
to the centre that turns products into multiples and fixes the labels up to isomorphism is an
equivalence.

* `HigherFusion.exists_labelledLoops`: the equivalence from the centre.
* `HigherFusion.exists_loopComparisons_of_labels`: comparisons of double loops with the centre.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
  TensorCat.FinBimodCat
open FusionFieldTheory (threeFunctor isEquivalence_threeFunctor isCompleteNFoldSegal_oneHom)
open FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace HigherFusion

section Arrows

variable {Y : NUpleSimplicialSpace.{0} 2} (hY : IsCompleteNFoldSegal Y) {a b c : Y.Obj}

/-- The composite of two classes of arrows is the composite of their 1-morphisms. -/
theorem nonempty_arr_compositionFunctor (l : (Y.homSpace a b).Obj) (m : (Y.homSpace b c).Obj) :
    Nonempty (arr (n := 0) hY
        ((FusionFieldTheory.Core.compositionFunctor a b c hY).obj (hoCat.mk l, hoCat.mk m)).as ≅
      arr (n := 0) hY l ≫ arr (n := 0) hY m) := by
  have := FusionFieldTheory.Core.isEquivalence_witnessPair a b c hY
  let e := (FusionFieldTheory.Core.witnessPair a b c).asEquivalence
  let t := e.inverse.obj (hoCat.mk l, hoCat.mk m)
  let i := e.counitIso.app (hoCat.mk l, hoCat.mk m)
  exact ⟨(compIso (n := 0) hY t.as).symm ≪≫
    Bicategory.whiskerRightIso (g := arr (n := 0) hY l) ((arrFunctor (n := 0) hY a b).mapIso
      ((CategoryTheory.Prod.fst _ _).mapIso i))
      (arr (n := 0) hY (objMap (Y.compSecond a b c) t.as)) ≪≫
    Bicategory.whiskerLeftIso (arr (n := 0) hY l) ((arrFunctor (n := 0) hY b c).mapIso
      ((CategoryTheory.Prod.snd _ _).mapIso i))⟩

/-- Inverse classes of arrows compose to the identity 1-morphism. -/
theorem nonempty_comp_arr_id (f : (Y.homSpace a b).Obj) (g : (Y.homSpace b a).Obj)
    (h : hoCat.homMk f ≫ hoCat.homMk g = 𝟙 _) :
    Nonempty (arr (n := 0) hY f ≫ arr (n := 0) hY g ≅ 𝟙 (pt (n := 0) hY a)) := by
  obtain ⟨k, hk, ⟨i⟩⟩ := exists_comp_arr_iso (n := 0) hY f g
  obtain ⟨j⟩ := nonempty_arr_iso (n := 0) hY (hk.trans (h.trans (hoCat.homMk_idHom a).symm))
  exact ⟨i ≪≫ j ≪≫ arrIdIso (n := 0) hY a⟩

/-- Conjugation along equivalent objects, by composition with arrows of inverse classes, is
conjugation of 1-morphisms by one equivalence. -/
theorem exists_conjugation (h : IsEquivalentObj Y a b) :
    ∃ (e : pt (n := 0) hY a ≌ pt (n := 0) hY b) (f : (Y.homSpace a b).Obj)
      (g : (Y.homSpace b a).Obj),
      IsIso (hoCat.homMk f) ∧ IsIso (hoCat.homMk g) ∧
        ∀ x : hoCat (Y.homSpace a a), Nonempty ((arrFunctor (n := 0) hY b b).obj
          ((FusionFieldTheory.Core.compositionFunctor b a b hY).obj
            ((FusionFieldTheory.Core.compositionFunctor b a a hY).obj (hoCat.mk g, x),
              hoCat.mk f)) ≅
          (e.inv ≫ arr (n := 0) hY x.as ≫ e.hom : pt (n := 0) hY b ⟶ pt (n := 0) hY b)) := by
  obtain ⟨j⟩ := hoCat.nonempty_iso_of_isEquivalentObj h
  obtain ⟨f, hf⟩ := hoCat.exists_homMk_eq hY.1.isSegalSpace_zeroSlice j.hom
  obtain ⟨g, hg⟩ := hoCat.exists_homMk_eq hY.1.isSegalSpace_zeroSlice j.inv
  obtain ⟨u⟩ := nonempty_comp_arr_id hY f g (by rw [hf, hg, j.hom_inv_id])
  obtain ⟨v⟩ := nonempty_comp_arr_id hY g f (by rw [hf, hg, j.inv_hom_id])
  refine ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := arr (n := 0) hY f)
      (g := arr (n := 0) hY g) u.symm v, f, g, hf ▸ j.isIso_hom, hg ▸ j.isIso_inv, fun x => ?_⟩
  obtain ⟨i⟩ := nonempty_arr_compositionFunctor hY
    ((FusionFieldTheory.Core.compositionFunctor b a a hY).obj (hoCat.mk g, x)).as f
  obtain ⟨i'⟩ := nonempty_arr_compositionFunctor hY g x.as
  exact ⟨i ≪≫ Bicategory.whiskerRightIso i' _ ≪≫ α_ _ _ _⟩

end Arrows

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)
  (C : FinTensorCat.{0, 0, 1} ℂ)

/-- The endofunctors `- ⊙ᵣ z` exhaust those of the regular bimodule category. -/
theorem isEquivalence_actCenterRight_regular : (regular C).actCenterRight.IsEquivalence := by
  have : ∀ X : C.carrier, Limits.PreservesFiniteColimits (MonoidalCategory.tensorLeft X) :=
    fun X => (C.tensor_bilinear.1 X).2.2
  let i : RegularEnd.ofCenter (C := C.carrier) ℂ ≅ (regular C).actCenter :=
    NatIso.ofComponents (fun z => isoMk₂ (M := regular C) (N := regular C) (fun m => Iso.refl _)
      (fun g => (Category.comp_id _).trans (Category.id_comp _).symm)
      (fun c m => by
        refine Eq.trans ?_ (Category.id_comp _).symm
        refine (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id (C := C.carrier) _ _)).trans ?_
        exact Category.comp_id _)
      (fun m d => by
        refine Eq.trans ?_ (Category.id_comp _).symm
        refine (congrArg (_ ≫ ·) (MonoidalCategory.id_whiskerRight (C := C.carrier) _ _)).trans ?_
        exact Category.comp_id _))
      (fun {z z'} f => BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m =>
        (Category.comp_id _).trans (Category.id_comp _).symm)))
  have h₀ : (RegularEnd.ofCenter (C := C.carrier) ℂ).IsEquivalence :=
    (RegularEnd.equivalence (k := ℂ) (C := C.carrier)).isEquivalence_functor
  exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ (NatIso.ofComponents (regularActCenterIso C)
    fun f => regularActCenterIso_hom_naturality C f)
      (@Functor.isEquivalence_of_iso _ _ _ _ _ _ i h₀)

variable {C}

/-- Products with a scalar of endofunctors `- ⊙ᵣ z`. -/
theorem isUnitMultiple_actCenterRight {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))}
    {φ : a ⟶ a} {w : ℂ} (hφ : IsUnitMultiple φ (vectScalar P 1) (vectScalar P w))
    {z z' : DrinfeldCenter C.carrier} (f : z ⟶ z') :
    IsUnitMultiple φ
      ((threeFunctor P (regular C) (regular C)).map ((regular C).actCenterRight.map f))
      ((threeFunctor P (regular C) (regular C)).map
        ((regular C).actCenterRight.map (w • f))) := by
  have := isEquivalence_threeFunctor P (regular C) (regular C)
  let T := threeFunctor P (regular C) (regular C)
  obtain ⟨-, -, -, -, i, -⟩ := id hφ
  obtain ⟨θ, hθ⟩ := exists_isUnitMultiple P.monoidal φ (T.map ((regular C).actCenterRight.map f))
    ((hoCat.map (closedTwoUnit (A.map (SegalGamma.unitHom (1 : ℕ))))).mapIso
      (nonempty_iso_closedTwoZero (P.monoidal.2 (0 : ℕ)).1
        P.monoidal.1.isWeakEquivalence_toUnit_obj_zero _ _).some ≪≫ i)
  obtain ⟨θ₀, rfl⟩ := T.map_surjective θ
  have key : T.inv.map (T.map θ₀) = w • T.inv.map (T.map ((regular C).actCenterRight.map f)) :=
    inv_map_eq_smul_regular P hφ hθ
  have e : θ₀ = w • (regular C).actCenterRight.map f := by
    let U := T.asEquivalence
    have h₁ := U.inv_fun_map _ _ θ₀
    have h₂ := U.inv_fun_map _ _ ((regular C).actCenterRight.map f)
    rw [← cancel_epi (U.unitInv.app _), ← cancel_mono (U.unit.app _)]
    simp only [Category.assoc, Linear.comp_smul, Linear.smul_comp]
    exact h₁.symm.trans (key.trans (congrArg (w • ·) h₂))
  subst e
  refine cast (congrArg (fun t =>
    IsUnitMultiple φ (T.map ((regular C).actCenterRight.map f)) (T.map t)) ?_) hθ
  refine BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => ?_))
  obtain ⟨_, hl, -⟩ := (regular C).rightAction_bilinear.2 m
  exact ((hl.map_smul f.f w).symm)

/-- **Double loops are labelled by the centre.** The endofunctors `- ⊙ᵣ z` conjugated by an
identification `b₀` of the regular bimodule category with the identity of `C` form an equivalence
with the double loops at `C` that takes scalar multiples to products. -/
theorem exists_labelledLoops :
    ∃ (b₀ : twoPt P (regular C) ≌ idPt (P.obj C) P.complete)
      (J : DrinfeldCenter C.carrier ⥤ hoCat (((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj C)).homSpace
        ((A.obj (1 : ℕ)).idHom (P.obj C)) ((A.obj (1 : ℕ)).idHom (P.obj C)))),
      J.IsEquivalence ∧
        (∀ {z z' : DrinfeldCenter C.carrier} (w : ℂ) (f : z ⟶ z'),
          IsMultipleBy (fun {_} φ => IsUnitMultiple φ (vectScalar P 1) (vectScalar P w))
            (J.map f) (J.map (w • f))) ∧
        ∀ z, Nonempty ((arrFunctor (isCompleteNFoldSegal_oneHom P C C) _ _).obj (J.obj z) ≅
          labelledLoop P b₀ z) := by
  have hY := isCompleteNFoldSegal_oneHom P C C
  have key := @exists_conjugation _ hY (P.one (regular C)) ((A.obj (1 : ℕ)).idHom (P.obj C))
    (P.one_regular C)
  dsimp only [Nat.reduceAdd] at key
  obtain ⟨b₀, f, g, hf, hg, hx⟩ := key
  have := isEquivalence_threeFunctor P (regular C) (regular C)
  have := isEquivalence_actCenterRight_regular C
  let L := Prod.sectR (hoCat.mk g) _ ⋙
    FusionFieldTheory.Core.compositionFunctor ((A.obj (1 : ℕ)).idHom (P.obj C))
      (P.one (regular C)) (P.one (regular C)) hY
  let R := Prod.sectL _ (hoCat.mk f) ⋙
    FusionFieldTheory.Core.compositionFunctor ((A.obj (1 : ℕ)).idHom (P.obj C))
      (P.one (regular C)) ((A.obj (1 : ℕ)).idHom (P.obj C)) hY
  have : L.IsEquivalence := isEquivalence_compositionFunctor_left hY g
  have : R.IsEquivalence := isEquivalence_compositionFunctor_right hY f
  refine ⟨b₀, (regular C).actCenterRight ⋙ threeFunctor P (regular C) (regular C) ⋙ L ⋙ R,
    inferInstance, fun {z z'} w η => ?_, fun z => ?_⟩
  · obtain ⟨c, φ, hφ⟩ := exists_isUnitMultiple_vectScalar P w
    exact ⟨_, φ, hφ, ((isUnitMultiple_actCenterRight P hφ η).compositionFunctor_left P.monoidal
      (𝟙 (hoCat.mk g))).compositionFunctor P.monoidal (𝟙 (hoCat.mk f))⟩
  · exact hx ((threeFunctor P (regular C) (regular C)).obj ((regular C).actCenterRight.obj z))

/-- **Comparisons of double loops with the centre.** Let `G` be a braided functor from a category
of double loops at a semisimple `C` to its centre that turns products with scalars into multiples
and takes the loop labelled by `z` to `z` up to isomorphism. Then `G` is an equivalence, so its
composite with the comparisons is a comparison with the centre. -/
theorem exists_loopComparisons_of_labels [IsSemisimple (DrinfeldCenter C.carrier)]
    [IsLocallyFinite ℂ (DrinfeldCenter C.carrier)] {B : Type 1} [Category.{0} B]
    [MonoidalCategory B] [BraidedCategory B]
    (c₁ : GridComparisons (A.obj (1 : ℕ)) (P.obj C) B) (G : B ⥤ DrinfeldCenter C.carrier)
    [G.Braided]
    (hG : IsLinearFor (fun w {_ _} η θ => IsMultipleBy (fun {_} φ =>
      IsUnitMultiple φ (vectScalar P 1) (vectScalar P w)) η θ) (c₁.realize ⋙ G))
    (J : DrinfeldCenter C.carrier ⥤ hoCat (((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj C)).homSpace
      ((A.obj (1 : ℕ)).idHom (P.obj C)) ((A.obj (1 : ℕ)).idHom (P.obj C)))) [J.IsEquivalence]
    (hJ : ∀ {z z' : DrinfeldCenter C.carrier} (w : ℂ) (f : z ⟶ z'),
      IsMultipleBy (fun {_} φ => IsUnitMultiple φ (vectScalar P 1) (vectScalar P w))
        (J.map f) (J.map (w • f)))
    (e : ∀ z, Nonempty (G.obj (c₁.realize.obj (J.obj z)) ≅ z)) :
    ∃ c : GridComparisons (A.obj (1 : ℕ)) (P.obj C) (DrinfeldCenter C.carrier),
      IsLinearFor (fun w {_ _} η θ => IsMultipleBy (fun {_} φ =>
        IsUnitMultiple φ (vectScalar P 1) (vectScalar P w)) η θ) c.realize := by
  have := c₁.isEquivalence
  have hK : ((J ⋙ c₁.realize) ⋙ G).IsEquivalence :=
    isEquivalence_of_map_smul_of_obj_iso (k := ℂ) _ (fun w f => hG w _ _ (hJ w f)) e
  have : G.IsEquivalence := Functor.isEquivalence_of_comp_left (J ⋙ c₁.realize) G
  exact ⟨c₁.push G, hG⟩

end HigherFusion

end
