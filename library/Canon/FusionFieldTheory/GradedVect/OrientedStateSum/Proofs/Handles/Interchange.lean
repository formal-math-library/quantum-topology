/-
Interchange: composition witnesses commute with composition.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Whisker
import Canon.FusionFieldTheory.Proofs.Core.CompositionNatural
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.Contractible

/-!
# Interchange in a complete 3-fold Segal space

The composition witnesses of a complete 3-fold Segal space form a complete 2-fold Segal space
whose arrows between two witnesses are pairs of arrows between their short sides. So composition
along the first direction is a functor of two arrows, from pairs to arrows between the long sides,
and it commutes with composition along the second direction, naturally.

* `FusionFieldTheory.Handles.pairFunctor`: a functor of pairs of arrows, compatible with
  composition.
* `FusionFieldTheory.Handles.horizontalFunctor`: composition along the first direction.
* `FusionFieldTheory.Handles.horizontalIso`: its values at arrows of witnesses.
* `FusionFieldTheory.Handles.nonempty_interchange`: **interchange.**
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace FusionFieldTheory.Handles

open HigherCat NUpleSimplicialSpace Core

variable {X : NUpleSimplicialSpace.{u} 3} (hX : IsCompleteNFoldSegal X) {p q r : X.Obj}

include hX in
/-- The composition witnesses over three objects of a complete 3-fold Segal space form a complete
2-fold Segal space. -/
theorem isCompleteNFoldSegal_compSpace (p q r : X.Obj) :
    IsCompleteNFoldSegal (X.compSpace p q r) :=
  ⟨hX.1.compSpace p q r,
    fun M => kanComplex_compSpace_obj (fun M => hX.2.1 M.unop) p q r (op M),
    fun i => SatisfiesCSS.hoPullbackFunctor _ _ ((hX.2.2 i.succ).curry_obj ⦋2⦌)
      (((hX.2.2 i.succ).curry_obj ⦋0⦌).tensor
        (((hX.2.2 i.succ).curry_obj ⦋0⦌).tensor ((hX.2.2 i.succ).curry_obj ⦋0⦌)))
      (satisfiesCSS_const_point i)⟩

section Pairs

variable {V A B C : NUpleSimplicialSpace.{u} 2} (α : V ⟶ A) (β : V ⟶ B) (γ : V ⟶ C)

/-- The pairs of arrows under the arrows between two objects. -/
noncomputable abbrev homPair (v v' : V.Obj) :
    hoCat (V.homSpace v v') ⥤ hoCat (A.homSpace (objMap α v) (objMap α v')) ×
      hoCat (B.homSpace (objMap β v) (objMap β v')) :=
  (hoCat.map (homSpaceMap α v v')).prod' (hoCat.map (homSpaceMap β v v'))

variable (hpair : ∀ v v', (homPair α β v v').IsEquivalence)

/-- Where arrows are pairs of arrows, the third map gives a functor of the pair. -/
noncomputable def pairFunctor (v v' : V.Obj) :
    hoCat (A.homSpace (objMap α v) (objMap α v')) × hoCat (B.homSpace (objMap β v) (objMap β v')) ⥤
      hoCat (C.homSpace (objMap γ v) (objMap γ v')) :=
  have := hpair v v'
  (homPair α β v v').inv ⋙ hoCat.map (homSpaceMap γ v v')

/-- Its values at the pairs of arrows. -/
noncomputable def pairFunctorIso (v v' : V.Obj) :
    homPair α β v v' ⋙ pairFunctor α β γ hpair v v' ≅ hoCat.map (homSpaceMap γ v v') :=
  have := hpair v v'
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (homPair α β v v').asEquivalence.unitIso.symm _ ≪≫
      Functor.leftUnitor _

variable (hV : IsCompleteNFoldSegal V) (hA : IsCompleteNFoldSegal A) (hB : IsCompleteNFoldSegal B)
  (hC : IsCompleteNFoldSegal C) (v v' v'' : V.Obj)

include hV in
/-- A functor of pairs of arrows commutes with composition, naturally. -/
theorem nonempty_pairFunctor_comp :
    Nonempty ((pairFunctor α β γ hpair v v').prod (pairFunctor α β γ hpair v' v'') ⋙
        compositionFunctor _ (objMap γ v') _ hC ≅
      ((CategoryTheory.Prod.fst _ _).prod (CategoryTheory.Prod.fst _ _) ⋙
          compositionFunctor _ (objMap α v') _ hA).prod'
        ((CategoryTheory.Prod.snd _ _).prod (CategoryTheory.Prod.snd _ _) ⋙
          compositionFunctor _ (objMap β v') _ hB) ⋙ pairFunctor α β γ hpair v v'') := by
  obtain ⟨i₁⟩ := exists_compositionFunctor_natural hV hA α v v' v''
  obtain ⟨i₂⟩ := exists_compositionFunctor_natural hV hB β v v' v''
  obtain ⟨i₃⟩ := exists_compositionFunctor_natural hV hC γ v v' v''
  have := hpair v v'
  have := hpair v' v''
  let K := ((CategoryTheory.Prod.fst _ _).prod (CategoryTheory.Prod.fst _ _) ⋙
      compositionFunctor (objMap α v) (objMap α v') (objMap α v'') hA).prod'
    ((CategoryTheory.Prod.snd _ _).prod (CategoryTheory.Prod.snd _ _) ⋙
      compositionFunctor (objMap β v) (objMap β v') (objMap β v'') hB)
  let E := (homPair α β v v').prod (homPair α β v' v'')
  have : E.IsEquivalence :=
    ((homPair α β v v').asEquivalence.prod (homPair α β v' v'').asEquivalence).isEquivalence_functor
  let cV := compositionFunctor v v' v'' hV
  let c₃ := compositionFunctor (objMap γ v) (objMap γ v') (objMap γ v'') hC
  let a : E ⋙ (pairFunctor α β γ hpair v v').prod (pairFunctor α β γ hpair v' v'') ≅
      (hoCat.map (homSpaceMap γ v v')).prod (hoCat.map (homSpaceMap γ v' v'')) :=
    NatIso.ofComponents (fun x => Iso.prod ((pairFunctorIso α β γ hpair v v').app x.1)
        ((pairFunctorIso α β γ hpair v' v'').app x.2))
      fun f => Prod.ext ((pairFunctorIso α β γ hpair v v').hom.naturality f.1)
        ((pairFunctorIso α β γ hpair v' v'').hom.naturality f.2)
  let b : cV ⋙ homPair α β v v'' ≅ E ⋙ K :=
    NatIso.ofComponents (fun x => Iso.prod (i₁.app x) (i₂.app x))
      fun f => Prod.ext (i₁.hom.naturality f) (i₂.hom.naturality f)
  let κ : E ⋙ ((pairFunctor α β γ hpair v v').prod (pairFunctor α β γ hpair v' v'') ⋙ c₃) ≅
      E ⋙ (K ⋙ pairFunctor α β γ hpair v v'') :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight a c₃ ≪≫ i₃.symm ≪≫
      Functor.isoWhiskerLeft cV (pairFunctorIso α β γ hpair v v'').symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight b _ ≪≫
      Functor.associator _ _ _
  exact ⟨((Functor.whiskeringLeft _ _ _).obj E).preimageIso κ⟩

end Pairs

/-- Composition along the first direction of arrows between the short sides of two witnesses. -/
noncomputable def horizontalFunctor (w w' : (X.compSpace p q r).Obj) :
    hoCat ((X.homSpace p q).homSpace (objMap (X.compFirst p q r) w)
        (objMap (X.compFirst p q r) w')) ×
      hoCat ((X.homSpace q r).homSpace (objMap (X.compSecond p q r) w)
        (objMap (X.compSecond p q r) w')) ⥤
      hoCat ((X.homSpace p r).homSpace (objMap (X.compComposite p q r) w)
        (objMap (X.compComposite p q r) w')) :=
  pairFunctor _ _ (X.compComposite p q r) (Colour.isEquivalence_witnessHomPair hX p q r) w w'

/-- At an arrow of witnesses it is the arrow between their long sides. -/
noncomputable def horizontalIso (w w' : (X.compSpace p q r).Obj) :
    Colour.witnessHomPair (X := X) p q r w w' ⋙ horizontalFunctor hX w w' ≅
      hoCat.map (homSpaceMap (X.compComposite p q r) w w') :=
  pairFunctorIso _ _ (X.compComposite p q r) (Colour.isEquivalence_witnessHomPair hX p q r) w w'

variable (w w' w'' : (X.compSpace p q r).Obj)

/-- **Interchange.** Composition along the first direction commutes with composition along the
second, naturally. -/
theorem nonempty_interchange :
    Nonempty ((horizontalFunctor hX w w').prod (horizontalFunctor hX w' w'') ⋙
        compositionFunctor _ (objMap (X.compComposite p q r) w') _
          (isCompleteNFoldSegal_homSpace hX p r) ≅
      ((CategoryTheory.Prod.fst _ _).prod (CategoryTheory.Prod.fst _ _) ⋙
          compositionFunctor _ (objMap (X.compFirst p q r) w') _
            (isCompleteNFoldSegal_homSpace hX p q)).prod'
        ((CategoryTheory.Prod.snd _ _).prod (CategoryTheory.Prod.snd _ _) ⋙
          compositionFunctor _ (objMap (X.compSecond p q r) w') _
            (isCompleteNFoldSegal_homSpace hX q r)) ⋙ horizontalFunctor hX w w'') :=
  nonempty_pairFunctor_comp _ _ _ _ (isCompleteNFoldSegal_compSpace hX p q r) _ _ _ w w' w''

end FusionFieldTheory.Handles
