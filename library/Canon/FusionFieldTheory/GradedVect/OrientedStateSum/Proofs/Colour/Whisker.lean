/-
Whiskering of arrows between arrows by a composition witness.
-/
import Canon.FusionFieldTheory.Proofs.Core.Composition
import Canon.FusionFieldTheory.Proofs.Core.Endpoints

/-!
# Whiskering by a composition witness

In a complete 3-fold Segal space the arrows between two composition witnesses have the homotopy
category of pairs of arrows between their short sides. So at a witness `t` there is a functor
from the endomorphisms of its first side to those of its long side, whiskering by its second side.

* `FusionFieldTheory.Colour.isEquivalence_witnessHomPair`: arrows of witnesses are pairs.
* `FusionFieldTheory.Colour.whisker`, `whiskerIso`: whiskering, and its values.
* `FusionFieldTheory.Colour.eq_id_of_map_eq_id`: if whiskering detects the identity, the second
  and the long side together detect it among automorphisms of arrows of witnesses.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace FusionFieldTheory.Colour

open HigherCat NUpleSimplicialSpace

variable {X : NUpleSimplicialSpace.{u} 3} (hX : IsCompleteNFoldSegal X) (f g h : X.Obj)

include hX

/-- In a complete 3-fold Segal space the two short sides of composition witnesses are levelwise
an equivalence to pairs of composable arrows. -/
theorem isWeakEquivalence_compEdges_app (m : (Fin 2 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((X.compEdges f g h).app m) := by
  have hS := hX.1.1.isSegalSpace_curry_comp_evaluation m.unop
  have := hS.1 0
  have := hS.1 1
  have := hS.1 2
  let e := (X.map (toZero ((consFunctor 2).obj (⦋0⦌, m.unop))).op).app (op ⦋0⦌)
  have key : IsWeakEquivalence
      (lift (compSpace.first (X.curry ⋙ (evaluation _ _).obj m) (e f) (e g) (e h))
        (compSpace.second (X.curry ⋙ (evaluation _ _).obj m) (e f) (e g) (e h))) :=
    isWeakEquivalence_lift_hoPullback_map_δ (X.curry ⋙ (evaluation _ _).obj m)
      hS.isHomotopyPullback_δ.isWeakEquivalence_lift _ _ _ _
  exact key

/-- The two short sides are levelwise an equivalence from the arrows between two witnesses to
pairs of arrows between their short sides. -/
theorem isWeakEquivalence_homEdges_app (w w' : (X.compSpace f g h).Obj)
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence
      ((lift (homSpaceMap (X.compFirst f g h) w w')
        (homSpaceMap (X.compSecond f g h) w w')).app K) := by
  have kX : ∀ M, SSet.KanComplex (X.obj M) := fun M => hX.2.1 M.unop
  have k₁ := fun M => kanComplex_homSpace_obj kX f g M
  have k₂ := fun M => kanComplex_homSpace_obj kX g h M
  have kp : ∀ M, SSet.KanComplex ((X.homSpace f g ⊗ X.homSpace g h).obj M) := fun M =>
    have := k₁ M
    have := k₂ M
    kanComplex_tensor _ _
  have hE : IsWeakEquivalence ((homSpaceMap (X.compEdges f g h) w w').app K) :=
    isWeakEquivalence_homSpaceMapOfEq_app (X.compEdges f g h) rfl rfl
      (kanComplex_compSpace_obj kX f g h) kp (isWeakEquivalence_compEdges_app hX f g h) K
  have := isIso_lift_homSpaceMap_app (fst (X.homSpace f g) (X.homSpace g h)) (snd _ _)
    (isIso_lift_fst_snd_app _ _) (objMap (X.compEdges f g h) w) (objMap (X.compEdges f g h) w') K
  have e : homSpaceMap (X.compEdges f g h) w w' ≫
      lift (homSpaceMap (fst (X.homSpace f g) (X.homSpace g h)) _ _) (homSpaceMap (snd _ _) _ _) =
      lift (homSpaceMap (X.compFirst f g h) w w') (homSpaceMap (X.compSecond f g h) w w') := by
    rw [comp_lift]
    exact congrArg₂ lift (homSpaceMap_comp _ _ _ _).symm (homSpaceMap_comp _ _ _ _).symm
  rw [← e, NatTrans.comp_app]
  have k' : IsWeakEquivalence ((lift (homSpaceMap (fst (X.homSpace f g) (X.homSpace g h))
      (objMap (X.compEdges f g h) w) (objMap (X.compEdges f g h) w'))
      (homSpaceMap (snd _ _) _ _)).app K) := @isWeakEquivalence_of_isIso _ _ _ this
  exact hE.comp k'

/-- The pairs of arrows under an arrow between two composition witnesses. -/
noncomputable abbrev witnessHomPair (w w' : (X.compSpace f g h).Obj) :
    hoCat ((X.compSpace f g h).homSpace w w') ⥤
      hoCat ((X.homSpace f g).homSpace (objMap (X.compFirst f g h) w)
          (objMap (X.compFirst f g h) w')) ×
        hoCat ((X.homSpace g h).homSpace (objMap (X.compSecond f g h) w)
          (objMap (X.compSecond f g h) w')) :=
  (hoCat.map (homSpaceMap (X.compFirst f g h) w w')).prod'
    (hoCat.map (homSpaceMap (X.compSecond f g h) w w'))

/-- Arrows between two witnesses are pairs of arrows between their short sides. -/
theorem isEquivalence_witnessHomPair (w w' : (X.compSpace f g h).Obj) :
    (witnessHomPair (X := X) f g h w w').IsEquivalence := by
  have kX : ∀ M, SSet.KanComplex (X.obj M) := fun M => hX.2.1 M.unop
  have h₀ := (hX.1.compSpace f g h).homSpace w w'
  have h₁ := (hX.1.homSpace f g).homSpace (objMap (X.compFirst f g h) w)
    (objMap (X.compFirst f g h) w')
  have h₂ := (hX.1.homSpace g h).homSpace (objMap (X.compSecond f g h) w)
    (objMap (X.compSecond f g h) w')
  have := Core.isEquivalence_hoCatPair h₁ h₂
  let Φ := lift (homSpaceMap (X.compFirst f g h) w w') (homSpaceMap (X.compSecond f g h) w w')
  have : (hoCat.map Φ).IsEquivalence :=
    HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal h₀ (isNFoldSegal_tensor h₁ h₂) Φ
      (isDwyerKanEquivalence_of_forall_isWeakEquivalence _
        (fun K => kanComplex_homSpace_obj (kanComplex_compSpace_obj kX f g h) w w' K)
        (fun K =>
          have := kanComplex_homSpace_obj (fun M => kanComplex_homSpace_obj kX f g M)
            (objMap (X.compFirst f g h) w) (objMap (X.compFirst f g h) w') K
          have := kanComplex_homSpace_obj (fun M => kanComplex_homSpace_obj kX g h M)
            (objMap (X.compSecond f g h) w) (objMap (X.compSecond f g h) w') K
          kanComplex_tensor _ _)
        (isWeakEquivalence_homEdges_app hX f g h w w'))
  have e : hoCat.map Φ ⋙ Core.hoCatPair _ _ = witnessHomPair (X := X) f g h w w' := by
    have e₁ : hoCat.map Φ ⋙ hoCat.map (fst _ _) =
        hoCat.map (homSpaceMap (X.compFirst f g h) w w') := by
      rw [← hoCat.map_comp, lift_fst]
    have e₂ : hoCat.map Φ ⋙ hoCat.map (snd _ _) =
        hoCat.map (homSpaceMap (X.compSecond f g h) w w') := by
      rw [← hoCat.map_comp, lift_snd]
    exact congrArg₂ Functor.prod' e₁ e₂
  rw [← e]
  infer_instance

omit hX in
/-- A functor that is the identity on an endomorphism is so on its transport along an
equivalence. -/
theorem map_inv_map_eq_id {C D T : Type*} [Category C] [Category D] [Category T] (E : C ⥤ D)
    [E.IsEquivalence] (F : C ⥤ T) {v : C} {γ : v ⟶ v} (h : F.map γ = 𝟙 _) :
    F.map (E.inv.map (E.map γ)) = 𝟙 _ := by
  have hn := E.asEquivalence.unitIso.hom.naturality γ
  dsimp at hn
  have := congrArg F.map hn
  simp only [Functor.map_comp, h, Category.id_comp] at this
  exact (cancel_epi (F.map (E.asEquivalence.unitIso.hom.app v))).1
    (this.symm.trans (Category.comp_id _).symm)

/-- Whiskering the endomorphisms of the first side of a witness by the second side. -/
noncomputable def whisker (t : (X.compSpace f g h).Obj) :
    hoCat ((X.homSpace f g).homSpace (objMap (X.compFirst f g h) t)
        (objMap (X.compFirst f g h) t)) ⥤
      hoCat ((X.homSpace f h).homSpace (objMap (X.compComposite f g h) t)
        (objMap (X.compComposite f g h) t)) :=
  have := isEquivalence_witnessHomPair hX f g h t t
  (𝟭 _).prod' ((Functor.const _).obj
      (hoCat.mk ((X.homSpace g h).idHom (objMap (X.compSecond f g h) t)))) ⋙
    (witnessHomPair (X := X) f g h t t).inv ⋙
      hoCat.map (homSpaceMap (X.compComposite f g h) t t)

/-- The value of whiskering at the first side of an arrow of witnesses whose second side is the
identity. -/
noncomputable def whiskerIso (t : (X.compSpace f g h).Obj)
    (v : hoCat ((X.compSpace f g h).homSpace t t))
    (j : (hoCat.map (homSpaceMap (X.compSecond f g h) t t)).obj v ≅
      hoCat.mk ((X.homSpace g h).idHom (objMap (X.compSecond f g h) t))) :
    (whisker hX f g h t).obj ((hoCat.map (homSpaceMap (X.compFirst f g h) t t)).obj v) ≅
      (hoCat.map (homSpaceMap (X.compComposite f g h) t t)).obj v :=
  have := isEquivalence_witnessHomPair hX f g h t t
  (hoCat.map (homSpaceMap (X.compComposite f g h) t t)).mapIso
    ((witnessHomPair (X := X) f g h t t).inv.mapIso (Iso.prod (Iso.refl _) j.symm) ≪≫
      ((witnessHomPair (X := X) f g h t t).asEquivalence.unitIso.app v).symm)

/-- When whiskering detects the identity among the automorphisms of the first side of an arrow of
witnesses, whose second side is the identity, the second and the long side together detect it
among the automorphisms of this arrow. -/
theorem eq_id_of_map_eq_id {t : (X.compSpace f g h).Obj}
    {v : hoCat ((X.compSpace f g h).homSpace t t)}
    (j : (hoCat.map (homSpaceMap (X.compSecond f g h) t t)).obj v ≅
      hoCat.mk ((X.homSpace g h).idHom (objMap (X.compSecond f g h) t)))
    (hinj : ∀ a : (hoCat.map (homSpaceMap (X.compFirst f g h) t t)).obj v ≅
        (hoCat.map (homSpaceMap (X.compFirst f g h) t t)).obj v,
      (whisker hX f g h t).map a.hom = 𝟙 _ → a.hom = 𝟙 _)
    (γ : v ≅ v) (h₂ : (hoCat.map (homSpaceMap (X.compSecond f g h) t t)).map γ.hom = 𝟙 _)
    (h₃ : (hoCat.map (homSpaceMap (X.compComposite f g h) t t)).map γ.hom = 𝟙 _) :
    γ.hom = 𝟙 v := by
  have := isEquivalence_witnessHomPair hX f g h t t
  let wp := witnessHomPair (X := X) f g h t t
  let φ := hoCat.map (homSpaceMap (X.compFirst f g h) t t)
  have h₁ : φ.map γ.hom = 𝟙 _ := by
    refine hinj (φ.mapIso γ) ?_
    let m : (φ.obj v, hoCat.mk ((X.homSpace g h).idHom (objMap (X.compSecond f g h) t))) ≅
        wp.obj v :=
      Iso.prod (Iso.refl _) j.symm
    have e : ((𝟭 _).prod' ((Functor.const _).obj
        (hoCat.mk ((X.homSpace g h).idHom (objMap (X.compSecond f g h) t))))).map (φ.map γ.hom) =
        m.hom ≫ wp.map γ.hom ≫ m.inv := by
      refine Prod.ext ?_ ?_
      · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      · change 𝟙 _ =
          j.inv ≫ (hoCat.map (homSpaceMap (X.compSecond f g h) t t)).map γ.hom ≫ j.hom
        rw [h₂, Category.id_comp, Iso.inv_hom_id]
    rw [Functor.mapIso_hom]
    change (hoCat.map (homSpaceMap (X.compComposite f g h) t t)).map (wp.inv.map _) = 𝟙 _
    rw [e]
    simp only [Functor.map_comp]
    rw [map_inv_map_eq_id wp _ h₃, Category.id_comp, ← Functor.map_comp, ← Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  refine wp.map_injective ?_
  rw [wp.map_id]
  exact Prod.ext h₁ h₂

end FusionFieldTheory.Colour
