import Canon.HigherFusion.Condensation.Proofs.Calculus.Calculus
import Canon.HigherFusion.Condensation.Proofs.Existence.NerveMap

/-!
# Condensations through a map out of a nerve

In the nerve of an enriched category a pair of composable morphisms has its composite as the
composite of a witness. So a map out of the nerve which is an equivalence on morphisms turns a
condensation between images of objects into a pair of morphisms whose composite condenses onto
the identity.

## Main definitions

* `HigherFusion.Condensation.pairToCompSpace x y z`: pairs of morphisms as witnesses.

## Main results

* `HigherFusion.Condensation.exists_condenses_comp_of_condenses`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ} {C : Type u} [EnrichedCategory (NUpleSimplicialSpace.{u} n) C]

/-- The image of a chain of two morphisms under a functor. -/
theorem mk₂_comp {D D' : Type u} [Category.{u} D] [Category.{u} D'] (P : D ⥤ D') {x y z : D}
    (f : x ⟶ y) (g : y ⟶ z) :
    ComposableArrows.mk₂ f g ⋙ P = ComposableArrows.mk₂ (P.map f) (P.map g) :=
  ComposableArrows.ext₂ rfl rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A pair of composable morphisms as a chain of the nerve. -/
def pairToChains (x y z : C) :
    enrichedHom (n := n) x y ⊗ enrichedHom y z ⟶ (enrichedNerve C).curry.obj (op ⦋2⦌) :=
  ({ app := fun k =>
      { app := fun l => ↾fun p => ComposableArrows.mk₂ (C := LevelCat C k l) (X₀ := x) (X₁ := y)
          (X₂ := z) p.1 p.2
        naturality := fun l l' ψ => ConcreteCategory.hom_ext _ _ fun p => by
          refine Eq.trans ?_ (mk₂_comp (LevelCat.map (C := C) (𝟙 k) ψ)
            (x := (x : LevelCat C k l)) (y := y) (z := z) p.1 p.2).symm
          simp [LevelCat.map]; rfl }
     naturality := fun k k' φ => by
      ext l p
      refine Eq.trans ?_ (mk₂_comp (LevelCat.map (C := C) φ (𝟙 l))
        (x := (x : LevelCat C k l)) (y := y) (z := z) p.1 p.2).symm
      simp [LevelCat.map]; rfl } :
    enrichedHom (n := n) x y ⊗ enrichedHom y z ⟶ enrichedChains C 2) ≫
      (joinFirstCurryObjIso (enrichedChainsObject C) ⦋2⦌).hom

/-- The structure maps of a joined simplicial object are those of the simplicial object. -/
theorem joinFirstCurryObjIso_hom_map (V : SimplicialObject (NUpleSimplicialSpace.{u} n))
    {a b : SimplexCategory} (θ : b ⟶ a) :
    (joinFirstCurryObjIso V a).hom ≫ ((joinFirst n).obj V).curry.map θ.op =
      V.map θ.op ≫ (joinFirstCurryObjIso V b).hom := by
  refine NatTrans.ext (funext fun k => ?_)
  change 𝟙 _ ≫ (V.map θ.op).app k ≫ (V.obj (op b)).map (𝟙 k) = (V.map θ.op).app k ≫ 𝟙 _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

/-- A pair of composable morphisms has its vertices at the three objects. -/
theorem pairToChains_vertices (x y z : C) :
    pairToChains x y z ≫
        lift ((enrichedNerve (n := n) C).curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
          (lift ((enrichedNerve C).curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
            ((enrichedNerve C).curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) =
      (fst (enrichedHom x y) (enrichedHom y z) ≫ homToPoint (n := n) x y) ≫
        lift ((enrichedNerve C).objPoint (enrichedNerveObj x))
          (lift ((enrichedNerve C).objPoint (enrichedNerveObj y))
            ((enrichedNerve C).objPoint (enrichedNerveObj z))) := by
  refine NatTrans.ext (funext fun k => SSet.hom_ext fun l =>
    ConcreteCategory.hom_ext _ _ fun p => ?_)
  exact Prod.ext (ComposableArrows.ext₀ (C := LevelCat C k l) rfl)
    (Prod.ext (ComposableArrows.ext₀ (C := LevelCat C k l) rfl)
      (ComposableArrows.ext₀ (C := LevelCat C k l) rfl))

/-- Pairs of composable morphisms as composition witnesses of the nerve. -/
noncomputable def pairToCompSpace (x y z : C) :
    enrichedHom (n := n) x y ⊗ enrichedHom y z ⟶
      (enrichedNerve C).compSpace (enrichedNerveObj x) (enrichedNerveObj y) (enrichedNerveObj z) :=
  hoPullbackFunctor.lift (pairToChains_vertices x y z)

/-- The first edge of the witness of a pair is the first morphism. -/
theorem pairToCompSpace_compFirst (x y z : C) :
    pairToCompSpace (n := n) x y z ≫ (enrichedNerve C).compFirst _ _ _ =
      fst _ _ ≫ homToHomSpace x y := by
  refine lift_map_of_square _ _ _ _ _ _ _ _ ?_
    (NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  refine NatTrans.ext (funext fun k => SSet.hom_ext fun l =>
    ConcreteCategory.hom_ext _ _ fun p => ?_)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (joinFirstCurryObjIso_hom_map (enrichedChainsObject C) (SimplexCategory.δ 2)) k) l)
    (ComposableArrows.mk₂ (C := LevelCat C k l) (X₀ := x) (X₁ := y) (X₂ := z) p.1 p.2)).trans ?_
  exact ComposableArrows.ext₁ (C := LevelCat C k l) rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The second edge of the witness of a pair is the second morphism. -/
theorem pairToCompSpace_compSecond (x y z : C) :
    pairToCompSpace (n := n) x y z ≫ (enrichedNerve C).compSecond _ _ _ =
      snd _ _ ≫ homToHomSpace y z := by
  refine lift_map_of_square _ _ _ _ _ _ _ _ ?_
    (NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  refine NatTrans.ext (funext fun k => SSet.hom_ext fun l =>
    ConcreteCategory.hom_ext _ _ fun p => ?_)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (joinFirstCurryObjIso_hom_map (enrichedChainsObject C) (SimplexCategory.δ 0)) k) l)
    (ComposableArrows.mk₂ (C := LevelCat C k l) (X₀ := x) (X₁ := y) (X₂ := z) p.1 p.2)).trans ?_
  exact ComposableArrows.ext₁ (C := LevelCat C k l) rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The long edge of the witness of a pair is the composite. -/
theorem pairToCompSpace_compComposite (x y z : C) :
    pairToCompSpace (n := n) x y z ≫ (enrichedNerve C).compComposite _ _ _ =
      enrichedComp x y z ≫ homToHomSpace x z := by
  refine lift_map_of_square _ _ _ _ _ _ _ _ ?_
    (NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  refine NatTrans.ext (funext fun k => SSet.hom_ext fun l =>
    ConcreteCategory.hom_ext _ _ fun p => ?_)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (joinFirstCurryObjIso_hom_map (enrichedChainsObject C) (SimplexCategory.δ 1)) k) l)
    (ComposableArrows.mk₂ (C := LevelCat C k l) (X₀ := x) (X₁ := y) (X₂ := z) p.1 p.2)).trans ?_
  exact ComposableArrows.ext₁ (C := LevelCat C k l) rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The identity of an object is its identity arrow in the nerve. -/
theorem objMap_homToHomSpace_id (x : C) :
    objMap (homToHomSpace (n := n) x x) (objMap (enrichedId x) PUnit.unit) =
      (enrichedNerve C).idHom (enrichedNerveObj x) := by
  let e : (Δ[0] : SSet.{u}) ⟶ (enrichedHom (n := n) x x).obj (op (zeroIndex n)) :=
    SSet.yonedaEquiv.symm (objMap (enrichedId x) PUnit.unit)
  refine Eq.trans (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _).symm) ?_
  refine (SSet.yonedaEquiv_comp e ((homToHomSpace x x).app (op (zeroIndex n)))).symm.trans ?_
  refine congrArg SSet.yonedaEquiv ((hoPullback.comp_lift
    (isPullback_homToArrows x x (op (zeroIndex n))).w e).trans (hoPullback.lift_congr _ ?_
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))
  refine SSet.yonedaEquiv.injective ?_
  refine (SSet.yonedaEquiv_comp _ _).trans ((congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_)
  refine Eq.trans ?_ ((SSet.yonedaEquiv_comp _ _).trans (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (joinFirstCurryObjIso_hom_map (enrichedChainsObject C)
      (SimplexCategory.σ (0 : Fin 1))) (op (zeroIndex n))) (op ⦋0⦌)) (SSet.yonedaEquiv
        (((enrichedNerve C).objPoint (enrichedNerveObj x)).app (op (zeroIndex n)))))).symm
  have h₀ : (SSet.yonedaEquiv
      (((enrichedNerve C).objPoint (enrichedNerveObj x)).app (op (zeroIndex n))) :
        ComposableArrows (LevelCat C (op (zeroIndex n)) (op ⦋0⦌)) 0) =
      ComposableArrows.mk₀ (C := LevelCat C (op (zeroIndex n)) (op ⦋0⦌)) x :=
    ComposableArrows.ext₀ rfl
  refine Eq.trans ?_ (congrArg _ h₀).symm
  exact ComposableArrows.ext₁ (C := LevelCat C (op (zeroIndex n)) (op ⦋0⦌)) rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The witness of the pair of two morphisms, moved along a map out of the nerve. -/
theorem pairToCompSpace_compSpaceMap {T : NUpleSimplicialSpace.{u} (n + 1)}
    (σ : enrichedNerve (n := n) C ⟶ T) (x y z : C) :
    (pairToCompSpace x y z ≫ compSpaceMap σ _ _ _) ≫ T.compFirst _ _ _ =
        fst _ _ ≫ homToHomSpace x y ≫ homSpaceMap σ _ _ ∧
      (pairToCompSpace x y z ≫ compSpaceMap σ _ _ _) ≫ T.compSecond _ _ _ =
        snd _ _ ≫ homToHomSpace y z ≫ homSpaceMap σ _ _ ∧
      (pairToCompSpace x y z ≫ compSpaceMap σ _ _ _) ≫ T.compComposite _ _ _ =
        enrichedComp x y z ≫ homToHomSpace x z ≫ homSpaceMap σ _ _ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Category.assoc, compSpaceMap_comp_compFirst, ← Category.assoc, pairToCompSpace_compFirst,
      Category.assoc]
  · rw [Category.assoc, compSpaceMap_comp_compSecond, ← Category.assoc, pairToCompSpace_compSecond,
      Category.assoc]
  · rw [Category.assoc, compSpaceMap_comp_compComposite, ← Category.assoc,
      pairToCompSpace_compComposite, Category.assoc]

/-- **Condensations along a map out of a nerve.** -/
theorem exists_condenses_comp_of_condenses {T : NUpleSimplicialSpace.{u} (n + 1)}
    (σ : enrichedNerve (n := n) C ⟶ T) (hT : IsNFoldSegal T) {X Y : C}
    (hY : IsNFoldSegal (enrichedHom (n := n) Y Y))
    (kY : ∀ k, SSet.KanComplex ((enrichedHom (n := n) Y Y).obj k))
    (hσ : ∀ (x y : C) k, HigherCat.IsWeakEquivalence
      ((homToHomSpace x y ≫ homSpaceMap σ (enrichedNerveObj x) (enrichedNerveObj y)).app k))
    (h : Condenses T (objMap σ (enrichedNerveObj X)) (objMap σ (enrichedNerveObj Y))) :
    ∃ (g : (enrichedHom (n := n) Y X).Obj) (f : (enrichedHom (n := n) X Y).Obj),
      Condenses (enrichedHom (n := n) Y Y)
        (objMap (enrichedComp Y X Y)
          ((g, f) : (enrichedHom (n := n) Y X ⊗ enrichedHom (n := n) X Y).Obj))
        (objMap (enrichedId Y) PUnit.unit) := by
  obtain ⟨⟨t, c⟩⟩ := h
  let φ := fun x y : C => homToHomSpace (n := n) x y ≫
    homSpaceMap σ (enrichedNerveObj x) (enrichedNerveObj y)
  obtain ⟨g, hg⟩ := exists_π₀_mk_objMap_eq (φ Y X) (hσ Y X) (objMap (T.compFirst _ _ _) t)
  obtain ⟨f, hf⟩ := exists_π₀_mk_objMap_eq (φ X Y) (hσ X Y) (objMap (T.compSecond _ _ _) t)
  refine ⟨g, f, ?_⟩
  let p : (enrichedHom (n := n) Y X ⊗ enrichedHom (n := n) X Y).Obj := (g, f)
  obtain ⟨h₁, h₂, h₃⟩ := pairToCompSpace_compSpaceMap σ Y X Y
  let m := pairToCompSpace (n := n) Y X Y ≫ compSpaceMap σ _ _ _
  let w := objMap m p
  have e₁ : objMap (T.compFirst _ _ _) w = objMap (φ Y X) g :=
    (congrArg (fun q => objMap q p) h₁ :)
  have e₂ : objMap (T.compSecond _ _ _) w = objMap (φ X Y) f :=
    (congrArg (fun q => objMap q p) h₂ :)
  have e₃ : objMap (T.compComposite _ _ _) w =
      objMap (φ Y Y) (objMap (enrichedComp Y X Y) p) :=
    (congrArg (fun q => objMap q p) h₃ :)
  have e₄ : objMap (φ Y Y) (objMap (enrichedId Y) PUnit.unit) =
      T.idHom (objMap σ (enrichedNerveObj Y)) :=
    (congrArg (objMap (homSpaceMap σ _ _)) (objMap_homToHomSpace_id Y)).trans
      (objMap_homSpaceMap_idHom σ _)
  have hc := π₀_mk_compComposite_congr hT t w
    (hg.symm.trans (congrArg SSet.π₀.mk e₁).symm) (hf.symm.trans (congrArg SSet.π₀.mk e₂).symm)
  refine condenses_of_levelwise (φ Y Y) hY (hT.homSpace _ _) kY
    (kanComplex_homSpace_obj hT.kanComplex_level _ _) (hσ Y Y) ?_
  exact condenses_congr (hT.homSpace _ _) (kanComplex_homSpace_obj hT.kanComplex_level _ _)
    (hc.trans (congrArg SSet.π₀.mk e₃)) (congrArg SSet.π₀.mk e₄.symm) ⟨c⟩

end HigherFusion.Condensation
