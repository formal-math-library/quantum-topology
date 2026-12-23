import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CoherentNerve.Evaluation
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.FullyDualizable.Transformations
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Localisation.DiagramIndex
import Canon.Lemmas.HigherCat.GammaMonoidFunctor

/-!
# Symmetric monoidal functors and objects as maps of diagrams

The space of symmetric monoidal functors between two `Γ`-objects of complete `n`-fold Segal
spaces is the space of coherent transformations between them, read as diagrams of simplicial sets,
as the walking cell of multi-index `(0, …, 0)` is a point. If the target is injectively fibrant,
these are up to weak homotopy equivalence the maps of diagrams. The space of objects of a complete
`n`-fold Segal space is the mapping space out of the point. In these terms evaluation at an object
is restriction to `⟨1⟩` followed by restriction along the map that picks the object.

## Main definitions and results

* `CobordismGeneral.Models.coreIso`
* `CobordismGeneral.Models.mapsToFunctors`, `isWeakEquivalence_mapsToFunctors`
* `CobordismGeneral.Models.pointMaps`
* `CobordismGeneral.Models.precomp_comp_mapsToFunctors_comp_evalObj`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherCat.InftyNCat

namespace CobordismGeneral.Models

variable {n : ℕ}

/-- Complete `n`-fold Segal spaces as diagrams of simplicial sets. -/
abbrev segalValue (n : ℕ) :
    InftyNCat.{u} n ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  ObjectProperty.ι (IsCompleteNFoldSegal.{u} (n := n))

/-- `Γ`-objects of complete `n`-fold Segal spaces as diagrams of simplicial sets. -/
abbrev gammaValue (n : ℕ) :
    (SegalGamma ⥤ InftyNCat.{u} n) ⥤ SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  indexFunctor (segalValue n) SegalGamma

/-- The value at `⟨1⟩` of a `Γ`-object is its restriction to `⟨1⟩`. -/
def evalOneIso (n : ℕ) :
    (evaluation SegalGamma (InftyNCat.{u} n)).obj (1 : ℕ) ⋙ segalValue n ≅
      gammaValue n ⋙
        (Functor.whiskeringLeft (Fin n → SimplexCategory)ᵒᵖ
          (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) SSet.{u}).obj
            (Prod.sectR (C := SegalGamma) (1 : ℕ) (Fin n → SimplexCategory)ᵒᵖ) :=
  NatIso.ofComponents
    (fun G => NatIso.ofComponents (fun _ => Iso.refl _) fun {k k'} f => by
      change (G.obj (1 : ℕ)).obj.map f ≫ 𝟙 _ =
        𝟙 _ ≫ (G.map (𝟙 _)).hom.app k ≫ (G.obj (1 : ℕ)).obj.map f
      erw [G.map_id]
      exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm)
    fun {G G'} α => NatTrans.ext (funext fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The value at `⟨1⟩` of the `Γ`-objects with injectively fibrant diagrams, as a simplicial
functor. -/
noncomputable abbrev restrictOne (n : ℕ) :
    EnrichedFunctor SSet.{u} (FibrantObj (gammaValue.{u} n)) (FibrantObj (segalValue.{u} n)) :=
  FibrantObj.restrict (evalOneIso n) fun _ hZ => hZ.sectR (1 : ℕ)

/-- A diagram is its product with the walking cell of multi-index `(0, …, 0)`. -/
def pointCellIso (F : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    Functor.uncurry.obj F ≅ Functor.uncurry.obj F ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)) where
  hom := symmMonoidalFun.pointCell F
  inv := fst _ _
  hom_inv_id := lift_fst _ _
  inv_hom_id := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, symmMonoidalFun.pointCell, lift_fst, Category.comp_id, Category.id_comp]
    · ext d l x
      exact ULift.ext _ _
        ((NUpleSimplicialSpace.subsingleton_cellSet_zeroIndex n d.2).elim _ _)

/-- The symmetric monoidal functors are the coherent transformations of diagrams on the product
of `Γ` with the multi-indices. -/
def coreIso (B D : SegalGamma ⥤ InftyNCat.{u} n) :
    (symmMonoidalFun (B ⋙ ObjectProperty.ι _) (D ⋙ ObjectProperty.ι _)).core ≅
      coherentNat ((gammaValue n).obj B) ((gammaValue n).obj D) where
  hom := coherentNat.precomp (pointCellIso (B ⋙ ObjectProperty.ι _)).hom _
  inv := coherentNat.precomp (pointCellIso (B ⋙ ObjectProperty.ι _)).inv
    (Functor.uncurry.obj (D ⋙ ObjectProperty.ι _))
  hom_inv_id := ((coherentNat.precomp_comp _ _ _).symm.trans
    (congrArg (coherentNat.precomp · _) (pointCellIso _).inv_hom_id)).trans
      (coherentNat.precomp_id _ _)
  inv_hom_id := ((coherentNat.precomp_comp _ _ _).symm.trans
    (congrArg (coherentNat.precomp · _) (pointCellIso _).hom_inv_id)).trans
      (coherentNat.precomp_id _ _)

/-- Maps of diagrams as symmetric monoidal functors. -/
noncomputable def mapsToFunctors (B D : SegalGamma ⥤ InftyNCat.{u} n) :
    Canon.mapSpace ((gammaValue n).obj B) ((gammaValue n).obj D) ⟶
      (symmMonoidalFun (B ⋙ ObjectProperty.ι _) (D ⋙ ObjectProperty.ι _)).core :=
  CobordismLurie.FunctorCategory.mapsToCoherent _ _ ≫ (coreIso B D).inv

/-- The symmetric monoidal functors from `B` to `D` are the maps of diagrams from an equivalent
`B'`, if the diagram of `D` is injectively fibrant. -/
theorem isWeakEquivalence_mapsToFunctors {B B' D : SegalGamma ⥤ InftyNCat.{u} n} {w : B ⟶ B'}
    (hw : diagramEquivalences (gammaValue n) w)
    (hD : Canon.IsInjectivelyFibrant ((gammaValue n).obj D)) :
    IsWeakEquivalence
      (Canon.mapSpace.precomp ((gammaValue n).map w) ((gammaValue n).obj D) ≫
        mapsToFunctors B D) :=
  ((Bridge.isWeakEquivalence_iff _).1
    ((Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
      (fun d => (Bridge.isWeakEquivalence_iff _).2 (hw d)) hD).comp
        (CobordismLurie.FunctorCategory.isWeakEquivalence_mapsToCoherent _ hD))).comp
      (@isWeakEquivalence_of_isIso _ _ _ (coreIso B D).isIso_inv)

/-- On maps of diagrams evaluation at an object applies the map. -/
theorem mapsToFunctors_comp_evalObj (B D : SegalGamma ⥤ InftyNCat.{u} n)
    (b : (B.obj (1 : ℕ)).obj.Obj) :
    mapsToFunctors B D ≫
        symmMonoidalFun.evalObj (A := B ⋙ ObjectProperty.ι _) (D ⋙ ObjectProperty.ι _) b =
      evalMaps ((gammaValue n).obj B) ((gammaValue n).obj D)
        (((1 : ℕ), op (zeroIndex n)) : SegalGamma × _) b := by
  refine Eq.trans ?_ (mapsToCoherent_comp_evalAt ((gammaValue n).obj B) ((gammaValue n).obj D)
    (((1 : ℕ), op (zeroIndex n)) : SegalGamma × _) b)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Iso.inv_comp_eq _).2 (Eq.symm ?_)))
  refine (coherentNat.precomp_evalAt _ _ _).trans ?_
  exact (symmMonoidalFun.evalObj_eq _ _).symm

/-- The value at the point of the maps out of the point. -/
def pointMaps (A : InftyNCat.{u} n) :
    Canon.mapSpace ((segalValue n).obj (point n)) ((segalValue n).obj A) ⟶ A.obj.core :=
  evalMaps ((segalValue n).obj (point n)) ((segalValue n).obj A) (op (zeroIndex n))
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))

/-- The maps out of the point are the objects. -/
instance isIso_pointMaps (A : InftyNCat.{u} n) : IsIso (pointMaps A) := by
  have h : ∀ l, IsIso ((pointMaps A).app l) := fun l => (isIso_iff_bijective _).2 ?_
  · exact NatIso.isIso_of_isIso_app _
  let K : SSet.{u} := SSet.stdSimplex.obj l.unop
  have hs : ∀ {Y : SSet.{u}} (f : (Δ[0] : SSet.{u}) ⊗ K ⟶ Y),
      snd _ _ ≫ lift (SSet.const (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) (𝟙 K) ≫ f = f :=
    fun f => by
      rw [← Category.assoc]
      refine (congrArg (· ≫ f) (CartesianMonoidalCategory.hom_ext _ _
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)).trans (Category.id_comp f)
      rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
  constructor
  · intro α β h
    have h₀ : α.app (op (zeroIndex n)) = β.app (op (zeroIndex n)) :=
      (hs _).symm.trans ((congrArg (snd Δ[0] K ≫ ·) (SSet.yonedaEquiv.injective h)).trans (hs _))
    have hk : ∀ (γ : (segalValue n).obj (point n) ⋙ tensorRight K ⟶ (segalValue n).obj A) k,
        γ.app k = γ.app (op (zeroIndex n)) ≫ A.obj.map (toZero k.unop).op := fun γ k => by
      refine Eq.trans ?_ (γ.naturality (toZero k.unop).op)
      exact ((congrArg (· ≫ γ.app k) (id_whiskerRight _ K)).trans (Category.id_comp _)).symm
    exact NatTrans.ext (funext fun k => (hk α k).trans ((congrArg (· ≫ _) h₀).trans (hk β k).symm))
  · intro z
    refine ⟨{ app := fun k => snd (Δ[0] : SSet.{u}) K ≫ SSet.yonedaEquiv.symm z ≫
                A.obj.map (toZero k.unop).op
              naturality := fun k k' f => ?_ }, ?_⟩
    · refine ((congrArg (· ≫ _) (id_whiskerRight _ K)).trans (Category.id_comp _)).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
      refine congrArg (fun t => _ ≫ _ ≫ t) (Eq.trans (congrArg A.obj.map ?_) (A.obj.map_comp _ _))
      exact Quiver.Hom.unop_inj (funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _)
    · refine SSet.yonedaEquiv.eq_symm_apply.1 ?_
      have h₀ : (toZero (zeroIndex n)).op = 𝟙 (op (zeroIndex n)) :=
        Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)
      refine (lift_snd_assoc _ _ _).trans ((Category.id_comp _).trans ?_)
      exact (congrArg (_ ≫ ·) ((congrArg A.obj.map h₀).trans (A.obj.map_id _))).trans
        (Category.comp_id _)

/-- The map that picks an object has it as its value at the point. -/
theorem pointMaps_ofHom_pick {A : InftyNCat.{u} n} (x : A.obj.Obj) :
    (pointMaps A).app (op ⦋0⦌) (Canon.mapSpace.ofHom ((segalValue n).map (pick x))) = x :=
  (evalMaps_ofHom _ _ _).trans (pointValue_pick_eq x)

/-- Evaluation at an object, read on maps of diagrams: restriction to `⟨1⟩`, then along the map
that picks the image of the object, then the value at the point. -/
theorem precomp_comp_mapsToFunctors_comp_evalObj {B : SegalGamma ⥤ InftyNCat.{u} n}
    {X : FibrantObj (gammaValue.{u} n)} (w : B ⟶ X.obj) (Y : FibrantObj (gammaValue.{u} n))
    (b : (B.obj (1 : ℕ)).obj.Obj) :
    (Canon.mapSpace.precomp ((gammaValue n).map w) ((gammaValue n).obj Y.obj) ≫
        mapsToFunctors B Y.obj) ≫
        symmMonoidalFun.evalObj (A := B ⋙ ObjectProperty.ι _) (Y.obj ⋙ ObjectProperty.ι _) b =
      (restrictOne n).map X Y ≫
        Canon.mapSpace.precomp ((segalValue n).map (pick b ≫ w.app (1 : ℕ)))
          ((segalValue n).obj (Y.obj.obj (1 : ℕ))) ≫
          pointMaps (Y.obj.obj (1 : ℕ)) := by
  let β := evalOneIso.{u} n
  let x : (X.obj.obj (1 : ℕ)).obj.Obj := ((w.app (1 : ℕ)).hom.app (op (zeroIndex n))).app (op ⦋0⦌) b
  have hx : pointValue (pick b ≫ w.app (1 : ℕ)) = x :=
    (pointValue_comp _ _).trans (congrArg _ (pointValue_pick_eq b))
  have h : Canon.mapSpace.precomp ((segalValue n).map (pick b ≫ w.app (1 : ℕ)))
      ((segalValue n).obj (Y.obj.obj (1 : ℕ))) ≫ pointMaps (Y.obj.obj (1 : ℕ)) =
        evalMaps ((segalValue n).obj (X.obj.obj (1 : ℕ)))
          ((segalValue n).obj (Y.obj.obj (1 : ℕ))) (op (zeroIndex n)) x :=
    (precomp_comp_evalMaps _ _ _ _).trans (congrArg (evalMaps _ _ _) hx)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (mapsToFunctors_comp_evalObj B Y.obj b)).trans ((precomp_comp_evalMaps _ _ _ _).trans
      (Eq.trans ?_ (congrArg (_ ≫ ·) h).symm)))
  refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_))
  refine (congrArg (fun t => _ ≫ _ ≫ t) (postcomp_comp_evalMaps _ (β.inv.app Y.obj) _ _)).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (precomp_comp_evalMaps (β.hom.app X.obj) _ (op (zeroIndex n)) x)))).trans ?_
  exact (Category.assoc _ _ _).symm.trans (Category.comp_id _)

end CobordismGeneral.Models
