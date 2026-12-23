/-
Arrows of the fibrant models of the part come from the part.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.FibrantPart
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.BarDiagram
import Canon.Lemmas.HigherCat.HomSpaceFst
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowBetweenEnds

/-!
# The part and its fibrant models

The map of the part into its fibrant models is a levelwise weak equivalence. So units go to units,
non-zero arrows to non-zero arrows, and an arrow out of a unit of the models that is the value of a
bimodule category is, up to a path, the image of such an arrow of the part.

## Main results

* `HigherFusion.FusEmbedding.isUnitObj_toFibrantModel`: units go to units.
* `HigherFusion.not_subsingleton_end_toFibrantModel`: non-zero arrows go to non-zero arrows.
* `HigherFusion.FusEmbedding.exists_arrowValue_part`: the pullback of a value.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherBord CobordismProgram TensorCat
open TensorCat.TCPresentation (homSpaceArrow)
open FusionFieldTheory FusionFieldTheory.Dualizable

noncomputable section

namespace HigherFusion

/-- The source of an arrow from `x` to `y` is `x`, up to a path. -/
theorem π₀_mk_sourceHom_homSpaceArrow (X : NUpleSimplicialSpace.{0} 3) {x y : X.Obj}
    (f : (X.homSpace x y).Obj) :
    SSet.π₀.mk ((X.map (sourceHom 2).op).app (op ⦋0⦌)
      (objMap (homSpaceArrow X x y) f)) = SSet.π₀.mk x := by
  let t : zeroIndex 3 ⟶ (consFunctor 2).obj (⦋0⦌, zeroIndex 2) :=
    Fin.cases (𝟙 ⦋0⦌) fun _ => 𝟙 ⦋0⦌
  have h := congrArg (SSet.mapπ₀ (X.map t.op))
    (π₀_mk_source_homSpaceFst (X := X) (x := x) (y := y) (zeroIndex 2) f)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  have hmap : ∀ {A B D : Fin 3 → SimplexCategory} (φ : A ⟶ B) (ψ : B ⟶ D)
      (z : (X.obj (op D)) _⦋0⦌), (X.map φ.op).app (op ⦋0⦌) ((X.map ψ.op).app (op ⦋0⦌) z) =
        (X.map (φ ≫ ψ).op).app (op ⦋0⦌) z := fun φ ψ z =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp ψ.op φ.op) (op ⦋0⦌)) z).symm
  rw [hmap, hmap, hom_zeroIndex_ext (t ≫ toZero _) (𝟙 (zeroIndex 3))] at h
  refine Eq.trans ?_ (h.trans (congrArg SSet.π₀.mk
    (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id _) (op ⦋0⦌)) x)))
  exact congrArg (fun φ : zeroIndex 3 ⟶ arrowIndex 2 =>
    SSet.π₀.mk ((X.map φ.op).app (op ⦋0⦌) (objMap (homSpaceArrow X x y) f)))
    (hom_three_ext (SimplexCategory.eq_const_of_zero _)
      (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _))

/-- **Non-zero arrows go to non-zero arrows** in the fibrant model. -/
theorem not_subsingleton_end_toFibrantModel {X : NUpleSimplicialSpace.{0} 3}
    (hX : IsCompleteNFoldSegal X) {d z : X.Obj} (f : (X.homSpace d z).Obj)
    (hf : ¬ Subsingleton (End (hoCat.mk ((X.homSpace d z).idHom f)))) :
    ¬ Subsingleton (End (hoCat.mk (((fibrantModel X).homSpace (objMap (toFibrantModel X) d)
      (objMap (toFibrantModel X) z)).idHom
        (objMap (homSpaceMap (toFibrantModel X) d z) f)))) := by
  have hY := isCompleteNFoldSegal_fibrantModel hX
  let φ := homSpaceMap (homSpaceMap (toFibrantModel X) d z) f f
  have : (hoCat.map φ).IsEquivalence := by
    have hq : ∀ K, IsWeakEquivalence ((homSpaceMap (toFibrantModel X) d z).app K) := fun K => by
      rw [← homSpaceMapOfEq_rfl]
      exact isWeakEquivalence_homSpaceMapOfEq_app (toFibrantModel X) (x := d) (x' := z) rfl rfl
        (fun M => hX.2.1 M.unop) (fun M => hY.2.1 M.unop) (isWeakEquivalence_toFibrantModel X) K
    change (hoCat.map (homSpaceMap _ _ _)).IsEquivalence
    rw [← homSpaceMapOfEq_rfl]
    exact FusionFieldTheory.Core.isEquivalence_map_homSpaceMapOfEq
      (isCompleteNFoldSegal_homSpace hX d z) (isCompleteNFoldSegal_homSpace hY _ _) hq rfl rfl
  intro hs
  refine hf ⟨fun a b => (hoCat.map φ).map_injective ?_⟩
  have e := objMap_homSpaceMap_idHom (homSpaceMap (toFibrantModel X) d z) f
  have : Subsingleton ((hoCat.map φ).obj (hoCat.mk ((X.homSpace d z).idHom f)) ⟶
      (hoCat.map φ).obj (hoCat.mk ((X.homSpace d z).idHom f))) := by
    change Subsingleton (End (hoCat.mk (objMap φ ((X.homSpace d z).idHom f))))
    rw [e]
    exact hs
  exact Subsingleton.elim _ _

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- **Units go to units** of the fibrant models. -/
theorem isUnitObj_toFibrantModel {u : (E.part.obj (1 : ℕ)).Obj} (hu : IsUnitObj E.part u) :
    IsUnitObj (fibrantGamma E.part) (objMap (toFibrantModel (E.part.obj (1 : ℕ))) u) := by
  obtain ⟨-, e, he⟩ := hu
  refine ⟨(isSymmetricMonoidalComplete_fibrantGamma E.part_complete).1,
    objMap ((toFibrantGamma E.part).app (0 : ℕ)) e, ?_⟩
  have h := IsEquivalentObj.map ((toFibrantGamma E.part).app (1 : ℕ)) he
  have hn : objMap ((toFibrantGamma E.part).app (1 : ℕ))
      (objMap (E.part.map (SegalGamma.unitHom (1 : ℕ))) e) =
      objMap ((fibrantGamma E.part).map (SegalGamma.unitHom (1 : ℕ)))
        (objMap ((toFibrantGamma E.part).app (0 : ℕ)) e) :=
    congrArg (fun t => objMap t e)
      ((toFibrantGamma E.part).naturality (SegalGamma.unitHom (1 : ℕ)))
  rwa [hn] at h

/-- An object of the part whose image is a unit is a unit. -/
theorem isUnitObj_of_toFibrantModel {u : (E.part.obj (1 : ℕ)).Obj}
    (hu : IsUnitObj (fibrantGamma E.part) (objMap (toFibrantModel (E.part.obj (1 : ℕ))) u)) :
    IsUnitObj E.part u := by
  have hX := isSymmetricMonoidalComplete_fibrantGamma E.part_complete
  have hP := E.part_complete
  have hq := fun m => isWeakEquivalence_toFibrantModel (E.part.obj m)
  obtain ⟨e, -⟩ : ∃ e : (E.part.obj (0 : ℕ)).Obj, True := by
    obtain ⟨-, e', -⟩ := id hu
    obtain ⟨c, -⟩ := (hq (0 : ℕ) (op (zeroIndex 3))).bijective_mapπ₀.2 (SSet.π₀.mk e')
    induction c with | _ e => exact ⟨e, trivial⟩
  refine ⟨hP.1, e, (isEquivalentObj_iff_of_isCompleteNFoldSegal (hP.2 _) _ _).2 ?_⟩
  refine (hq (1 : ℕ) (op (zeroIndex 3))).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine (congrArg SSet.π₀.mk (congrArg (fun t => objMap t e)
    ((toFibrantGamma E.part).naturality (SegalGamma.unitHom (1 : ℕ))))).trans ?_
  exact (BarResolution.π₀_eq_unitHom_of_isUnitObj (hX.2 _) hu
    (objMap ((toFibrantGamma E.part).app (0 : ℕ)) e)).symm

/-- **Values in the fibrant models come from the part.** An arrow out of a unit of the fibrant
models with value `M` is, up to a path, the image of an arrow out of a unit of the part with
value `M`. -/
theorem exists_arrowValue_part {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} {M : FinBimodCat ℂ Φ Ψ}
    {d p : (fibrantModel (E.part.obj (1 : ℕ))).Obj} (hd : IsUnitObj (fibrantGamma E.part) d)
    (r : ((fibrantModel (E.part.obj (1 : ℕ))).homSpace d p).Obj)
    (hr : E.fibrantPart.IsArrowValue M (objMap (homSpaceArrow _ _ _)
      (objMap (homSpaceMap (E.fibrantPart.partι.app (1 : ℕ)) d p) r))) :
    ∃ (a p₀ : (E.part.obj (1 : ℕ)).Obj) (r₀ : ((E.part.obj (1 : ℕ)).homSpace a p₀).Obj),
      IsUnitObj E.part a ∧
      E.IsArrowValue M (objMap (homSpaceArrow _ _ _)
        (objMap (homSpaceMap (E.partι.app (1 : ℕ)) a p₀) r₀)) ∧
      SSet.π₀.mk (((toFibrantModel (E.part.obj (1 : ℕ))).app (op (arrowIndex 2))).app (op ⦋0⦌)
          (objMap (homSpaceArrow _ a p₀) r₀)) =
        SSet.π₀.mk (objMap (homSpaceArrow _ d p) r) := by
  let P := E.part.obj (1 : ℕ)
  let q := toFibrantModel P
  obtain ⟨c, hc⟩ := (isWeakEquivalence_toFibrantModel P (op (arrowIndex 2))).bijective_mapπ₀.2
    (SSet.π₀.mk (objMap (homSpaceArrow (fibrantModel P) d p) r))
  induction c with | _ u
  rw [SSet.mapπ₀_mk] at hc
  obtain ⟨r₀, hr₀⟩ := exists_homSpaceArrow_eq_of_ends P u (sourceHom 2) (HalfInterval.targetHom 2)
    rfl rfl
  refine ⟨_, _, r₀, ?_, ?_, by rw [hr₀]; exact hc⟩
  · refine E.isUnitObj_of_toFibrantModel ?_
    have hX := isSymmetricMonoidalComplete_fibrantGamma E.part_complete
    obtain ⟨hS, e, he⟩ := hd
    refine ⟨hS, e, (isEquivalentObj_iff_of_isCompleteNFoldSegal (hX.2 _) _ _).2 ?_⟩
    refine ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hX.2 _) _ _).1 he).trans ?_
    refine (π₀_mk_sourceHom_homSpaceArrow _ r).symm.trans ?_
    refine ((congrArg (SSet.mapπ₀ ((fibrantModel P).map (sourceHom 2).op)) hc).trans ?_).symm.trans
      ?_
    · rfl
    exact (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom
      (NatTrans.congr_app (q.naturality (sourceHom 2).op) (op ⦋0⦌)) u)).symm
  · have e : objMap (homSpaceArrow (C.obj (1 : ℕ)) _ _)
        (objMap (homSpaceMap (E.partι.app (1 : ℕ)) _ _) r₀) =
        objMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌)) u :=
      (congrArg (fun t => objMap t r₀)
        (BraidedDualizability.Reading.homSpaceMap_comp_homSpaceArrow
          (E.partι.app (1 : ℕ)) _ _)).trans
          (congrArg (fun a => objMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌)) a) hr₀)
    rw [e]
    refine E.isArrowValue_of_fibrantPart ?_ hr
    refine hc.trans (congrArg SSet.π₀.mk (congrArg (fun a => objMap (homSpaceArrow _ d p) a) ?_))
    exact (congrArg (fun t => objMap t r)
      (homSpaceMap_id (X := fibrantModel P) d p)).symm

end FusEmbedding

end HigherFusion

end
