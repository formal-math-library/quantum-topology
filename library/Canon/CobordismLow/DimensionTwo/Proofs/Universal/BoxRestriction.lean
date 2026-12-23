import Canon.CobordismLow.DimensionTwo.Proofs.Generation.AttachedFibre
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairBoxes
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.FamilyStep
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp

/-!
# Restriction of configurations to the long box, read on the two boxes

Over given data outside the upper left box, maps out of the configuration are the fillers of that
box and maps out of the data with the long box are the fillers of the long one.  So restriction
between them is bijective on components as soon as, in coordinates on the components of the
fillers of the two boxes, a bijection carries the one box of each map to the other.

## Main results

* `CobordismLow.Local.IsLocal.isWeakEquivalence_precomp_of_fibrant`: local maps are seen by
  injectively fibrant diagrams which are targets.
* `CobordismLow.Local.bijective_restrictionOver_of_boxes`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat
open Canon (mapSpace)

namespace CobordismLow.Local

variable {N : ℕ}

/-- Local maps restrict to weak equivalences of maps into an injectively fibrant target. -/
theorem IsLocal.isWeakEquivalence_precomp_of_fibrant {X Y : Diagram N} {α : X ⟶ Y}
    (hα : IsLocal α) {Z : Diagram N} (hZ : Canon.IsInjectivelyFibrant Z)
    (hC : IsTarget (Functor.curry.obj Z)) :
    Canon.IsWeakEquivalence (mapSpace.precomp α Z) := by
  let g : Z ⟶ model (Functor.curry.obj Z) := (Functor.currying.counitIso.inv.app Z) ≫
    Canon.InjectiveReplacement.unit (Functor.uncurry.obj (Functor.curry.obj Z))
  have hg : Canon.IsLevelwiseWeakEquivalence g := fun j =>
    (Canon.IsWeakEquivalence.of_isIso ((Functor.currying.counitIso.inv.app Z).app j)).comp
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ j)
  have hM := isInjectivelyFibrant_model hC
  have h := (mapSpace.isWeakEquivalence_postcomp_of_levelwise hg hZ hM Y).comp
    (hα.isWeakEquivalence hC)
  have e : mapSpace.postcomp Y g ≫ mapSpace.precomp α (model (Functor.curry.obj Z)) =
      mapSpace.precomp α Z ≫ mapSpace.postcomp X g := by
    refine SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
    exact NatTrans.ext (funext fun j ↦ (Category.assoc _ _ _).symm)
  rw [e] at h
  exact (Canon.IsWeakEquivalence.comp_iff_left
    (mapSpace.isWeakEquivalence_postcomp_of_levelwise hg hZ hM X)).1 h

variable {Z : Diagram 2}
  {wU wL : (part (boundary 1 unitIndex)).toDiagram ⟶ (part pairOld).toDiagram}
  {cU : corep (Index.mk 1 unitIndex) ⟶ (part pairCell).toDiagram}
  {cL : corep (Index.mk 1 unitIndex) ⟶ (part pairLong).toDiagram}

/-- **The boxes decide the restriction.**  Over the data `o` outside the upper left box,
restriction of maps out of the configuration to the data with the long box is bijective on
components when some bijection, in coordinates `θU` and `θL` on the components of the fillers,
carries the upper left box of each map to its long box. -/
theorem bijective_restrictionOver_of_boxes (hZ : Canon.IsInjectivelyFibrant Z)
    (hC : IsTarget (Functor.curry.obj Z))
    (sqU : IsPushout wU (part (boundary 1 unitIndex)).ι (Sub.homOfLE (part_mono pairOld_le)) cU)
    (sqL : IsPushout wL (part (boundary 1 unitIndex)).ι
      (Sub.homOfLE (part_mono pairOld_le_long)) cL)
    (o : (mapSpace (part pairOld).toDiagram Z) _⦋0⦌) {A B : Type*}
    {θU : SSet.π₀ (pullback (mapSpace.precomp (part (boundary 1 unitIndex)).ι Z)
      (SSet.const (X := Δ[0]) ((mapSpace.precomp wU Z).app _ o)) : SSet.{0}) → A}
    {θL : SSet.π₀ (pullback (mapSpace.precomp (part (boundary 1 unitIndex)).ι Z)
      (SSet.const (X := Δ[0]) ((mapSpace.precomp wL Z).app _ o)) : SSet.{0}) → B}
    (hU : Function.Bijective θU) (hL : Function.Bijective θL) {Φ : A → B}
    (hΦ : Function.Bijective Φ)
    (h : ∀ y : (pullback
        (mapSpace.precomp (Sub.homOfLE (part_mono pairLong_le)) Z ≫
          mapSpace.precomp (Sub.homOfLE (part_mono pairOld_le_long)) Z)
        (SSet.const (X := Δ[0]) o) : SSet.{0}) _⦋0⦌,
      ∀ (u : (pullback (mapSpace.precomp (part (boundary 1 unitIndex)).ι Z)
          (SSet.const (X := Δ[0]) ((mapSpace.precomp wU Z).app _ o)) : SSet.{0}) _⦋0⦌)
        (v : (pullback (mapSpace.precomp (part (boundary 1 unitIndex)).ι Z)
          (SSet.const (X := Δ[0]) ((mapSpace.precomp wL Z).app _ o)) : SSet.{0}) _⦋0⦌),
        (pullback.fst (mapSpace.precomp (part (boundary 1 unitIndex)).ι Z)
            (SSet.const (X := Δ[0]) ((mapSpace.precomp wU Z).app _ o))).app _ u =
          (mapSpace.precomp (cU ≫ Sub.homOfLE (part_mono pairCell_le)) Z).app _
            ((pullback.fst (mapSpace.precomp (Sub.homOfLE (part_mono pairLong_le)) Z ≫
              mapSpace.precomp (Sub.homOfLE (part_mono pairOld_le_long)) Z)
              (SSet.const (X := Δ[0]) o)).app _ y) →
        (pullback.fst (mapSpace.precomp (part (boundary 1 unitIndex)).ι Z)
            (SSet.const (X := Δ[0]) ((mapSpace.precomp wL Z).app _ o))).app _ v =
          (mapSpace.precomp (cL ≫ Sub.homOfLE (part_mono pairLong_le)) Z).app _
            ((pullback.fst (mapSpace.precomp (Sub.homOfLE (part_mono pairLong_le)) Z ≫
              mapSpace.precomp (Sub.homOfLE (part_mono pairOld_le_long)) Z)
              (SSet.const (X := Δ[0]) o)).app _ y) →
        θL (SSet.π₀.mk v) = Φ (θU (SSet.π₀.mk u))) :
    Function.Bijective (SSet.mapπ₀ (restrictionOver Z (Sub.homOfLE (part_mono pairOld_le_long))
      (Sub.homOfLE (part_mono pairLong_le)) (SSet.const o))) := by
  let a := Sub.homOfLE (part_mono pairOld_le)
  let e := Sub.homOfLE (part_mono pairCell_le)
  let l := Sub.homOfLE (part_mono pairOld_le_long)
  let b := Sub.homOfLE (part_mono pairLong_le)
  have hab : a ≫ e = l ≫ b := (Sub.homOfLE_comp _ _).trans (Sub.homOfLE_comp _ _).symm
  have : Mono (a ≫ e) := inferInstance
  have : Mono (l ≫ 𝟙 _) := inferInstance
  obtain ⟨rU, hrU, hrU'⟩ := exists_isWeakEquivalence_fibre_of_attached hZ sqU e
    (isLocal_pairCell.isWeakEquivalence_precomp_of_fibrant hZ hC) (SSet.const o)
  obtain ⟨rL, hrL, hrL'⟩ := exists_isWeakEquivalence_fibre_of_attached hZ sqL (𝟙 _)
    (by rw [Canon.mapSpace.precomp_id]; exact Canon.IsWeakEquivalence.of_isIso _) (SSet.const o)
  let kU := (pullback.congrHom (show mapSpace.precomp b Z ≫ mapSpace.precomp l Z =
      mapSpace.precomp (a ≫ e) Z by rw [hab, Canon.mapSpace.precomp_comp]) rfl).hom ≫ rU ≫
    (pullback.congrHom (rfl : mapSpace.precomp (part (boundary 1 unitIndex)).ι Z = _)
      (SSet.const_comp o (mapSpace.precomp wU Z))).hom
  let kL := (pullback.congrHom (show mapSpace.precomp l Z = mapSpace.precomp (l ≫ 𝟙 _) Z by
      rw [Category.comp_id]) rfl).hom ≫ rL ≫
    (pullback.congrHom (rfl : mapSpace.precomp (part (boundary 1 unitIndex)).ι Z = _)
      (SSet.const_comp o (mapSpace.precomp wL Z))).hom
  have hkU : Function.Bijective (SSet.mapπ₀ kU) :=
    ((Canon.IsWeakEquivalence.of_isIso _).comp
      (hrU.comp (Canon.IsWeakEquivalence.of_isIso _))).bijective_mapπ₀
  have hkL : Function.Bijective (SSet.mapπ₀ kL) :=
    ((Canon.IsWeakEquivalence.of_isIso _).comp
      (hrL.comp (Canon.IsWeakEquivalence.of_isIso _))).bijective_mapπ₀
  have eU : kU ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ mapSpace.precomp (cU ≫ e) Z := by
    dsimp [kU, pullback.map]
    erw [Category.assoc, Category.assoc, pullback.lift_fst, hrU', pullback.lift_fst_assoc]
    rfl
  have eL : kL ≫ pullback.fst _ _ = pullback.fst _ _ ≫ mapSpace.precomp cL Z := by
    dsimp [kL, pullback.map]
    erw [Category.assoc, Category.assoc, pullback.lift_fst, hrL', pullback.lift_fst_assoc]
    exact congrArg (fun t => _ ≫ mapSpace.precomp t Z) (Category.comp_id cL)
  let r := restrictionOver Z l b (SSet.const o)
  have eR : r ≫ kL ≫ pullback.fst _ _ = pullback.fst _ _ ≫ mapSpace.precomp (cL ≫ b) Z := by
    have er : r ≫ pullback.fst _ _ = pullback.fst _ _ ≫ mapSpace.precomp b Z :=
      pullback.lift_fst _ _ _
    rw [eL, ← Category.assoc, er, Category.assoc, Canon.mapSpace.precomp_comp]
  have key : (θL ∘ SSet.mapπ₀ kL) ∘ SSet.mapπ₀ r = (Φ ∘ θU) ∘ SSet.mapπ₀ kU := by
    funext x
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective x
    simp only [Function.comp_apply, SSet.mapπ₀_mk]
    exact h y _ _ (ConcreteCategory.congr_hom (NatTrans.congr_app eU (op ⦋0⦌)) y)
      (ConcreteCategory.congr_hom (NatTrans.congr_app eR (op ⦋0⦌)) y)
  exact (Function.Bijective.of_comp_iff' (hL.comp hkL) _).1 (key ▸ (hΦ.comp hU).comp hkU)

end CobordismLow.Local
