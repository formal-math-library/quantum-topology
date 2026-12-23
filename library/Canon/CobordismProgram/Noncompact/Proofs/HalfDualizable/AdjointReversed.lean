import Canon.CobordismGeneral.Values.Proofs.Reverse.CounitSquare
import Canon.CobordismGeneral.Values.Proofs.Reverse.Duals
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.AdjointClasses
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.Reversed

/-!
# Adjoint morphisms in a target read backwards

Reading the last direction backwards turns the 2-morphisms around and keeps the 1-morphisms, so a
morphism is left adjoint to another exactly when, in the reversed target, it is right adjoint.

## Main results

* `CobordismProgram.Noncompact.exists_adjunction_pinned_turn`: an adjunction of a marked space is
  one, with the adjoints exchanged, of the pinned space read backwards.
* `CobordismProgram.Noncompact.AdjHom.turn`: a map out of the cells read backwards exchanges the
  sides of adjunctions.
* `CobordismProgram.Noncompact.adjHom_revTarget_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismGeneral.Values (revSecond revMark revSecondTwice revTarget revDirections revMap
  revMap_of_ne exists_adjunction_turn isMarked_revSecond zeroColumn arrowPins edgeClass
  edgeClass_eq_mk exists_arrowPins_eq arrow_map_edgeClass cellsRevSecondIso isSegalSpace_revSpace
  isSymmetricMonoidalComplete_revTarget)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (arrow_homSpaceMap)
open CobordismLow.DimensionOne (classHom_bijective map_classHom)
open scoped Bicategory

noncomputable section

namespace CobordismProgram.Noncompact

section Turn

/-- An adjunction of a marked space whose space read backwards is a pinned space is, with the two
adjoints exchanged, an adjunction there. -/
theorem exists_adjunction_pinned_turn {W Y' : SimplicialObject (SimplicialObject SSet.{0})}
    {σ₀ : W _⦋0⦌ ⟶ discreteSpace (levelPoint Y' 0)} (h : IsMarked σ₀)
    (hr' : ∀ a, IsSegalSpace (Y'.obj a)) (hc' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b))
    (eW : pinned Y' = revSecond.obj W) (eσ : HEq (pinnedMark Y') (revMark σ₀))
    {a b : MarkedBicat h} {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    ∃ (g' : (⟨b.mark⟩ : MarkedBicat (isMarked_pinned hr' hc')) ⟶ ⟨a.mark⟩)
      (f' : (⟨a.mark⟩ : MarkedBicat (isMarked_pinned hr' hc')) ⟶ ⟨b.mark⟩),
      HEq g'.edge g.edge ∧ HEq f'.edge f.edge ∧ Nonempty (Bicategory.Adjunction g' f') := by
  obtain ⟨adj', -⟩ := exists_adjunction_turn h adj
  have key : ∀ (W' : SimplicialObject (SimplicialObject SSet.{0}))
      (σ' : W' _⦋0⦌ ⟶ discreteSpace (levelPoint Y' 0)) (h' : IsMarked σ') (_ : pinned Y' = W')
      (_ : HEq (pinnedMark Y') σ') (a b : MarkedBicat h') (f : a ⟶ b) (g : b ⟶ a)
      (_ : Bicategory.Adjunction f g),
      ∃ (f' : (⟨a.mark⟩ : MarkedBicat (isMarked_pinned hr' hc')) ⟶ ⟨b.mark⟩)
        (g' : (⟨b.mark⟩ : MarkedBicat (isMarked_pinned hr' hc')) ⟶ ⟨a.mark⟩),
        HEq f'.edge f.edge ∧ HEq g'.edge g.edge ∧ Nonempty (Bicategory.Adjunction f' g') := by
    intro W' σ' h' e₁ e₂ a b f g adj
    subst e₁
    obtain rfl := eq_of_heq e₂
    exact ⟨f, g, HEq.rfl, HEq.rfl, ⟨adj⟩⟩
  exact key _ _ (isMarked_revSecond h) eW eσ _ _ _ _ adj'

variable {Z : SimplicialObject (SimplicialObject SSet.{0})} (hr : ∀ a, IsSegalSpace (Z.obj a))
  (hc : ∀ b, IsSegalSpace (Z ⋙ (evaluation _ _).obj b))

/-- The edges between two points are those of the space read backwards. -/
theorem arrowPins_revSecond (x y : levelPoint Z 0) (t : (mapSpace (zeroColumn Z) x y) _⦋0⦌) :
    (arrowPins (H := revSecond.obj Z) x y).app (op ⦋0⦌) t = (arrowPins x y).app (op ⦋0⦌) t :=
  rfl

/-- The same edge in the space read backwards has the same morphism. -/
theorem arrow_edgeClass_revSecond {a b : MarkedBicat (isMarked_pinned hr hc)} (f : a ⟶ b)
    (f' : (⟨a.mark⟩ : MarkedBicat (isMarked_pinned (Y := revSecond.obj Z)
      (fun a ↦ isSegalSpace_revSpace (hr a)) (fun b ↦ hc b))) ⟶ ⟨b.mark⟩)
    (he : HEq f'.edge f.edge) :
    HoPoint.arrow (edgeClass (H := revSecond.obj Z) (fun a ↦ isSegalSpace_revSpace (hr a))
      (fun b ↦ hc b) f') = HoPoint.arrow (edgeClass hr hc f) := by
  obtain ⟨t, ht⟩ := exists_arrowPins_eq f.edge (marksOf_edge hr hc f)
  refine Eq.trans ?_ (congrArg HoPoint.arrow (edgeClass_eq_mk hr hc ht)).symm
  have ht' : (arrowPins (H := revSecond.obj Z) a.mark b.mark).app (op ⦋0⦌) t = f'.edge :=
    ((arrowPins_revSecond a.mark b.mark t).trans ht).trans (eq_of_heq he).symm
  exact congrArg HoPoint.arrow (edgeClass_eq_mk (H := revSecond.obj Z) _ _ ht')

end Turn

variable {X Y : NUpleSimplicialSpace.{0} 2} {H : HasCompleteCells X} (HY : HasCompleteCells Y)
  (φ : revSecond.obj (X.cells 1) ⟶ Y.cells 1) {A B : hoCat ((truncation 1 1).obj X)}
  {f : A ⟶ B} {g : B ⟶ A} {ψ : (truncation 1 1).obj X ⟶ (truncation 1 1).obj Y}
  (hφ : zeroSliceMap ψ ≫ (cellsColumnIso Y).inv =
    (cellsColumnIso X).inv ≫ Functor.whiskerRight φ ((evaluation _ _).obj (op ⦋0⦌)))

include φ hφ in
/-- **A map out of the cells read backwards exchanges the sides of adjunctions.** -/
theorem AdjHom.turn (h : AdjHom H f g) :
    AdjHom HY ((hoCat.map ψ).map g) ((hoCat.map ψ).map f) := by
  obtain ⟨a, b, F, G, hF, hG, ⟨adj⟩⟩ := h
  obtain ⟨G', F', hG', hF', ⟨adj'⟩⟩ :=
    exists_adjunction_pinned_turn (W := pinned (X.cells 1)) (Y' := revSecond.obj (X.cells 1))
      (σ₀ := pinnedMark (X.cells 1)) (isMarked_pinned (Y := X.cells 1) H.segalRow H.column)
      (fun a ↦ isSegalSpace_revSpace (H.segalRow a)) (fun b ↦ H.column b) rfl HEq.rfl adj
  let M := pinnedMarkMap φ (fun a ↦ isSegalSpace_revSpace (H.segalRow a)) (fun b ↦ H.column b)
    HY.segalRow HY.column
  have reads : ∀ {A B : hoCat ((truncation 1 1).obj X)} {k : A ⟶ B} {a b : H.Bicat} {K : a ⟶ b}
      (K' : (⟨a.mark⟩ : MarkedBicat (isMarked_pinned (Y := revSecond.obj (X.cells 1))
        (fun a ↦ isSegalSpace_revSpace (H.segalRow a)) (fun b ↦ H.column b))) ⟶ ⟨b.mark⟩),
      HEq K'.edge K.edge → Reads H K k → Reads HY (M.arr K') ((hoCat.map ψ).map k) := by
    intro A B k a b K K' he hk
    have e : HoPoint.arrow (homClass HY ((hoCat.map ψ).map k)) =
        (HoPoint.arrow (homClass H k)).map (zeroSliceMap ψ) := by
      refine Eq.trans ?_ (arrow_homSpaceMap ψ (homClass H k))
      refine congrArg HoPoint.arrow ((classHom_bijective HY.segalTrunc _ _).1 ?_)
      refine (classHom_homClass HY _).trans ?_
      conv_lhs => rw [← classHom_homClass H k]
      exact map_classHom _ (homClass H k)
    refine (arrow_map_edgeClass (H := revSecond.obj (X.cells 1))
      (fun a ↦ isSegalSpace_revSpace (H.segalRow a)) (fun b ↦ H.column b) HY.segalRow HY.column φ
      (a := ⟨a.mark⟩) (b := ⟨b.mark⟩) (a' := M.obj ⟨a.mark⟩) (b' := M.obj ⟨b.mark⟩) rfl rfl K'
      (M.arr K') rfl).symm.trans ?_
    refine (congrArg (HoArrow.map _)
      ((arrow_edgeClass_revSecond H.segalRow H.column K K' he).trans hk)).trans ?_
    rw [arrow_cellClass, arrow_cellClass, e, HoArrow.map_map, HoArrow.map_map, hφ]
  exact ⟨_, _, _, _, reads G' hG' hG, reads F' hF' hF, ⟨M.pseudofunctor.mapAdjunction adj'⟩⟩

/-- Reversing the last direction fixes the descriptions of the indices of edges. -/
theorem revDirections_map_cellsIndexIso (a : SimplexCategory) :
    (revDirections (1 : Fin 2)).map (cellsIndexIso a).hom = (cellsIndexIso a).hom := by
  refine funext fun i ↦ ?_
  match i with
  | ⟨0, _⟩ => exact revMap_of_ne _ _ (show (0 : Fin 2) ≠ 1 by decide)
  | ⟨1, _⟩ => exact Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The edges of the cells of the target read backwards are those of the target. -/
theorem cellsColumnIso_revTarget_inv (m : SegalGamma) (a : SimplexCategoryᵒᵖ) :
    (cellsColumnIso (((revTarget (1 : Fin 2)).obj C).obj m)).inv.app a =
      (cellsColumnIso (C.obj m)).inv.app a :=
  congrArg (fun t ↦ (C.obj m).map (Quiver.Hom.op t)) (revDirections_map_cellsIndexIso a.unop)

/-- The cells of the target read backwards have, on edges, the inverse comparison of
truncations. -/
theorem zeroSliceMap_truncRevIso_inv (m : SegalGamma) :
    zeroSliceMap ((truncRevIso C).inv.app m) ≫
        (cellsColumnIso (((revTarget (1 : Fin 2)).obj C).obj m)).inv =
      (cellsColumnIso (C.obj m)).inv ≫ Functor.whiskerRight
        (cellsRevSecondIso (1 : Fin 2) (C.obj m) (j := 1) rfl).inv
        ((evaluation _ _).obj (op ⦋0⦌)) := by
  refine NatTrans.ext (funext fun x ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app]
  simp only [Functor.whiskerRight_app, evaluation_obj_map, zeroSliceMap, cellsRevSecondIso,
    truncRevIso, NatIso.ofComponents_inv_app]
  change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
  refine Eq.trans (Category.id_comp
    ((cellsColumnIso (((revTarget (1 : Fin 2)).obj C).obj m)).inv.app x)) ?_
  refine Eq.trans ?_ (Category.comp_id ((cellsColumnIso (C.obj m)).inv.app x)).symm
  exact cellsColumnIso_revTarget_inv m x

/-- The cells of the target have, on edges, the comparison of truncations. -/
theorem zeroSliceMap_truncRevIso_hom (m : SegalGamma) :
    zeroSliceMap ((truncRevIso C).hom.app m) ≫ (cellsColumnIso (C.obj m)).inv =
      (cellsColumnIso (((revTarget (1 : Fin 2)).obj C).obj m)).inv ≫ Functor.whiskerRight
        (revSecond.map (cellsRevSecondIso (1 : Fin 2) (C.obj m) (j := 1) rfl).hom ≫
          revSecondTwice _)
        ((evaluation _ _).obj (op ⦋0⦌)) := by
  refine NatTrans.ext (funext fun x ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app]
  simp only [Functor.whiskerRight_app, evaluation_obj_map, zeroSliceMap, cellsRevSecondIso,
    truncRevIso, NatIso.ofComponents_hom_app, NatTrans.comp_app]
  change 𝟙 _ ≫ _ = _ ≫ 𝟙 _ ≫ 𝟙 _
  refine Eq.trans (Category.id_comp ((cellsColumnIso (C.obj m)).inv.app x)) ?_
  refine Eq.trans ?_ (congrArg
    ((cellsColumnIso (((revTarget (1 : Fin 2)).obj C).obj m)).inv.app x ≫ ·)
    (Category.comp_id _)).symm
  refine Eq.trans ?_ (Category.comp_id
    ((cellsColumnIso (((revTarget (1 : Fin 2)).obj C).obj m)).inv.app x)).symm
  exact (cellsColumnIso_revTarget_inv m x).symm

/-- **Reading the last direction backwards exchanges the sides of adjunctions.** -/
theorem adjHom_revTarget_iff (hC : IsSymmetricMonoidalComplete C) (m : SegalGamma)
    {a b : hoCat (((revTarget (1 : Fin 2)).obj C ⋙ truncation 1 1).obj m)} (f : a ⟶ b)
    (g : b ⟶ a) :
    AdjHom (hasCompleteCells hC m) ((hoCat.map ((truncRevIso C).hom.app m)).map g)
        ((hoCat.map ((truncRevIso C).hom.app m)).map f) ↔
      AdjHom (hasCompleteCells (isSymmetricMonoidalComplete_revTarget 1 hC) m) f g := by
  refine ⟨fun h ↦ ?_, fun h ↦
    h.turn (hasCompleteCells hC m) _ (zeroSliceMap_truncRevIso_hom m)⟩
  have h' := h.turn (hasCompleteCells (isSymmetricMonoidalComplete_revTarget 1 hC) m) _
    (zeroSliceMap_truncRevIso_inv m)
  have e : hoCat.map ((truncRevIso C).hom.app m) ⋙ hoCat.map ((truncRevIso C).inv.app m) =
      𝟭 _ := by
    rw [← hoCat.map_comp, Iso.hom_inv_id_app, hoCat.map_id]
  have key : ∀ F : hoCat (((revTarget (1 : Fin 2)).obj C ⋙ truncation 1 1).obj m) ⥤
      hoCat (((revTarget (1 : Fin 2)).obj C ⋙ truncation 1 1).obj m), F = 𝟭 _ →
      AdjHom (hasCompleteCells (isSymmetricMonoidalComplete_revTarget 1 hC) m) (F.map f)
        (F.map g) →
      AdjHom (hasCompleteCells (isSymmetricMonoidalComplete_revTarget 1 hC) m) f g := by
    rintro _ rfl h
    exact h
  exact key _ e h'

end CobordismProgram.Noncompact
