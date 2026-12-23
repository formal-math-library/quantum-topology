/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.GapLines
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.FlipUndo

/-!
# The product of the pipes opened to the row at rest

The inclusions of the products and of the pipes, with the turned flips at the gaps, lead from the
product of the pipes between its end lines back to the row at rest.  Opened and closed again, the
product is contracted with the lines next to it.

## Main definitions

* `FieldTheoryResults.Orbifold.segmentUnmap`: a pipe to its segment, the weights undone.
* `FieldTheoryResults.Orbifold.segmentsOpen`, `gapsOpen`, `rowOpen`: the product of the pipes opened.

## Main results

* `FieldTheoryResults.Orbifold.segmentUnmap_map`: a pipe opened and closed.
* `FieldTheoryResults.Orbifold.rowOpen_close`: opened and closed, the ends are contracted.
-/

open CategoryTheory MonoidalCategory BraidedCategory Autonomous Pivotal
open MonObj ComonObj
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SpecialOrbifoldDatum.CrossingObject (pairProj pairIncl)
open DefectTQFT.BookCells (couponFront)
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

attribute [local instance] CrossingObject.monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

variable [IsIdempotentComplete C]

variable (S : C)

/-- **A pipe to its segment**, the weights undone. -/
def segmentUnmap : (pipeObject D S).X ⟶ pipeStrands D S :=
  segmentIncl D S ≫ ((outerWeight D).inv ▷ innerPipe D S ⊗ₘ (D.sheetWeight 0).homᘁ)

/-- **A pipe opened and closed.** -/
theorem segmentUnmap_map : segmentUnmap D S ≫ segmentMap D S = 𝟙 _ := by
  simp only [segmentUnmap, segmentMap, Category.assoc]
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, ← comp_whiskerRight,
    ← comp_rightAdjointMate]
  simp only [Iso.inv_hom_id, id_whiskerRight, rightAdjointMate_id, id_tensorHom_id,
    Category.id_comp, segmentIncl, segmentProj]
  have e : (pipeIncl D S ≫ onTail D.T (D.T ⊗ S) (dualFlip D D.vertex)) ≫
      onTail D.T (D.T ⊗ S) (dualFlip D D.vertexBar) ≫ pipeProj D S = 𝟙 (pipeCarrier D S) := by
    rw [Category.assoc, reassoc_of% onTail_comp D.T (D.T ⊗ S), dualFlip_vertex_vertexBar,
      reassoc_of% pipeIncl_contraction D S, pipeIncl_proj]
  exact e

/-- **The segments of a sweep opened**: the inclusions of the products and pipes, with the turned
flips back at the gaps. -/
def segmentsOpen : ∀ {n : ℕ} (sl : Fin n → C),
    (slotsObj fun s => pipeObject D ((sl s)ᘁ : C)).X ⊗ (D.T ⊗ (D.T ⊗ 𝟙_ C)) ⟶
      D.T ⊗ listObj sweepObj (gapsTail D.T sl)
  | 0, _ => actFirstLeft D.bimodule.actLeft (D.T ⊗ 𝟙_ C)
  | _ + 1, sl =>
    pairIncl _ _ ▷ _ ≫ (α_ _ _ _).hom ≫ segmentUnmap D ((sl 0)ᘁ : C) ▷ _ ≫
      (strandsIso D ((sl 0)ᘁ : C) _).inv ≫
      D.T ◁ D.T ◁ ((sl 0)ᘁ : C) ◁ (D.Tᘁ : C) ◁ ((D.Tᘁ : C) ◁ segmentsOpen (fun s => sl s.succ) ≫
        couponFront (rightTurn θ D.T (sideVertexBar D)) _)

/-- **The gaps and segments opened**, behind the left corner. -/
def gapsOpen {n : ℕ} (sl : Fin n → C) :
    (D.Tᘁ : C) ⊗ ((slotsObj fun s => pipeObject D ((sl s)ᘁ : C)).X ⊗ (D.T ⊗ (D.T ⊗ 𝟙_ C))) ⟶
      listObj sweepObj (gapsWord D.T sl) :=
  (D.Tᘁ : C) ◁ segmentsOpen D sl ≫ couponFront (rightTurn θ D.T (sideVertexBar D)) _

omit [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
/-- The sweep is joined with its blocks. -/
theorem layerPath_toBlocks (l : List (SweepLetter C)) :
    LayerPath sweepDepth l (sweepBlocks l) :=
  LayerPath.of_filter_eq fun i => by
    have h : ∀ j, List.filter (fun a => sweepDepth a == i) (l.filter fun a => sweepDepth a == j) =
        if i = j then l.filter (fun a => sweepDepth a == i) else [] := fun j => by
      rw [List.filter_filter]
      split_ifs with hij
      · subst hij; simp
      · exact List.filter_eq_nil_iff.2 fun x _ hx => hij (by simp at hx; omega)
    simp only [sweepBlocks, List.filter_append, h]
    obtain rfl | rfl | rfl | hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i := by omega
    · simp
    · simp
    · simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact List.filter_eq_nil_iff.2 fun x _ hx => by
        have := x.1.isLt
        simp [sweepDepth] at hx
        omega

/-- **The product of the pipes opened to the row at rest.** -/
def rowOpen {n : ℕ} (sl : Fin n → C) :
    (D.Tᘁ : C) ⊗
        ((D.Tᘁ : C) ⊗ ((slotsObj fun s => pipeObject D ((sl s)ᘁ : C)).X ⊗ (D.T ⊗ (D.T ⊗ 𝟙_ C)))) ⟶
      listObj signedObj (rowWord D.T sl) :=
  (D.Tᘁ : C) ◁ gapsOpen D sl ≫ layerMap sweepObj (layerPath_toBlocks (sweepWord D.T sl)) ≫
    (BookPicture.signedIso sweepObj (signedObj_rowWord D.T sl)).inv

/-- **The contraction of a product with the lines at its right end.** -/
def endRight (P : D.CrossingObject) :
    P.X ⊗ (D.T ⊗ (D.T ⊗ 𝟙_ C)) ⟶ P.X ⊗ (D.T ⊗ (D.T ⊗ 𝟙_ C)) :=
  contraction P.bimodule.actRight (actFirstLeft D.bimodule.actLeft (D.T ⊗ 𝟙_ C))

/-- **The contraction of a dual line with a product and the lines at its right end.** -/
def endLeft (P : D.CrossingObject) :
    (D.Tᘁ : C) ⊗ (P.X ⊗ (D.T ⊗ (D.T ⊗ 𝟙_ C))) ⟶ (D.Tᘁ : C) ⊗ (P.X ⊗ (D.T ⊗ (D.T ⊗ 𝟙_ C))) :=
  contraction (dualActLeft D.bimodule.actLeft) (actFirstLeft P.bimodule.actLeft _)

omit [IsIdempotentComplete C] in
/-- The flips at a gap in front of further lines. -/
theorem gapFront_comp (R : C) :
    couponFront (rightTurn θ D.T (sideVertexBar D)) R ≫
        couponFront (leftTurn θ D.T (sideVertex D)) R =
      couponFront (contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft) R := by
  have hc : ∀ {A B A' B' A'' B'' : C} (f : A ⊗ B ⟶ A' ⊗ B') (f' : A' ⊗ B' ⟶ A'' ⊗ B''),
      couponFront f R ≫ couponFront f' R = couponFront (f ≫ f') R :=
    fun f f' => by simp [DefectTQFT.BookCells.couponFront]
  rw [← gapFlipBar_comp]
  exact hc _ _

/-- **The segments opened and closed** are the contraction at the right end. -/
theorem segmentsOpen_close : ∀ {n : ℕ} (sl : Fin n → C),
    segmentsOpen D sl ≫ segmentsClose D sl = endRight D _
  | 0, _ => by
    change actFirstLeft D.bimodule.actLeft _ ≫ coLeft (A := D.A) _ = contraction μ[D.A] _
    exact act_coLeft (mul_actFirstLeft D.bimodule.mul_actLeft _)
  | n + 1, sl => by
    let S : C := (sl 0)ᘁ
    let P := slotsObj fun s : Fin n => pipeObject D ((sl s.succ)ᘁ : C)
    let R : C := D.T ⊗ (D.T ⊗ 𝟙_ C)
    let Q := pipeObject D S
    have middle : ∀ {U V W' : C} (o : P.X ⊗ R ⟶ D.T ⊗ U)
        (f : (D.Tᘁ : C) ⊗ (D.T ⊗ U) ⟶ V) (f' : V ⟶ (D.Tᘁ : C) ⊗ (D.T ⊗ U))
        (G : D.T ⊗ (D.T ⊗ (S ⊗ ((D.Tᘁ : C) ⊗ ((D.Tᘁ : C) ⊗ (D.T ⊗ U))))) ⟶ W'),
        f ≫ f' = couponFront (contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft) U →
        D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁
          couponFront (contraction (dualActLeft D.bimodule.actLeft) D.bimodule.actLeft) U ≫ G = G →
        (pairIncl Q P ▷ R ≫ (α_ _ _ _).hom ≫ segmentUnmap D S ▷ _ ≫
            (strandsIso D S _).inv ≫
              D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ ((D.Tᘁ : C) ◁ o ≫ f)) ≫
            D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ f' ≫ G =
          pairIncl Q P ▷ R ≫ (α_ _ _ _).hom ≫ segmentUnmap D S ▷ _ ≫
            (strandsIso D S _).inv ≫ D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ o ≫ G := by
      intro U V W' o f f' G h h'
      have e : D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ f ≫ D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ f' ≫ G = G := by
        simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp, h]
        exact h'
      simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, e]
    change (pairIncl Q P ▷ R ≫ (α_ _ _ _).hom ≫ segmentUnmap D S ▷ _ ≫
      (strandsIso D S _).inv ≫ D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁
        ((D.Tᘁ : C) ◁ segmentsOpen D (fun s => sl s.succ) ≫
          couponFront (rightTurn θ D.T (sideVertexBar D)) _)) ≫
      (D.T ◁ D.T ◁ S ◁ (D.Tᘁ : C) ◁ couponFront (leftTurn θ D.T (sideVertex D)) _ ≫
        glueStrands D (segmentMap D S) (segmentsClose D fun s => sl s.succ)) =
      endRight D (CrossingObject.pairObject Q P)
    refine (middle _ _ _ _ (gapFront_comp D _) (couponFront_glueStrands D (segmentMap_right D S)
      (segmentsClose_left D _))).trans ?_
    erw [whisker_glueStrands, segmentsOpen_close fun s => sl s.succ]
    have hn := contraction_natural (g := 𝟙 (D.T ⊗ (D.T ⊗ 𝟙_ C)))
      (l := actFirstLeft D.bimodule.actLeft (D.T ⊗ 𝟙_ C))
      (l' := actFirstLeft D.bimodule.actLeft (D.T ⊗ 𝟙_ C))
      (CrossingObject.pairProj_right Q P) (by simp)
    simp only [tensorHom_id] at hn
    have right : Q.X ◁ endRight D P ≫ (α_ Q.X P.X R).inv ≫ pairProj Q P ▷ R =
        (α_ Q.X P.X R).inv ≫ pairProj Q P ▷ R ≫
          endRight D (CrossingObject.pairObject Q P) := by
      simp only [endRight]
      erw [hn, contraction_actSecondRight]
      simp [R]
    simp only [glueStrands, Iso.inv_hom_id_assoc, MonoidalCategory.tensorHom_def, Category.assoc]
    erw [← comp_whiskerRight_assoc, segmentUnmap_map, id_whiskerRight, Category.id_comp, right,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, CrossingObject.pairIncl_proj,
      id_whiskerRight, Category.id_comp]

/-- **The gaps opened and closed.** -/
theorem gapsOpen_close {n : ℕ} (sl : Fin n → C) :
    gapsOpen D sl ≫ gapsClose D sl = (D.Tᘁ : C) ◁ endRight D _ ≫ endLeft D _ := by
  have hn := couponFront_contraction_natural (dualActLeft D.bimodule.actLeft)
    (segmentsClose_left D sl)
  rw [couponFront_contraction (R := D.T ⊗ (D.T ⊗ 𝟙_ C))] at hn
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (gapFront_comp D _)).trans hn))).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
        (congrArg ((D.Tᘁ : C) ◁ ·) (segmentsOpen_close D sl))))))

/-- **The row opened and closed is the contraction at its ends.** -/
theorem rowOpen_close {n : ℕ} (sl : Fin n → C) :
    rowOpen D sl ≫ rowClose D sl =
      (D.Tᘁ : C) ◁ ((D.Tᘁ : C) ◁ endRight D _ ≫ endLeft D _) := by
  have chain : ∀ {W B B' M : C} (f : W ⟶ M) (r : M ⟶ B') (i : B ≅ B') (q : B' ⟶ M) (g : M ⟶ W),
      r ≫ q = 𝟙 M → (f ≫ r ≫ i.inv) ≫ (i.hom ≫ q) ≫ g = f ≫ g := fun f r i q g h => by
    simp [reassoc_of% h]
  unfold rowOpen rowClose sweepMap
  refine (chain (M := listObj sweepObj (sweepWord D.T sl)) ((D.Tᘁ : C) ◁ gapsOpen D sl)
    (layerMap sweepObj (layerPath_toBlocks _)) _ (layerMap sweepObj (layerPath_sweepBlocks _)) _
    ((layerMap_trans sweepObj _ _ (LayerPath.refl _)).trans
    (layerMap_refl sweepObj _))).trans ?_
  exact (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
    (congrArg ((D.Tᘁ : C) ◁ ·) (gapsOpen_close D sl))

end FieldTheoryResults.Orbifold

end
