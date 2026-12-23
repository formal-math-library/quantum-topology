/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.BlocksSeparated
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.RegionsClose

/-!
# Operators on regions behind maps that a book absorbs

An operator `V` on the row at rest is, in the order of the sweep, operators on separated blocks.
If what comes before it absorbs maps on these blocks and the maps followed by the operators pass
the closed gaps to morphisms of `C_A` on windows, then `V` may be replaced behind it by an
operator that passes the closed row to these windows.

## Main results

* `FieldTheoryResults.Orbifold.blocksOp_absorbed`: maps absorbed on each block are absorbed together.
* `FieldTheoryResults.Orbifold.exists_absorbedWindows`: the replacement.
-/

open CategoryTheory MonoidalCategory BraidedCategory Autonomous
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Words

variable {L : Type w} {E : Type u} [Category.{v} E] [MonoidalCategory E] (o : L → E)

/-- **Maps absorbed on each of several blocks are absorbed together.** -/
theorem blocksOp_absorbed {W : List L} {X : E} (f : X ⟶ listObj o W) :
    ∀ {r : ℕ} (pre mid post : Fin r → List L) (h : ∀ i, W = pre i ++ (mid i ++ post i))
      (c : ∀ i, listObj o (mid i) ⟶ listObj o (mid i))
      (_ : ∀ i, f ≫ (castIso o (h i)).hom ≫ blockOp o (pre i) (c i) (post i) ≫
        (castIso o (h i).symm).hom = f),
      f ≫ blocksOp o W pre mid post h c = f
  | 0, _, _, _, _, _, _ => Category.comp_id f
  | r + 1, pre, mid, post, h, c, hc => by
    simp only [blocksOp]
    rw [reassoc_of% hc 0]
    exact blocksOp_absorbed f (fun i => pre i.succ) (fun i => mid i.succ) (fun i => post i.succ)
      (fun i => h i.succ) (fun i => c i.succ) fun i => hc i.succ

end Words

attribute [local instance] CrossingObject.monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  [IsIdempotentComplete C] {n : ℕ} (sl : Fin n → C)

instance : IsIso (sweepMap D.T sl) :=
  inferInstanceAs (IsIso ((BookPicture.signedIso sweepObj (signedObj_rowWord D.T sl)).hom ≫
    layerMap sweepObj (layerPath_sweepBlocks (sweepWord D.T sl))))

/-- **Operators on regions behind absorbed maps**: behind `B` the operator `V` is one that passes
the closed row to the windows. -/
theorem exists_absorbedWindows {r : ℕ} (b q m : Fin r → ℕ) (h : ∀ i, m i + q i + b i = n)
    (pre mid post : Fin r → List (SweepLetter C))
    (hW : ∀ i, sweepWord D.T sl = pre i ++ (mid i ++ post i))
    (hs : ∀ i j, i < j → (pre i).length + (mid i).length ≤ (pre j).length ∨
      (pre j).length + (mid j).length ≤ (pre i).length)
    (c x : ∀ i, listObj sweepObj (mid i) ⟶ listObj sweepObj (mid i))
    (f : ∀ i, slotsObj (fun j : Fin (q i) =>
        pipeObject D ((sl ⟨j + b i, by have := h i; omega⟩)ᘁ : C)) ⟶
      slotsObj (fun j : Fin (q i) =>
        pipeObject D ((sl ⟨j + b i, by have := h i; omega⟩)ᘁ : C)))
    (hpass : ∀ i, ((castIso sweepObj (hW i)).hom ≫ blockOp sweepObj (pre i) (c i ≫ x i) (post i) ≫
        (castIso sweepObj (hW i).symm).hom) ≫ (D.Tᘁ : C) ◁ gapsClose D sl =
      (D.Tᘁ : C) ◁ gapsClose D sl ≫ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁
        (windowOp (b i) (q i) (m i) (h i) (fun s => pipeObject D ((sl s)ᘁ : C)) (f i)).1 ▷
          (D.T ⊗ (D.T ⊗ 𝟙_ C)))
    {U : C} {B : U ⟶ listObj signedObj (rowWord D.T sl)}
    (hB : ∀ i, (B ≫ sweepMap D.T sl) ≫ (castIso sweepObj (hW i)).hom ≫
        blockOp sweepObj (pre i) (c i) (post i) ≫ (castIso sweepObj (hW i).symm).hom =
      B ≫ sweepMap D.T sl)
    {V : listObj signedObj (rowWord D.T sl) ⟶ listObj signedObj (rowWord D.T sl)}
    (hV : V ≫ sweepMap D.T sl = sweepMap D.T sl ≫
      blocksOp sweepObj (sweepWord D.T sl) pre mid post hW x) :
    ∃ V' : listObj signedObj (rowWord D.T sl) ⟶ listObj signedObj (rowWord D.T sl),
      V' ≫ rowClose D sl = rowClose D sl ≫ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁
        (windowsOp b q m h (fun s => pipeObject D ((sl s)ᘁ : C)) f).1 ▷
          (D.T ⊗ (D.T ⊗ 𝟙_ C)) ∧
      B ≫ V' = B ≫ V := by
  let G := blocksOp sweepObj (sweepWord D.T sl) pre mid post hW fun i => c i ≫ x i
  have hV' : (sweepMap D.T sl ≫ G ≫ inv (sweepMap D.T sl)) ≫ sweepMap D.T sl =
      sweepMap D.T sl ≫ G := by simp
  refine ⟨sweepMap D.T sl ≫ G ≫ inv (sweepMap D.T sl),
    rowClose_of_blocksOp D sl b q m h pre mid post hW _ f hpass hV', ?_⟩
  rw [← cancel_mono (sweepMap D.T sl), Category.assoc, Category.assoc B V, hV, hV',
    ← Category.assoc, ← Category.assoc B]
  refine Eq.trans ?_ (congrArg (· ≫ blocksOp sweepObj (sweepWord D.T sl) pre mid post hW x)
    (blocksOp_absorbed sweepObj _ pre mid post hW c hB))
  simp only [Category.assoc]
  exact congrArg (fun z => B ≫ sweepMap D.T sl ≫ z)
    (blocksOp_comp sweepObj _ pre mid post hW hs c x).symm

end FieldTheoryResults.Orbifold

end
