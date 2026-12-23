/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.RowWindow

/-!
# Blocks of the sweep through the closed row

If each of several operators on blocks of the word of the sweep passes the closed gaps to a
morphism of `C_A` on a window of pipes, then an operator on the row at rest that the order of the
sweep carries to their composite passes the closed row to the morphisms on the windows.  The blocks
and the windows are arbitrary: regions with and without slots both fit.

## Main results

* `FieldTheoryResults.Orbifold.rowClose_of_blocksOp`: the operator through the closed row.
-/

open CategoryTheory MonoidalCategory BraidedCategory Autonomous
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SpecialOrbifoldDatum.CrossingObject (comp_fst)
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

attribute [local instance] CrossingObject.monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  [IsIdempotentComplete C] {n : ℕ} (sl : Fin n → C)

/-- **Blocks of the sweep pass the closed gaps** together when each passes them to a morphism of
`C_A` on a window of pipes. -/
theorem blocksOp_gapsClose : ∀ {r : ℕ} (b q m : Fin r → ℕ) (h : ∀ i, m i + q i + b i = n)
    (pre mid post : Fin r → List (SweepLetter C))
    (hW : ∀ i, sweepWord D.T sl = pre i ++ (mid i ++ post i))
    (F : ∀ i, listObj sweepObj (mid i) ⟶ listObj sweepObj (mid i))
    (f : ∀ i, slotsObj (fun j : Fin (q i) =>
        pipeObject D ((sl ⟨j + b i, by have := h i; omega⟩)ᘁ : C)) ⟶
      slotsObj (fun j : Fin (q i) =>
        pipeObject D ((sl ⟨j + b i, by have := h i; omega⟩)ᘁ : C)))
    (_ : ∀ i, ((castIso sweepObj (hW i)).hom ≫ blockOp sweepObj (pre i) (F i) (post i) ≫
        (castIso sweepObj (hW i).symm).hom) ≫ (D.Tᘁ : C) ◁ gapsClose D sl =
      (D.Tᘁ : C) ◁ gapsClose D sl ≫ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁
        (windowOp (b i) (q i) (m i) (h i) (fun s => pipeObject D ((sl s)ᘁ : C)) (f i)).1 ▷
          (D.T ⊗ (D.T ⊗ 𝟙_ C))),
    blocksOp sweepObj (sweepWord D.T sl) pre mid post hW F ≫ (D.Tᘁ : C) ◁ gapsClose D sl =
      (D.Tᘁ : C) ◁ gapsClose D sl ≫ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁
        (windowsOp b q m h (fun s => pipeObject D ((sl s)ᘁ : C)) f).1 ▷
          (D.T ⊗ (D.T ⊗ 𝟙_ C)) := by
  intro r b q m h pre mid post hW F f hpass
  induction r with
  | zero =>
    change 𝟙 _ ≫ _ = _ ≫ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁
      (𝟙 (slotsObj fun s => pipeObject D ((sl s)ᘁ : C)).X) ▷ _
    rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | succ r ih =>
    have next : ∀ {U V : C} {A B : U ⟶ U} {G : U ⟶ V} {P Q : V ⟶ V},
        A ≫ G = G ≫ P → B ≫ G = G ≫ Q → A ≫ B ≫ G = G ≫ P ≫ Q := fun h₁ h₂ => by
      rw [h₂, reassoc_of% h₁]
    have e := next (hpass 0)
      (ih (fun i => b i.succ) (fun i => q i.succ) (fun i => m i.succ) (fun i => h i.succ)
        (fun i => pre i.succ) (fun i => mid i.succ) (fun i => post i.succ) (fun i => hW i.succ)
        (fun i => F i.succ) (fun i => f i.succ) fun i => hpass i.succ)
    rw [blocksOp, windowsOp]
    simp only [comp_fst, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
    have assoc : ∀ {A B E F G H : C} (a : A ⟶ B) (b : B ⟶ E) (c : E ⟶ F) (d : F ⟶ G)
        (x : G ⟶ H), (a ≫ b ≫ c ≫ d) ≫ x = (a ≫ b ≫ c) ≫ d ≫ x := fun a b c d x => by simp
    exact (assoc _ _ _ _ _).trans e

/-- **An operator on the row at rest that is blocks in the order of the sweep** passes the closed
row to the morphisms of `C_A` on the windows of pipes. -/
theorem rowClose_of_blocksOp {r : ℕ} (b q m : Fin r → ℕ) (h : ∀ i, m i + q i + b i = n)
    (pre mid post : Fin r → List (SweepLetter C))
    (hW : ∀ i, sweepWord D.T sl = pre i ++ (mid i ++ post i))
    (F : ∀ i, listObj sweepObj (mid i) ⟶ listObj sweepObj (mid i))
    (f : ∀ i, slotsObj (fun j : Fin (q i) =>
        pipeObject D ((sl ⟨j + b i, by have := h i; omega⟩)ᘁ : C)) ⟶
      slotsObj (fun j : Fin (q i) =>
        pipeObject D ((sl ⟨j + b i, by have := h i; omega⟩)ᘁ : C)))
    (hpass : ∀ i, ((castIso sweepObj (hW i)).hom ≫ blockOp sweepObj (pre i) (F i) (post i) ≫
        (castIso sweepObj (hW i).symm).hom) ≫ (D.Tᘁ : C) ◁ gapsClose D sl =
      (D.Tᘁ : C) ◁ gapsClose D sl ≫ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁
        (windowOp (b i) (q i) (m i) (h i) (fun s => pipeObject D ((sl s)ᘁ : C)) (f i)).1 ▷
          (D.T ⊗ (D.T ⊗ 𝟙_ C)))
    {V : listObj signedObj (rowWord D.T sl) ⟶ listObj signedObj (rowWord D.T sl)}
    (hV : V ≫ sweepMap D.T sl = sweepMap D.T sl ≫
      blocksOp sweepObj (sweepWord D.T sl) pre mid post hW F) :
    V ≫ rowClose D sl = rowClose D sl ≫ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁
      (windowsOp b q m h (fun s => pipeObject D ((sl s)ᘁ : C)) f).1 ▷
        (D.T ⊗ (D.T ⊗ 𝟙_ C)) := by
  refine ((reassoc_of% hV) _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (sweepMap D.T sl ≫ ·) (blocksOp_gapsClose D sl b q m h pre mid post hW F f hpass)

end FieldTheoryResults.Orbifold

end
