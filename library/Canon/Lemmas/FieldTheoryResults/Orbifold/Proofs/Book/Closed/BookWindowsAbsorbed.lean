/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.RegionsTrace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.BookTarget
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.BookAbsorbed
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.LayeredPass
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.RegionGaps

/-!
# Operators of two layers on the regions of a book

A book with the weights of its binding absorbs the contractions at the gaps of its regions.  So
behind it an operator that is, on each region, two loops round a coupon between the weights of the
layers may be replaced by one that passes the closed row to the averaged operators on the windows.

## Main results

* `FieldTheoryResults.Orbifold.bookOp_regionContraction`: the book absorbs the contractions of a region.
* `FieldTheoryResults.Orbifold.exists_bookWindows`: **the operator behind the book**.
-/

open CategoryTheory MonoidalCategory BraidedCategory Autonomous
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips)
open ReshetikhinTuraev (Component)
open TangleB.RibbonCat (signedObj)

universe w v u u'

noncomputable section

namespace FieldTheoryResults.Orbifold

attribute [local instance] linePairing
attribute [local instance] CrossingObject.monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- **A book absorbs the contractions of an interior region.** -/
theorem bookOp_regionContraction {n g a b : ℕ} (w : List (Fin (n - 1) × Bool)) (sl : Fin n → C)
    (hs : ∀ i, sl (Braid.strandPerm w i) = sl i) (hab : a = b + 1) (hg : a + g < n)
    (pre post : List (SweepLetter C))
    (hW : sweepWord D.T sl = pre ++ (regionWord D.T
      (fun m : Fin g => sl ⟨a + m, by omega⟩) ++ post))
    (hp : pre.length = 5 * a + 1) :
    (bookOp θ D.T sl hs (fun m => datumCoupon D (bookFlips w)[m.1].positive
        (bookExponent w (bindingExponent w (classEdge w)) m)) ≫ sweepMap D.T sl) ≫
      (castIso sweepObj hW).hom ≫ blockOp sweepObj pre
        ((restWord D _).hom ≫ restContraction D _ ≫ (restWord D _).inv) post ≫
      (castIso sweepObj hW.symm).hom =
    bookOp θ D.T sl hs (fun m => datumCoupon D (bookFlips w)[m.1].positive
        (bookExponent w (bindingExponent w (classEdge w)) m)) ≫ sweepMap D.T sl := by
  refine blockOp_restContraction_absorbed D sl _ (fun j h₁ h₂ => ?_) _ hW hp
  rw [Category.assoc, bookOp_classEdge (D := D) (by omega) sl hs]
  exact bookOp_gapsContract D (by omega) (mk_classSlot w) sl hs (by omega) (by omega)

variable [IsIdempotentComplete C] [IsAlgClosed k] [TensorCat.IsFusion k C]

/-- **Operators of two layers behind a book** are operators on the windows of the pipes. -/
theorem exists_bookWindows {Col : Type u'} (obj : Col → C) {n : ℕ} (hn : 2 ≤ n)
    {w : List (Fin (n - 1) × Bool)} {s : Component w → Fin n}
    (hs : ∀ c, Component.mk w (s c) = c) (col : Fin n → Col)
    (h : ∀ i, obj (col (Braid.strandPerm w i)) = obj (col i)) {r : ℕ} (a b g m : Fin r → ℕ)
    (hab : ∀ i, a i = 1 + b i) (h' : ∀ i, m i + (g i + 2) + b i = n)
    (hsep : ∀ i i', i < i' → b i + (g i + 2) ≤ b i' ∨ b i' + (g i' + 2) ≤ b i)
    (E : ∀ i (c : Fin (g i) → Col), restBlock D (fun j => ((obj (c j))ᘁ : C)) ⟶
      restBlock D fun j => ((obj (c j))ᘁ : C))
    (pre post : Fin r → List (SweepLetter C))
    (hW : ∀ i, sweepWord D.T (fun j => obj (col j)) = pre i ++ (regionWord D.T (fun j : Fin (g i) =>
      obj (col ⟨a i + j, by have := h' i; have := hab i; omega⟩)) ++ post i))
    (hp : ∀ i, (pre i).length = 5 * a i + 1)
    {V : listObj signedObj (rowWord D.T fun j => obj (col j)) ⟶
      listObj signedObj (rowWord D.T fun j => obj (col j))}
    (hV : V ≫ sweepMap D.T (fun j => obj (col j)) = sweepMap D.T (fun j => obj (col j)) ≫
      blocksOp sweepObj (sweepWord D.T fun j => obj (col j)) pre
        (fun i => regionWord D.T fun j : Fin (g i) =>
          obj (col ⟨a i + j, by have := h' i; have := hab i; omega⟩)) post hW
        fun i => (restWord D _).hom ≫ ((blockWeight D _ 0 ≪≫ blockWeight D _ 1).hom ≫
          restLoop D _ 0 (restLoop D _ 1 (E i fun j : Fin (g i) =>
            col ⟨a i + j, by have := h' i; have := hab i; omega⟩)) ≫
          (blockWeight D _ 0 ≪≫ blockWeight D _ 1).inv) ≫ (restWord D _).inv) :
    ∃ V' : listObj signedObj (rowWord D.T fun j => obj (col j)) ⟶
        listObj signedObj (rowWord D.T fun j => obj (col j)),
      V' ≫ rowClose D (fun j => obj (col j)) = rowClose D (fun j => obj (col j)) ≫
        (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ (windowsOp b (fun i => g i + 2) m h'
          (fun j => pipeObject D ((obj (col j))ᘁ : C)) fun i => layeredWindowOp D
            (fun j : Fin (g i + 2) => ((obj (col ⟨j + b i, by have := h' i; omega⟩))ᘁ : C))
            (E i fun j : Fin (g i) => col ⟨(j + 1) + b i, by have := h' i; omega⟩)).1 ▷
          (D.T ⊗ (D.T ⊗ 𝟙_ C)) ∧
      (bookOp θ D.T (fun j => obj (col j)) h (pageFlips D w) ≫
          rowLines (bindingWeight w D (rowChoice w s)) fun j => obj (col j)) ≫ V' =
        (bookOp θ D.T (fun j => obj (col j)) h (pageFlips D w) ≫
          rowLines (bindingWeight w D (rowChoice w s)) fun j => obj (col j)) ≫ V := by
  obtain rfl : a = fun i => b i + 1 := funext fun i => (hab i).trans (Nat.add_comm _ _)
  let B := bookOp θ D.T (fun j => obj (col j)) h (pageFlips D w) ≫
    rowLines (bindingWeight w D (rowChoice w s)) fun j => obj (col j)
  refine exists_absorbedWindows D _ b (fun i => g i + 2) m h' pre _ post hW (fun i i' hi => ?_)
    (fun i => (restWord D _).hom ≫ restContraction D _ ≫ (restWord D _).inv) _ _ (fun i => ?_)
    (fun i => ?_) hV
  · have hl : ∀ {g : ℕ} (c : Fin g → C), (regionWord D.T c).length = 5 * g + 2 := fun c => by
      simp [regionWord, gapWord, slotWord, List.length_flatMap]
      omega
    simp only [hp, hl]
    have := hsep i i' hi
    omega
  · refine Eq.trans ?_ (leafPass_layered D obj (E i) (h' i) col (hW i) (hp i))
    simp [layeredOp, Category.assoc]
  · exact blockOp_restContraction_absorbed D _ (B ≫ sweepMap D.T fun j => obj (col j))
      (fun j h₁ h₂ => (Category.assoc _ _ _).trans (bookOp_gapsContract D hn hs _ h
        (lt_of_lt_of_le (Nat.succ_pos _) h₁) (by have := h' i; omega))) _
      (hW i) (hp i)

end FieldTheoryResults.Orbifold

end
