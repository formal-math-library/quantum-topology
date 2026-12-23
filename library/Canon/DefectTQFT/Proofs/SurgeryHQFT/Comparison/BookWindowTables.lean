/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Letter
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Triangles
import Canon.Lemmas.StateSum.WindowTrees

/-!
# The colours of the ten triangles of a window

The labels and states of the trees of a window before and after a crossing as colours of the ten
triangles of the row at the window, from left to right.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.windowStartColours`, `windowEndColours`: the colours.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.windowRowColours`: colours of a row with those of a
  window put in.
-/

open Function StateSum

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

variable {n : ℕ} {I I₀ : Type*}

/-- The sides of the triangles of a window before a crossing, in the order of their vectors. -/
def windowStartSides (L : WindowLabels I) (ℓ : Fin 9 → I) : Fin 10 → Fin 3 → I :=
  ![![ℓ 0, L.pb, ℓ 1], ![L.pt, ℓ 2, ℓ 0], ![L.ad, L.bb, ℓ 1], ![ℓ 4, ℓ 2, L.au],
    ![ℓ 3, L.bb, ℓ 6], ![ℓ 4, ℓ 8, ℓ 3], ![L.cd, ℓ 5, ℓ 6], ![L.et, ℓ 8, L.cu],
    ![ℓ 7, ℓ 5, L.bq], ![L.et, L.qt, ℓ 7]]

/-- The sides of the triangles of a window after a crossing, in the order of their vectors. -/
def windowEndSides (L : WindowLabels I) (ℓ : Fin 9 → I) : Fin 10 → Fin 3 → I :=
  ![![ℓ 2, L.pb, ℓ 0], ![L.pt, ℓ 8, ℓ 2], ![L.cd, ℓ 4, ℓ 0], ![L.et, ℓ 8, L.cu],
    ![ℓ 3, ℓ 4, ℓ 1], ![L.et, ℓ 6, ℓ 3], ![L.ad, L.bb, ℓ 1], ![ℓ 7, ℓ 6, L.au],
    ![ℓ 5, L.bb, L.bq], ![ℓ 7, L.qt, ℓ 5]]

/-- The colours of a window before a crossing. -/
def windowStartColours (L : WindowLabels I) (ℓ : Fin 9 → I) (r : Fin 10 → I₀) (i : Fin 10) :
    (Fin 3 → I) × I₀ :=
  (windowStartSides L ℓ i, r i)

/-- The colours of a window after a crossing: the triangles keep their states at their places in
the table of the crossing. -/
def windowEndColours (L : WindowLabels I) (ℓ : Fin 9 → I) (r : Fin 10 → I₀) (i : Fin 10) :
    (Fin 3 → I) × I₀ :=
  (windowEndSides L ℓ i, r (turnPlace true i))

/-- The colours `σ` of a row with the colours `c` at the window at `a`. -/
def windowRowColours {α : Type*} (a : Fin (n - 1)) (c : Fin 10 → α) (σ : Index n → α) :
    Index n → α :=
  Function.extend (windowIndex a) c σ

/-- The colours put in are at the window. -/
theorem windowRowColours_windowIndex {α : Type*} (a : Fin (n - 1)) (c : Fin 10 → α)
    (σ : Index n → α) (i : Fin 10) : windowRowColours a c σ (windowIndex a i) = c i :=
  (windowIndex_injective a).extend_apply _ _ i

/-- Away from the window nothing changes. -/
theorem windowRowColours_of_notMem {α : Type*} (a : Fin (n - 1)) (c : Fin 10 → α)
    (σ : Index n → α) {y : Index n} (hy : ∀ i, windowIndex a i ≠ y) :
    windowRowColours a c σ y = σ y :=
  extend_apply' _ _ _ fun ⟨i, hi⟩ => hy i hi

/-- The labels and states of a window after a crossing are determined by its colours. -/
theorem windowEndColours_injective (L : WindowLabels I) :
    Injective fun p : (Fin 9 → I) × (Fin 10 → I₀) => windowEndColours L p.1 p.2 := by
  rintro ⟨ℓ, r⟩ ⟨ℓ', r'⟩ e
  have hs : ∀ i m, windowEndSides L ℓ i m = windowEndSides L ℓ' i m := fun i m =>
    congrFun (congrArg Prod.fst (congrFun e i)) m
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
  · fin_cases q
    exacts [hs 0 2, hs 4 2, hs 0 0, hs 4 0, hs 2 1, hs 8 0, hs 5 1, hs 7 0, hs 1 1]
  · obtain ⟨i, rfl⟩ := (turnPlace true).surjective q
    exact congrArg Prod.snd (congrFun e i)

/-- The labels and states of a window before a crossing are determined by its colours. -/
theorem windowStartColours_injective (L : WindowLabels I) :
    Injective fun p : (Fin 9 → I) × (Fin 10 → I₀) => windowStartColours L p.1 p.2 := by
  rintro ⟨ℓ, r⟩ ⟨ℓ', r'⟩ e
  have hs : ∀ i m, windowStartSides L ℓ i m = windowStartSides L ℓ' i m := fun i m =>
    congrFun (congrArg Prod.fst (congrFun e i)) m
  refine Prod.ext (funext fun q => ?_) (funext fun i => congrArg Prod.snd (congrFun e i))
  fin_cases q
  exacts [hs 0 0, hs 0 2, hs 1 1, hs 4 0, hs 3 0, hs 6 1, hs 4 2, hs 8 0, hs 5 1]

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
