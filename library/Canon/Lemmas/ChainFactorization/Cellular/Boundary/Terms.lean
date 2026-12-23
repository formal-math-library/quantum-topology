/-
The terms of the boundary of a cell, item by item and cut by cut.
-/
import Canon.Lemmas.ChainFactorization.Cellular.BoundarySquare.Wrap
import Canon.Lemmas.ChainFactorization.Cellular.OpenLeibniz

/-!
# Signed sums over the terms of a boundary

Splitting is a derivation of lists of items; every block that may leave a component gives one of
its terms.

## Main results

* `ChainFactorization.signedSum_splitList_append`
* `ChainFactorization.cutItems_mem_splitTerms`, `ChainFactorization.wrapItems_mem_splitTerms`
* `ChainFactorization.splitList_mapEnds`
-/

universe u v w

namespace ChainFactorization

open CellList CellItem

variable {K : Type v} [CommRing K] {M : Type w} [AddCommGroup M] [Module K M] {L : Type u}
  {W CI OI OO : Type} (d : ℤ) (G : List (CellItem L W CI OI OO) → M)

/-- Splitting a concatenation: the first part, or the second with the sign of the degree of the
first. -/
theorem signedSum_splitList_append (A B : List (CellItem L W CI OI OO)) :
    signedSum K G (splitList d (A ++ B)) =
      signedSum K (fun t => G (t ++ B)) (splitList d A) +
        sign K ((A.map (CellItem.degree d)).sum) •
          signedSum K (fun t => G (A ++ t)) (splitList d B) := by
  rw [splitList_append, signedSum_append,
    signedSum_map_add G ((A.map (CellItem.degree d)).sum) (fun t => A ++ t)]
  simp [signedSum, Function.comp_def]

/-- Splitting a single item. -/
theorem splitList_singleton (x : CellItem L W CI OI OO) : splitList d [x] = x.splitTerms d := by
  simp [splitList]

/-- Every way to write a word as three pieces is one of its cuts. -/
theorem mem_cuts {E : Type*} (P B R : List E) : (P, B, R) ∈ cuts (P ++ (B ++ R)) := by
  simp only [cuts, List.mem_flatMap, List.mem_range, List.mem_map]
  refine ⟨P.length, by simp, B.length, by simp; omega, ?_⟩
  simp [List.drop_append]

/-- A block leaving a disc gives a term of it. -/
theorem cutItems_mem_splitTerms {P B R : List (ℕ × Option L)} (h : CutCond (2 ≤ ·) P B R) :
    (cutExponent d P B R, (cutItems disc 0 1 P B R : List (CellItem L W CI OI OO))) ∈
      (disc (P ++ (B ++ R)) : CellItem L W CI OI OO).splitTerms d := by
  simp only [splitTerms, List.mem_filterMap]
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨(P, B, R), mem_cuts P B R, ?_⟩
  simp [h₁, h₂, h₃, cutExponent, cutItems, splitWord]

/-- A block leaving an annulus gives a term of it. -/
theorem cutItems_mem_splitTerms_annulus (c : W) {P B R : List (ℕ × Option L)}
    (h : CutCond (fun _ => True) P B R) :
    (cutExponent 0 P B R, (cutItems (annulus c) 0 1 P B R : List (CellItem L W CI OI OO))) ∈
      (annulus c (P ++ (B ++ R)) : CellItem L W CI OI OO).splitTerms d := by
  simp only [splitTerms, List.mem_append, List.mem_filterMap]
  obtain ⟨h₁, h₂, -⟩ := h
  refine Or.inl ⟨(P, B, R), mem_cuts P B R, ?_⟩
  simp [h₁, h₂, cutExponent, cutItems, splitWord]

/-- A block around the marked point leaving an annulus gives a term of it. -/
theorem wrapItems_mem_splitTerms (c : W) {P M' R : List (ℕ × Option L)} (h : WrapCond P M' R) :
    (wrapExponent P M' R, (wrapItems c 0 1 P M' R : List (CellItem L W CI OI OO))) ∈
      (annulus c (P ++ (M' ++ R)) : CellItem L W CI OI OO).splitTerms d := by
  simp only [splitTerms, List.mem_append, List.mem_filterMap]
  obtain ⟨h₁, h₂⟩ := h
  refine Or.inr ⟨(P, M', R), mem_cuts P M' R, ?_⟩
  simp [h₁, h₂, wrapExponent, wrapItems]

/-- Splitting commutes with moving the ends that keeps the two new slots. -/
theorem splitTerms_mapEnds {f : ℕ → ℕ} (h0 : f 0 = 0) (h1 : f 1 = 1)
    (x : CellItem L W CI OI OO) :
    (x.mapEnds f).splitTerms d =
      (x.splitTerms d).map (Prod.map id (List.map (CellItem.mapEnds f))) := by
  cases x with
  | disc w =>
    simp only [mapEnds, splitTerms, List.map_filterMap]
    refine List.filterMap_congr fun ⟨P, B, R⟩ _ => ?_
    simp only
    split <;> simp [mapEnds, h0, h1]
  | annulus c w =>
    simp only [mapEnds, splitTerms, List.map_append, List.map_filterMap]
    refine congrArg₂ (· ++ ·) (List.filterMap_congr fun ⟨P, B, R⟩ _ => ?_)
      (List.filterMap_congr fun ⟨P, B, R⟩ _ => ?_) <;>
    · simp only
      split <;> simp [mapEnds, h0, h1]
  | _ => rfl

/-- Splitting a list commutes with moving the ends that keeps the two new slots. -/
theorem splitList_mapEnds {f : ℕ → ℕ} (h0 : f 0 = 0) (h1 : f 1 = 1) :
    ∀ l : List (CellItem L W CI OI OO), splitList d (l.map (CellItem.mapEnds f)) =
      (splitList d l).map (Prod.map id (List.map (CellItem.mapEnds f)))
  | [] => rfl
  | x :: l => by
    have hd : (x.mapEnds f).degree d = x.degree d := by cases x <;> rfl
    simp [splitList, splitTerms_mapEnds d h0 h1, splitList_mapEnds h0 h1 l, hd, Function.comp_def]

end ChainFactorization
