/-
The positions of a concatenation of lists.
-/
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.Basic

/-!
# Positions in a concatenation of lists

A position of the concatenation `L.flatten` of a list of lists is a list of `L` together with a
position in it.

## Main definitions

* `Fin.sigmaSuccEquiv`: a disjoint union over `Fin (n + 1)` is its first term and the rest.
* `List.sigmaFlattenEquiv`: the bijection from the pairs of an index `i` of `L` and a position
  of `L.get i` to the positions of `L.flatten`, the lists being read in order;
  `List.getElem_sigmaFlattenEquiv` says that it keeps the entries.
-/

universe u

/-- A disjoint union over `Fin (n + 1)` is the term of index `0` together with the disjoint
union of the terms of the indices `i.succ`. -/
def Fin.sigmaSuccEquiv {n : ℕ} (f : Fin (n + 1) → Type u) :
    (Σ i, f i) ≃ f 0 ⊕ Σ i : Fin n, f i.succ where
  toFun x := Fin.cases (motive := fun i => f i → f 0 ⊕ Σ i : Fin n, f i.succ)
    Sum.inl (fun i y => Sum.inr ⟨i, y⟩) x.1 x.2
  invFun := Sum.elim (fun y => ⟨0, y⟩) (fun y => ⟨y.1.succ, y.2⟩)
  left_inv := by
    rintro ⟨i, y⟩
    induction i using Fin.cases <;> rfl
  right_inv := by
    rintro (y | ⟨i, y⟩) <;> rfl

namespace List

variable {α : Type*}

/-- The positions of the concatenation of the lists of `L`: the pair of an index `i` of `L` and
a position `j` of the list `L.get i` is sent to the position of the `j`-th entry of that list in
`L.flatten`. -/
def sigmaFlattenEquiv : (L : List (List α)) →
    (Σ i : Fin L.length, Fin (L.get i).length) ≃ Fin L.flatten.length
  | [] => ⟨fun x => x.1.elim0, fun p => p.elim0, fun x => x.1.elim0, fun p => p.elim0⟩
  | l :: L =>
    (Fin.sigmaSuccEquiv fun i : Fin (L.length + 1) => Fin ((l :: L).get i).length).trans
      ((Equiv.sumCongr (Equiv.refl (Fin l.length)) (sigmaFlattenEquiv L)).trans
        (finSumFinEquiv.trans (finCongr (by simp))))

/-- The bijection `List.sigmaFlattenEquiv` keeps the entries: the entry of `L.flatten` at the
position of the pair `(i, j)` is the `j`-th entry of the `i`-th list of `L`. -/
theorem getElem_sigmaFlattenEquiv (L : List (List α)) (i : Fin L.length)
    (j : Fin (L.get i).length) :
    L.flatten[sigmaFlattenEquiv L ⟨i, j⟩] = (L.get i)[j] := by
  induction L with
  | nil => exact i.elim0
  | cons l L ih =>
    induction i using Fin.cases with
    | zero =>
      have h : (sigmaFlattenEquiv (l :: L) ⟨0, j⟩ : ℕ) = j := rfl
      simp only [Fin.getElem_fin, h, flatten_cons]
      exact getElem_append_left _
    | succ i =>
      have h : (sigmaFlattenEquiv (l :: L) ⟨i.succ, j⟩ : ℕ)
          = l.length + sigmaFlattenEquiv L ⟨i, j⟩ := rfl
      simp only [Fin.getElem_fin, h, flatten_cons]
      rw [getElem_append_right (by omega)]
      simpa using ih i j

end List
