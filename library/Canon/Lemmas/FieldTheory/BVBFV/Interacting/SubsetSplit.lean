/-
Sums over subsets of the positions of a list as sums over its divisions.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.CollapseField
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingSign
import Mathlib.Data.Fintype.Powerset

/-!
# Subsets of positions and divisions of a list

A set of positions of a list gives the division into the entries at these positions and the others,
both in their order; the sign of sorting is the sign of the division.

## Main results

* `BVBFV.sum_subsets_eq_splitSum`: the two sums agree.

This file contains lemmas and auxiliary definitions only.
-/

universe u w

noncomputable section

namespace BVBFV

variable {W : GradedSpace.{u}} {R : Type w} [CommRing R]

/-- Degree and position of an entry. -/
abbrev positionItem (l : List W.Point) (a : Fin l.length) : ℤ × ℕ :=
  (W.degree (l.get a).1, a.1)

/-- The value of a set of positions: the sign of moving its entries to the front times the value
on the two sublists. -/
def subsetTerm (Φ : List W.Point → List W.Point → R) (l : List W.Point)
    (A : Finset (Fin l.length)) : R :=
  (((sortingSign ((((List.finRange l.length).filter fun a => a ∈ A) ++
      (List.finRange l.length).filter fun a => a ∉ A).map (positionItem l)) : ℤˣ) : ℤ) : R) *
    Φ (((List.finRange l.length).filter fun a => a ∈ A).map l.get)
      (((List.finRange l.length).filter fun a => a ∉ A).map l.get)

/-- Subsets of `Fin (m + 1)` are subsets of `Fin m` with or without zero. -/
def finsetSuccEquiv (m : ℕ) : Finset (Fin (m + 1)) ≃ Bool × Finset (Fin m) where
  toFun A := (decide (0 ∈ A), Finset.univ.filter fun i => i.succ ∈ A)
  invFun p := Finset.univ.filter fun i =>
    Fin.cases (motive := fun _ => Bool) p.1 (fun j => decide (j ∈ p.2)) i = true
  left_inv A := by
    ext i
    cases i using Fin.cases <;> simp
  right_inv p := by
    refine Prod.ext ?_ (Finset.ext fun i => ?_) <;> simp

/-- **Sums over subsets of positions are sums over divisions.** -/
theorem sum_subsets_eq_splitSum (Φ : List W.Point → List W.Point → R) (l : List W.Point) :
    ∑ A : Finset (Fin l.length), subsetTerm Φ l A = splitSum Φ l := by
  induction l generalizing Φ with
  | nil => simp [subsetTerm, sortingSign, sortingParity]
  | cons x l ih =>
    rw [splitSum_cons, ← ih, ← ih]
    refine (Equiv.sum_comp (finsetSuccEquiv l.length).symm
      (fun A => subsetTerm Φ (x :: l) A)).symm.trans ?_
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun A _ => ?_)
      (Finset.sum_congr rfl fun A _ => ?_)
    all_goals
      set B := (finsetSuccEquiv l.length).symm _
      have hmem : ∀ j : Fin l.length, j.succ ∈ B ↔ j ∈ A := fun j => by
        simp [B, finsetSuccEquiv]
      set I := (List.finRange l.length).filter fun a => a ∈ A
      set O := (List.finRange l.length).filter fun a => a ∉ A
      have hI : ((List.finRange l.length).map Fin.succ).filter (fun a => a ∈ B) =
          I.map Fin.succ := by
        rw [List.filter_map]
        exact congrArg _ (List.filter_congr fun j _ => by simp [hmem])
      have hO : ((List.finRange l.length).map Fin.succ).filter (fun a => a ∉ B) =
          O.map Fin.succ := by
        rw [List.filter_map]
        exact congrArg _ (List.filter_congr fun j _ => by simp [hmem])
      have hkeys : sortingSign (((I ++ O).map Fin.succ).map (positionItem (x :: l))) =
          sortingSign ((I ++ O).map (positionItem l)) := by
        rw [List.map_map]
        exact sortingSign_congr_key (fun j : Fin l.length => W.degree (l.get j).1) (f := fun j =>
          j.1 + 1) (g := fun j => j.1) (I ++ O) fun a _ b _ => by simp
    · have h0 : (0 : Fin (l.length + 1)) ∈ B := by simp [B, finsetSuccEquiv]
      have eI : (List.finRange (x :: l).length).filter (fun a => a ∈ B) = 0 :: I.map Fin.succ := by
        show (List.finRange (l.length + 1)).filter _ = _
        rw [List.finRange_succ, List.filter_cons_of_pos (by simpa using h0), hI]
      have eO : (List.finRange (x :: l).length).filter (fun a => a ∉ B) = O.map Fin.succ := by
        show (List.finRange (l.length + 1)).filter _ = _
        rw [List.finRange_succ, List.filter_cons_of_neg (by simpa using h0), hO]
      rw [subsetTerm, subsetTerm]
      erw [eI, eO]
      refine congrArg₂ (· * ·) ?_ ?_
      · rw [List.cons_append, List.map_cons, sortingSign_cons, crossParity_eq_zero,
          Int.negOnePow_zero, mul_one, ← List.map_append, hkeys]
        intro a ha b _
        obtain rfl := List.mem_singleton.1 ha
        exact Nat.zero_le _
      · simp only [List.map_cons, List.map_map]
        rfl
    · have h0 : (0 : Fin (l.length + 1)) ∉ B := by simp [B, finsetSuccEquiv]
      have eI : (List.finRange (x :: l).length).filter (fun a => a ∈ B) = I.map Fin.succ := by
        show (List.finRange (l.length + 1)).filter _ = _
        rw [List.finRange_succ, List.filter_cons_of_neg (by simpa using h0), hI]
      have eO : (List.finRange (x :: l).length).filter (fun a => a ∉ B) =
          0 :: O.map Fin.succ := by
        show (List.finRange (l.length + 1)).filter _ = _
        rw [List.finRange_succ, List.filter_cons_of_pos (by simpa using h0), hO]
      rw [subsetTerm, subsetTerm]
      erw [eI, eO]
      rw [List.map_append, List.map_cons,
        sortingSign_move_front _ _ _ (by
          intro y hy
          simp only [List.map_map, List.mem_map, Function.comp_apply] at hy
          obtain ⟨j, -, rfl⟩ := hy
          simp),
        List.cons_append, sortingSign_cons, crossParity_eq_zero, Int.negOnePow_zero, mul_one,
        ← List.map_append, ← List.map_append, hkeys]
      · have hdeg : degreeTotal ((I.map Fin.succ).map (positionItem (x :: l))) =
            W.listDegree (I.map l.get) := by
          simp [degreeTotal, GradedSpace.listDegree, positionItem, Function.comp_def]
        rw [hdeg, Units.val_mul, Int.cast_mul, mul_left_comm, mul_assoc]
        simp only [List.map_cons, List.map_map]
        rfl
      · intro a ha b _
        obtain rfl := List.mem_singleton.1 ha
        exact Nat.zero_le _

end BVBFV
