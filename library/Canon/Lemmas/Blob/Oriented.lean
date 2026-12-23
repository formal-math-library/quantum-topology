import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.LinearCombination

/-! # Oriented chains on finite subsets

Chains on the finite subsets of a linearly ordered type with coefficients in a module: the
boundary deletes one element with the alternating sign, and `insertVertex v` adjoins `v` with the
sign of its place. The two maps satisfy the cone identity `∂ (v * z) + v * ∂ z = z`, the empty
set included, so these chains model augmented simplicial chains of a simplex.
-/

namespace BlobComplex

open Finsupp

variable {k O M N : Type*} [CommRing k] [LinearOrder O] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N]

/-- The sign of the place of `v` in the ordered finite set `W`. -/
def placeSign (k : Type*) [CommRing k] (W : Finset O) (v : O) : k :=
  (-1) ^ (W.filter (· < v)).card

/-- The square of the sign of a place is one. -/
theorem placeSign_mul_self (W : Finset O) (v : O) :
    placeSign k W v * placeSign k W v = 1 := by
  simp [placeSign, ← mul_pow]

/-- The sign of the place of `v` ignores `v` itself. -/
theorem placeSign_erase_self (W : Finset O) (v : O) :
    placeSign k (W.erase v) v = placeSign k W v := by
  rw [placeSign, placeSign, Finset.filter_erase, Finset.erase_eq_of_notMem]
  simp

/-- The sign of the place of `v` ignores `v` itself. -/
theorem placeSign_insert_self (W : Finset O) (v : O) :
    placeSign k (insert v W) v = placeSign k W v := by
  rw [placeSign, placeSign, Finset.filter_insert, if_neg (lt_irrefl v)]

/-- Adjoining a smaller element flips the sign of a place. -/
theorem placeSign_insert_of_lt {W : Finset O} {u v : O} (hu : u ∉ W) (h : u < v) :
    placeSign k (insert u W) v = -placeSign k W v := by
  rw [placeSign, placeSign, Finset.filter_insert, if_pos h,
    Finset.card_insert_of_notMem (fun hm ↦ hu (Finset.mem_filter.1 hm).1), pow_succ]
  ring

/-- Adjoining a larger element keeps the sign of a place. -/
theorem placeSign_insert_of_gt {W : Finset O} {u v : O} (h : v < u) :
    placeSign k (insert u W) v = placeSign k W v := by
  rw [placeSign, placeSign, Finset.filter_insert, if_neg h.not_gt]

/-- The signs of adjoining two elements in either order are opposite. -/
theorem placeSign_swap {W : Finset O} {u v : O} (hu : u ∉ W) (hv : v ∉ W) (h : u ≠ v) :
    placeSign k W u * placeSign k (insert u W) v =
      -(placeSign k W v * placeSign k (insert v W) u) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [placeSign_insert_of_lt hu h, placeSign_insert_of_gt h]
    ring
  · rw [placeSign_insert_of_gt h, placeSign_insert_of_lt hv h]
    ring

variable (k O M) in
/-- The boundary of oriented chains: the alternating sum over the deletion of one element. -/
noncomputable def boundary : (Finset O →₀ M) →ₗ[k] (Finset O →₀ M) :=
  Finsupp.lsum k fun W : Finset O ↦ ∑ v ∈ W, placeSign k W v • Finsupp.lsingle (W.erase v)

/-- The boundary of a simplex. -/
theorem boundary_single (W : Finset O) (x : M) :
    boundary k O M (single W x) = ∑ v ∈ W, single (W.erase v) (placeSign k W v • x) := by
  simp [boundary]

variable (k M) in
/-- Adjoining the element `v` with the sign of its place, and zero on sets that contain it. -/
noncomputable def insertVertex (v : O) : (Finset O →₀ M) →ₗ[k] (Finset O →₀ M) :=
  Finsupp.lsum k fun W : Finset O ↦
    if v ∈ W then 0 else placeSign k W v • Finsupp.lsingle (insert v W)

/-- Adjoining an element already present gives zero. -/
theorem insertVertex_single_of_mem {W : Finset O} {v : O} (h : v ∈ W) (x : M) :
    insertVertex k M v (single W x) = 0 := by
  simp [insertVertex, h]

/-- Adjoining a new element. -/
theorem insertVertex_single_of_notMem {W : Finset O} {v : O} (h : v ∉ W) (x : M) :
    insertVertex k M v (single W x) = single (insert v W) (placeSign k W v • x) := by
  simp [insertVertex, h]

/-- Adjoining two elements in either order gives opposite results. -/
theorem insertVertex_anticomm (u v : O) (z : Finset O →₀ M) :
    insertVertex k M u (insertVertex k M v z) = -insertVertex k M v (insertVertex k M u z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, neg_add]
  | single W x =>
    rcases eq_or_ne u v with rfl | huv
    · by_cases hu : u ∈ W
      · simp [insertVertex_single_of_mem hu]
      · simp [insertVertex_single_of_notMem hu,
          insertVertex_single_of_mem (Finset.mem_insert_self u W)]
    by_cases hu : u ∈ W
    · rw [insertVertex_single_of_mem hu, map_zero, neg_zero]
      by_cases hv : v ∈ W
      · simp [insertVertex_single_of_mem hv]
      · rw [insertVertex_single_of_notMem hv,
          insertVertex_single_of_mem (Finset.mem_insert_of_mem hu)]
    by_cases hv : v ∈ W
    · rw [insertVertex_single_of_mem hv, map_zero, insertVertex_single_of_notMem hu,
        insertVertex_single_of_mem (Finset.mem_insert_of_mem hv), neg_zero]
    have hu' : u ∉ insert v W := by simp [huv, hu]
    have hv' : v ∉ insert u W := by simp [Ne.symm huv, hv]
    rw [insertVertex_single_of_notMem hv, insertVertex_single_of_notMem hu',
      insertVertex_single_of_notMem hu, insertVertex_single_of_notMem hv', Finset.insert_comm,
      smul_smul, smul_smul, ← Finsupp.single_neg, ← neg_smul, mul_comm,
      mul_comm (placeSign k (insert u W) v)]
    congr 2
    exact placeSign_swap hv hu (Ne.symm huv)

/-- The cone identity: adjoining `v` contracts the augmented chains. -/
theorem boundary_insertVertex (v : O) (z : Finset O →₀ M) :
    boundary k O M (insertVertex k M v z) + insertVertex k M v (boundary k O M z) = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add]
    rw [add_add_add_comm, hf, hg]
  | single W x =>
    rw [boundary_single, map_sum]
    by_cases hv : v ∈ W
    · rw [insertVertex_single_of_mem hv, map_zero, zero_add, Finset.sum_eq_single v]
      · rw [insertVertex_single_of_notMem (Finset.notMem_erase v W), Finset.insert_erase hv,
          smul_smul, placeSign_erase_self, placeSign_mul_self, one_smul]
      · intro u hu huv
        exact insertVertex_single_of_mem (Finset.mem_erase.2 ⟨Ne.symm huv, hv⟩) _
      · exact fun h ↦ absurd hv h
    · rw [insertVertex_single_of_notMem hv, boundary_single, Finset.sum_insert hv,
        Finset.erase_insert hv, smul_smul, placeSign_insert_self, placeSign_mul_self, one_smul,
        add_assoc, ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
      intro u hu
      have huv : v ≠ u := fun h ↦ hv (h ▸ hu)
      have hv' : v ∉ W.erase u := fun h ↦ hv (Finset.mem_of_mem_erase h)
      rw [insertVertex_single_of_notMem hv', Finset.erase_insert_of_ne huv, smul_smul, smul_smul,
        ← Finsupp.single_add, ← add_smul]
      suffices placeSign k (insert v W) u * placeSign k W v +
          placeSign k (W.erase u) v * placeSign k W u = 0 by
        rw [this, zero_smul, Finsupp.single_zero]
      have hs := placeSign_swap (k := k) (Finset.notMem_erase u W) hv' (Ne.symm huv)
      rw [Finset.insert_erase hu, placeSign_erase_self] at hs
      have h2 : placeSign k (insert v (W.erase u)) u = placeSign k (insert v W) u := by
        rw [← Finset.erase_insert_of_ne huv, placeSign_erase_self]
      rw [h2] at hs
      linear_combination (placeSign k (insert v W) u * placeSign k W u) * hs -
        (placeSign k (insert v W) u * placeSign k W v) * placeSign_mul_self (k := k) W u -
        (placeSign k (W.erase u) v * placeSign k W u) *
          placeSign_mul_self (k := k) (insert v W) u

/-- The boundary of oriented chains squares to zero. -/
theorem boundary_boundary (z : Finset O →₀ M) : boundary k O M (boundary k O M z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, add_zero]
  | single W x =>
    induction W using Finset.induction_on generalizing x with
    | empty => simp [boundary_single]
    | insert v W hv ih =>
      have h : single (insert v W) x =
          insertVertex k M v (single W (placeSign k W v • x)) := by
        rw [insertVertex_single_of_notMem hv, smul_smul, placeSign_mul_self, one_smul]
      have h1 := boundary_insertVertex v (single W (placeSign k W v • x) : Finset O →₀ M) (k := k)
      have h2 := boundary_insertVertex v
        (boundary k O M (single W (placeSign k W v • x))) (k := k)
      rw [ih, map_zero, add_zero] at h2
      rw [h, eq_sub_of_add_eq h1, map_sub, h2, sub_self]

/-- The boundary commutes with change of coefficients along a linear map. -/
theorem boundary_mapRange (f : M →ₗ[k] N) (z : Finset O →₀ M) :
    boundary k O N (mapRange.linearMap f z) = mapRange.linearMap f (boundary k O M z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single W x => simp [boundary_single, map_sum]

/-- A coefficient of a boundary only depends on the sets one larger. -/
theorem boundary_apply (z : Finset O →₀ M) (W : Finset O) :
    boundary k O M z W = z.sum fun V x ↦ ∑ v ∈ V, if V.erase v = W
      then placeSign k V v • x else 0 := by
  classical
  rw [boundary, Finsupp.lsum_apply, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun V _ ↦ ?_
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

end BlobComplex
