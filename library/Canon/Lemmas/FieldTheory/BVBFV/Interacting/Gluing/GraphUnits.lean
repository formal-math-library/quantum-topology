/-
The vertices of two pieces and their seam insertions in the order of the glued action.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Gluing.GraphContraction
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingBlocks
import Mathlib.Data.Fintype.Fin

/-!
# The order of the glued action

After the seam fields are taken out, the actions of two pieces list the bulk vertices, the
insertions on the seam and the boundary vertices of the first piece and then those of the second.
In the action of the glued graph the pairs of seam insertions stand first, then all bulk and then
all boundary vertices.  Every unit moves as a whole: a bulk vertex has degree `n + 1`, a boundary
vertex `n`, the two seam insertions `1` and `n - 1`.

## Main definitions

* `BVBFV.PieceUnit`: the units.
* `BVBFV.pieceUnits`, `BVBFV.pieceUnitKey`: their order in the pieces and in the glued action.

## Main results

* `BVBFV.sortingSign_pieceUnits`: **the sign of the reordering.**
* `BVBFV.itemSign_reorder`: the sign of sorting into the factors follows it.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace BVBFV

open Finset

/-- A bulk vertex, a boundary vertex, or a seam insertion of the first (`false`) or second piece. -/
abbrev PieceUnit (K m s : ℕ) : Type :=
  (Fin K ⊕ Fin m) ⊕ (Bool × Fin s)

variable {K m s k₁ k₂ m₁ m₂ : ℕ}

/-- The units in the order of the two pieces. -/
def pieceUnits (b₁ : Fin k₁ → Fin K) (b₂ : Fin k₂ → Fin K) (c₁ : Fin m₁ → Fin m)
    (c₂ : Fin m₂ → Fin m) : List (PieceUnit K m s) :=
  ((List.finRange k₁).map fun v => Sum.inl (Sum.inl (b₁ v))) ++
    (((List.finRange s).map fun r => Sum.inr (false, r)) ++
      (((List.finRange m₁).map fun b => Sum.inl (Sum.inr (c₁ b))) ++
        (((List.finRange k₂).map fun v => Sum.inl (Sum.inl (b₂ v))) ++
          (((List.finRange s).map fun r => Sum.inr (true, r)) ++
            (List.finRange m₂).map fun b => Sum.inl (Sum.inr (c₂ b))))))

/-- The position of a unit in the glued action. -/
def pieceUnitKey : PieceUnit K m s → ℕ
  | Sum.inr (false, r) => 2 * r.1 + 1
  | Sum.inr (true, r) => 2 * r.1
  | Sum.inl (Sum.inl v) => 2 * s + v.1
  | Sum.inl (Sum.inr b) => 2 * s + K + b.1

/-- The degree of a unit. -/
def pieceUnitDegree (n : ℤ) : PieceUnit K m s → ℤ
  | Sum.inr (false, _) => 1
  | Sum.inr (true, _) => n - 1
  | Sum.inl (Sum.inl _) => n + 1
  | Sum.inl (Sum.inr _) => n

/-- The exchanges of the seam insertions among themselves. -/
theorem crossParity_seamUnits (n : ℤ) (s : ℕ) :
    crossParity ((List.finRange s).map fun r => ((1 : ℤ), 2 * r.1 + 1))
        ((List.finRange s).map fun r => (n - 1, 2 * r.1)) =
      (n - 1) * ((s + 1).choose 2 : ℕ) := by
  have h : ∀ r : Fin s, (((List.finRange s).map fun j => (n - 1, 2 * j.1)).filter fun y =>
      y.2 < 2 * r.1 + 1).map Prod.fst = List.replicate (r.1 + 1) (n - 1) := fun r => by
    rw [List.filter_map, List.map_map, List.eq_replicate_iff]
    refine ⟨?_, fun z hz => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz
      rfl⟩
    rw [List.length_map, ← List.countP_eq_length_filter]
    have : ((List.finRange s).countP fun j => decide (j.1 ≤ r.1)) =
        (univ.filter fun j : Fin s => j ≤ r).card := by
      rw [Finset.card_def, Finset.filter_val, List.countP_eq_length_filter]
      rfl
    refine Eq.trans ?_ ((this.trans (congrArg Finset.card
      (show (univ.filter fun j : Fin s => j ≤ r) = Finset.Iic r by ext; simp))).trans
      (Fin.card_Iic r))
    refine List.countP_congr fun j _ => ?_
    simp
  have hsum : (∑ r : Fin s, ((r.1 : ℕ) + 1) : ℕ) = (s + 1).choose 2 := by
    rw [Fin.sum_univ_eq_sum_range fun i => i + 1]
    clear h
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ' (s + 1) 1]
      simp
      omega
  simp only [crossParity, List.map_map, Function.comp_def, h, List.sum_replicate, one_mul,
    nsmul_eq_mul]
  rw [← Fin.sum_univ_def, ← Finset.sum_mul, ← hsum]
  push_cast
  ring

/-- **The sign of bringing the units of the two pieces into the order of the glued action**:
beside the shuffles of the bulk and of the boundary vertices, the bulk vertices of the second piece
pass the seam insertions of the first. -/
theorem sortingSign_pieceUnits (n : ℤ) (b₁ : Fin k₁ → Fin K) (b₂ : Fin k₂ → Fin K)
    (c₁ : Fin m₁ → Fin m) (c₂ : Fin m₂ → Fin m) :
    sortingSign (keyed (pieceUnitDegree n) pieceUnitKey
        (pieceUnits (s := s) b₁ b₂ c₁ c₂)) =
      ((n + 1) * (k₂ * s) + (n - 1) * ((s + 1).choose 2 : ℕ)).negOnePow *
        (sortingSign (((List.finRange k₁).map b₁ ++ (List.finRange k₂).map b₂).map
            fun v => (n + 1, v.1)) *
          sortingSign (((List.finRange m₁).map c₁ ++ (List.finRange m₂).map c₂).map
            fun b => (n, b.1))) := by
  set B₁ := (List.finRange k₁).map fun v => (n + 1, 2 * s + (b₁ v).1) with hB₁
  set B₂ := (List.finRange k₂).map fun v => (n + 1, 2 * s + (b₂ v).1) with hB₂
  set C₁ := (List.finRange m₁).map fun b => (n, 2 * s + K + (c₁ b).1) with hC₁
  set C₂ := (List.finRange m₂).map fun b => (n, 2 * s + K + (c₂ b).1) with hC₂
  set H := (List.finRange s).map fun r => ((1 : ℤ), 2 * r.1 + 1) with hH
  set G := (List.finRange s).map fun r => (n - 1, 2 * r.1) with hG
  have hlow : ∀ x ∈ H ++ G, x.2 < 2 * s := fun x hx => by
    simp only [hH, hG, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩ <;> simp only <;> omega
  have hmid : ∀ x ∈ B₁ ++ B₂, 2 * s ≤ x.2 ∧ x.2 < 2 * s + K := fun x hx => by
    simp only [hB₁, hB₂, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩ <;> simp
  have hhigh : ∀ x ∈ C₁ ++ C₂, 2 * s + K ≤ x.2 := fun x hx => by
    simp only [hC₁, hC₂, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩ <;> simp
  have hsorted : sortingSign H = 1 ∧ sortingSign G = 1 :=
    ⟨sortingSign_eq_one (List.pairwise_map.2 ((List.pairwise_lt_finRange s).imp fun h => by
      simp only; omega)), sortingSign_eq_one (List.pairwise_map.2
        ((List.pairwise_lt_finRange s).imp fun h => by simp only; omega))⟩
  have shiftB : sortingSign (((List.finRange k₁).map b₁ ++ (List.finRange k₂).map b₂).map
      fun v => (n + 1, v.1)) = sortingSign (B₁ ++ B₂) := by
    rw [hB₁, hB₂]
    have := sortingSign_congr_key (fun _ => n + 1) (f := fun v : Fin K => v.1)
      (g := fun v : Fin K => 2 * s + v.1) ((List.finRange k₁).map b₁ ++ (List.finRange k₂).map b₂)
      fun a _ b _ => by omega
    simpa [keyed, Function.comp_def] using this
  have shiftC : sortingSign (((List.finRange m₁).map c₁ ++ (List.finRange m₂).map c₂).map
      fun b => (n, b.1)) = sortingSign (C₁ ++ C₂) := by
    rw [hC₁, hC₂]
    have := sortingSign_congr_key (fun _ => n) (f := fun v : Fin m => v.1)
      (g := fun v : Fin m => 2 * s + K + v.1)
      ((List.finRange m₁).map c₁ ++ (List.finRange m₂).map c₂) fun a _ b _ => by omega
    simpa [keyed, Function.comp_def] using this
  have hkeyed : keyed (pieceUnitDegree n) pieceUnitKey (pieceUnits (s := s) b₁ b₂ c₁ c₂) =
      B₁ ++ (H ++ (C₁ ++ (B₂ ++ (G ++ C₂)))) := by
    simp [pieceUnits, keyed, pieceUnitKey, pieceUnitDegree, hB₁, hB₂, hC₁, hC₂, hH, hG,
      Function.comp_def]
  have z : ∀ {u v : List (ℤ × ℕ)} (t : ℕ), (∀ x ∈ u, x.2 < t) → (∀ y ∈ v, t ≤ y.2) →
      crossParity u v = 0 ∧ crossParity v u = degreeTotal v * degreeTotal u := fun t hu hv =>
    ⟨crossParity_eq_zero fun x hx y hy => ((hu x hx).trans_le (hv y hy)).le,
      crossParity_eq_mul fun x hx y hy => (hu y hy).trans_le (hv x hx)⟩
  have hHG : crossParity H G = (n - 1) * ((s + 1).choose 2 : ℕ) := crossParity_seamUnits n s
  have d : degreeTotal B₁ = k₁ * (n + 1) ∧ degreeTotal B₂ = k₂ * (n + 1) ∧
      degreeTotal C₁ = m₁ * n ∧ degreeTotal H = s ∧ degreeTotal G = s * (n - 1) := by
    simp [degreeTotal, hB₁, hB₂, hC₁, hH, hG, Function.comp_def]
  rw [hkeyed, shiftB, shiftC]
  simp only [sortingSign_append, crossParity_append_right, hsorted.1, hsorted.2, one_mul,
    Int.negOnePow_add]
  rw [(z (u := H) (v := B₁) (2 * s) (fun x hx => hlow x (List.mem_append_left _ hx))
      fun y hy => (hmid y (List.mem_append_left _ hy)).1).2,
    (z (u := G) (v := B₁) (2 * s) (fun x hx => hlow x (List.mem_append_right _ hx))
      fun y hy => (hmid y (List.mem_append_left _ hy)).1).2,
    (z (u := B₁) (v := C₁) (2 * s + K) (fun x hx => (hmid x (List.mem_append_left _ hx)).2)
      fun y hy => hhigh y (List.mem_append_left _ hy)).1,
    (z (u := B₁) (v := C₂) (2 * s + K) (fun x hx => (hmid x (List.mem_append_left _ hx)).2)
      fun y hy => hhigh y (List.mem_append_right _ hy)).1,
    (z (u := H) (v := C₁) (2 * s) (fun x hx => hlow x (List.mem_append_left _ hx))
      fun y hy => le_trans (by omega) (hhigh y (List.mem_append_left _ hy))).1,
    (z (u := H) (v := B₂) (2 * s) (fun x hx => hlow x (List.mem_append_left _ hx))
      fun y hy => (hmid y (List.mem_append_right _ hy)).1).1,
    hHG,
    (z (u := H) (v := C₂) (2 * s) (fun x hx => hlow x (List.mem_append_left _ hx))
      fun y hy => le_trans (by omega) (hhigh y (List.mem_append_right _ hy))).1,
    (z (u := B₂) (v := C₁) (2 * s + K) (fun x hx => (hmid x (List.mem_append_right _ hx)).2)
      fun y hy => hhigh y (List.mem_append_left _ hy)).2,
    (z (u := G) (v := C₁) (2 * s) (fun x hx => hlow x (List.mem_append_right _ hx))
      fun y hy => le_trans (by omega) (hhigh y (List.mem_append_left _ hy))).2,
    (z (u := G) (v := B₂) (2 * s) (fun x hx => hlow x (List.mem_append_right _ hx))
      fun y hy => (hmid y (List.mem_append_right _ hy)).1).2,
    (z (u := B₂) (v := C₂) (2 * s + K) (fun x hx => (hmid x (List.mem_append_right _ hx)).2)
      fun y hy => hhigh y (List.mem_append_right _ hy)).1,
    (z (u := G) (v := C₂) (2 * s) (fun x hx => hlow x (List.mem_append_right _ hx))
      fun y hy => le_trans (by omega) (hhigh y (List.mem_append_right _ hy))).1,
    d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2]
  obtain ⟨a₁, h₁⟩ := exists_eq_negOnePow (sortingSign B₁)
  obtain ⟨a₂, h₂⟩ := exists_eq_negOnePow (sortingSign B₂)
  obtain ⟨a₃, h₃⟩ := exists_eq_negOnePow (sortingSign C₁)
  obtain ⟨a₄, h₄⟩ := exists_eq_negOnePow (sortingSign C₂)
  simp only [h₁, h₂, h₃, h₄, ← Int.negOnePow_add]
  refine negOnePow_congr_cast ?_
  have hn : ∀ x : ZMod 2, x * x = x := by decide
  push_cast
  ring_nf
  simp [CharTwo.sub_eq_add, pow_two, hn]
  ring_nf
  simp [show (2 : ZMod 2) = 0 from rfl]

/-- **Reordering units**: the sign of sorting into the order of the factors changes by that of
sorting the units by `T`. -/
theorem itemSign_reorder {J U : Type*} [DecidableEq J] (deg : J → ℤ) (udeg : U → ℤ)
    (blk : U → List J) (T : U → ℕ) {L L' : List U} (hL : L.Perm L')
    (hT : L'.Pairwise fun a b => T a < T b) (hdeg : ∀ u ∈ L, Even ((blk u |>.map deg).sum - udeg u))
    (F : List (ItemFactor J)) (hnd : (L.flatMap blk).Nodup)
    (hmem : ∀ z ∈ L.flatMap blk, z ∈ factorsItems F) :
    itemSign deg F (L.flatMap blk) =
      sortingSign (keyed udeg T L) * itemSign deg F (L'.flatMap blk) := by
  have hp : (L.flatMap blk).Perm (L'.flatMap blk) := hL.flatMap_right _
  have hnd' : (L'.flatMap blk).Nodup := hp.nodup_iff.1 hnd
  have hTnd : (L.map T).Nodup :=
    (hL.map T).nodup_iff.2 (List.pairwise_map.2 (hT.imp ne_of_lt))
  set pos := fun z => (L'.flatMap blk).idxOf z
  have hinj : ((L.flatMap blk).map pos).Nodup := hnd.map_on fun x hx y _ e =>
    (List.idxOf_inj (hp.mem_iff.1 hx)).1 e
  have hfac : ((L.flatMap blk).map fun z => (factorsItems F).idxOf z).Nodup :=
    hnd.map_on fun x hx y _ e => (List.idxOf_inj (hmem x hx)).1 e
  have hsort : (L'.flatMap blk).Pairwise fun a b => pos a ≤ pos b := by
    refine List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_
    simp only [pos, hnd'.idxOf_getElem]
    omega
  have e := sortingSign_perm deg (f := fun z => (factorsItems F).idxOf z) (g := pos) hp hfac
    hinj hsort
  rw [itemSign, itemSign, e]
  congr 1
  rw [show keyed deg pos (L.flatMap blk) = L.flatMap fun u => keyed deg pos (blk u) from
    List.map_flatMap]
  obtain ⟨hblk, hdis⟩ := List.pairwise_flatMap.1
    (show (L'.flatMap blk).Pairwise fun a b => pos a < pos b by
      refine List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_
      simp only [pos, hnd'.idxOf_getElem]
      omega)
  rw [sortingSign_flatMap (fun u => keyed deg pos (blk u)) T L hTnd fun a ha b hb hab x hx y hy => ?_]
  · rw [List.prod_eq_one fun z hz => ?_, mul_one]
    · exact sortingSign_congr_degree T L fun u hu => by
        simpa [degreeTotal, keyed, Function.comp_def] using hdeg u hu
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
      exact sortingSign_eq_one (List.pairwise_map.2 ((hblk u (hL.mem_iff.1 hu)).imp fun h => h.le))
  · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
    refine (List.Pairwise.forall_of_forall_of_flip
      (R := fun a b => T a < T b → ∀ x ∈ blk a, ∀ y ∈ blk b, pos x < pos y)
      (fun c _ h => absurd h (lt_irrefl _)) ((hdis.and hT).imp fun h _ => h.1)
      ((hdis.and hT).imp fun h hlt => absurd hlt h.2.not_gt)
      (hL.mem_iff.1 ha) (hL.mem_iff.1 hb) hab) x hx' y hy'

end BVBFV
