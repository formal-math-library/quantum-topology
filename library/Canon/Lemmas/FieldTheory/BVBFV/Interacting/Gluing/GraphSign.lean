/-
Koszul signs for graphs paired along a seam.
-/
import Canon.FieldTheory.BVBFV.SeamPairing
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.DataSign
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingBlocks
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# Signs of two graphs paired along a seam

The sign of a graph depends only on degrees: it is the sign of sorting the items of the action
into the order of the factors, times that of moving the parameters out.  Here the seam fields of a
piece are moved in front, two pieces are joined, and one pair of seam insertions is removed and
its two factors are merged into one of `n` degrees less.

## Main results

* `BVBFV.dataSign_front`, `BVBFV.sortingSign_pairs_front`: seam fields in front.
* `BVBFV.dataSign_product`: two pieces.
* `BVBFV.sortingSign_insert_pair`, `BVBFV.dataSign_merge`: one pair removed.
* `BVBFV.contractionSign_mul_interleavingSign`: with the sign of the contraction along the seam
  the seam fields contribute a sign that does not depend on their form degrees.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace BVBFV

open Finset

/-- Exponents of equal parity give the same sign. -/
theorem negOnePow_congr_cast {a b : ℤ} (h : (a : ZMod 2) = b) : a.negOnePow = b.negOnePow := by
  rw [Int.negOnePow_eq_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) 2 |>.trans
    even_iff_two_dvd.symm]
  simp [h]

/-- Every sign is a power of `-1`. -/
theorem exists_eq_negOnePow (u : ℤˣ) : ∃ a : ℤ, u = a.negOnePow := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- A change of the dimension of the integral. -/
theorem dataSign_add_dim (dim e : ℤ) (ds : List (ℤ × Option (ℤ × ℕ))) :
    dataSign (dim + e) ds = (e * degreeTotal (dataItems ds)).negOnePow * dataSign dim ds := by
  induction ds with
  | nil => simp [dataSign, dataItems, degreeTotal]
  | cons d ds ih =>
    rw [dataSign, dataSign, ih, dataItems_cons, degreeTotal_append, ← mul_assoc, ← mul_assoc,
      ← Int.negOnePow_add, ← Int.negOnePow_add]
    congr 2
    ring

/-- The sign of a concatenation. -/
theorem dataSign_append_eq_sign_mul (dim : ℤ) (as bs : List (ℤ × Option (ℤ × ℕ))) :
    dataSign dim (as ++ bs) =
      ((as.map Prod.fst).sum * degreeTotal (dataItems bs) +
        crossParity (dataItems as) (dataItems bs)).negOnePow *
          (dataSign dim as * dataSign dim bs) := by
  induction as with
  | nil => simp [dataSign, dataItems, crossParity]
  | cons d as ih =>
    simp only [List.cons_append, dataSign, ih, dataItems_cons, dataItems_append,
      degreeTotal_append, crossParity_append_left, crossParity_append_right, List.map_cons,
      List.sum_cons]
    simp only [← mul_assoc, ← Int.negOnePow_add]
    congr 3
    ring

/-- **Two pieces joined**: the parameters are moved through both integrals. -/
theorem dataSign_product (d₁ d₂ : ℤ) (as bs : List (ℤ × Option (ℤ × ℕ))) :
    dataSign (d₁ + d₂) (as ++ bs) =
      ((as.map Prod.fst).sum * degreeTotal (dataItems bs) +
        crossParity (dataItems as) (dataItems bs) + d₂ * degreeTotal (dataItems as) +
          d₁ * degreeTotal (dataItems bs)).negOnePow * (dataSign d₁ as * dataSign d₂ bs) := by
  rw [dataSign_append_eq_sign_mul, dataSign_add_dim d₁ d₂ as, add_comm d₁ d₂, dataSign_add_dim d₂ d₁ bs]
  simp only [Int.negOnePow_add]
  ac_rfl

/-- **The seam fields in front**: their forms pass the parameters behind them and all parameters
of theirs the integral. -/
theorem dataSign_front (dim : ℤ) {k : ℕ} (q t : Fin k → ℤ) (key : Fin k → ℕ) (hkey : StrictMono key)
    (ds : List (ℤ × Option (ℤ × ℕ))) (hds : ∀ r, ∀ p ∈ dataItems ds, key r < p.2) :
    dataSign dim (List.ofFn (fun r => (q r, some (t r, key r))) ++ ds) =
      ((∑ i, ∑ j ∈ univ.filter (fun j => i < j), q i * t j) +
        (∑ i, q i) * degreeTotal (dataItems ds) + dim * ∑ i, t i).negOnePow *
          dataSign dim ds := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : ∀ j : Fin k, key 0 < key j.succ := fun j => hkey (Fin.succ_pos j)
    have hlt : ∀ i : Fin k, (univ.filter fun j => i.succ < j) =
        (univ.filter fun j => i < j).map (Fin.succEmb k) := fun i => by
      ext j
      cases j using Fin.cases <;> simp [(Fin.succ_pos i).not_gt]
    have h0 : (univ.filter fun j : Fin (k + 1) => 0 < j) = univ.map (Fin.succEmb k) := by
      ext j
      cases j using Fin.cases <;> simp
    have hc : crossParity [(t 0, key 0)]
        (dataItems (List.ofFn (fun r : Fin k => (q r.succ, some (t r.succ, key r.succ))) ++ ds)) =
          0 := by
      refine crossParity_eq_zero fun x hx y hy => ?_
      obtain rfl := List.mem_singleton.1 hx
      rw [dataItems_append, List.mem_append] at hy
      rcases hy with hy | hy
      · simp only [dataItems, List.mem_filterMap, List.mem_ofFn] at hy
        obtain ⟨_, ⟨j, rfl⟩, h⟩ := hy
        obtain rfl := Option.some.inj h
        exact (e1 j).le
      · exact (hds 0 y hy).le
    have hT : degreeTotal (dataItems (List.ofFn
        (fun r : Fin k => (q r.succ, some (t r.succ, key r.succ))) ++ ds)) =
          (∑ j : Fin k, t j.succ) + degreeTotal (dataItems ds) := by
      rw [dataItems_append, degreeTotal_append]
      congr 1
      simp [dataItems, degreeTotal, List.filterMap_map, List.ofFn_eq_map, Fin.sum_univ_def,
        Function.comp_def]
    rw [List.ofFn_succ, List.cons_append, dataSign, ih (fun r => q r.succ) (fun r => t r.succ)
      (fun r => key r.succ) (fun a b h => hkey (Fin.succ_lt_succ_iff.2 h)) (fun r => hds r.succ),
      ← mul_assoc, ← Int.negOnePow_add]
    congr 2
    simp only [Option.toList_some, hc, hT]
    simp only [Fin.sum_univ_succ, h0, hlt, Finset.sum_map, Fin.coe_succEmb, degreeTotal,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, add_zero]
    ring

variable {α : Type*} [LinearOrder α]

/-- **Seam pairs in front**: first members with keys before everything come out at the cost of
what they pass. -/
theorem sortingSign_pairs_front (db dh : ℤ) : ∀ (ps : List (α × α)) (B C : List (ℤ × α)),
    ps.Pairwise (fun p p' => p.1 < p'.1) →
    (∀ p ∈ ps, (∀ x ∈ B, p.1 < x.2) ∧ (∀ x ∈ C, p.1 < x.2) ∧ ∀ p' ∈ ps, p.1 < p'.2) →
    sortingSign (B ++ (ps.flatMap fun p => [(db, p.1), (dh, p.2)]) ++ C) =
      (db * (ps.length * degreeTotal B + dh * (ps.length.choose 2))).negOnePow *
        sortingSign (B ++ ps.map (fun p => (dh, p.2)) ++ C)
  | [], B, C, _, _ => by simp
  | p :: ps, B, C, hs, h => by
    rw [List.pairwise_cons] at hs
    obtain ⟨hB, hC, hp⟩ := h p List.mem_cons_self
    have hrest : ∀ x ∈ (ps.flatMap fun p => [(db, p.1), (dh, p.2)]), p.1 < x.2 := by
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      rintro x ⟨p', hp', rfl | rfl⟩
      · exact hs.1 p' hp'
      · exact hp p' (List.mem_cons_of_mem _ hp')
    have hout : sortingSign (B ++ (db, p.1) :: (dh, p.2) :: (ps.flatMap fun p =>
        [(db, p.1), (dh, p.2)]) ++ C) = (db * degreeTotal B).negOnePow *
          sortingSign ((B ++ [(dh, p.2)]) ++ (ps.flatMap fun p => [(db, p.1), (dh, p.2)]) ++ C) := by
      have h1 : crossParity B [(db, p.1)] = degreeTotal B * db := by
        rw [crossParity_eq_mul fun x hx y hy => by
          obtain rfl := List.mem_singleton.1 hy; exact hB x hx]
        simp [degreeTotal]
      have h2 : crossParity [(db, p.1)] ((dh, p.2) ::
          ((ps.flatMap fun p => [(db, p.1), (dh, p.2)]) ++ C)) = 0 :=
        crossParity_eq_zero fun x hx y hy => by
          obtain rfl := List.mem_singleton.1 hx
          simp only [List.mem_cons, List.mem_append] at hy
          rcases hy with rfl | hy | hy
          · exact (hp p List.mem_cons_self).le
          · exact (hrest y hy).le
          · exact (hC y hy).le
      simp only [List.append_assoc, List.cons_append, List.nil_append, sortingSign_append,
        sortingSign_cons (db, p.1), h2, Int.negOnePow_zero, mul_one]
      rw [show ∀ X : List (ℤ × α), crossParity B ((db, p.1) :: X) =
        crossParity B [(db, p.1)] + crossParity B X from
          fun X => crossParity_append_right B [(db, p.1)] X, h1, Int.negOnePow_add, mul_comm db]
      ac_rfl
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, hout,
      sortingSign_pairs_front db dh ps (B ++ [(dh, p.2)]) C hs.2 fun p' hp' => by
        obtain ⟨hB', hC', hp''⟩ := h p' (List.mem_cons_of_mem _ hp')
        refine ⟨fun x hx => ?_, hC', fun r hr => hp'' r (List.mem_cons_of_mem _ hr)⟩
        rcases List.mem_append.1 hx with hx | hx
        · exact hB' x hx
        · obtain rfl := List.mem_singleton.1 hx
          exact hp'' p List.mem_cons_self,
      List.map_cons, ← mul_assoc, ← Int.negOnePow_add]
    congr 1
    · congr 1
      simp only [degreeTotal_append, List.length_cons, Nat.choose_succ_succ', Nat.choose_one_right]
      simp [degreeTotal]
      ring
    · simp

/-- **Removing a pair** of neighbours with consecutive keys. -/
theorem sortingSign_insert_pair (pre post : List (ℤ × α)) {dg dh : ℤ} {a b : α} (hab : a < b)
    (hpre : ∀ x ∈ pre, x.2 < a) (hpost : ∀ y ∈ post, y.2 < a ∨ b < y.2) :
    sortingSign (pre ++ (dg, a) :: (dh, b) :: post) =
      ((dg + dh) * degreeTotal (post.filter fun y => y.2 < a)).negOnePow *
        sortingSign (pre ++ post) := by
  have hb : post.filter (fun y => y.2 < b) = post.filter fun y => y.2 < a :=
    List.filter_congr fun y hy => by
      rcases hpost y hy with h | h
      · simp [h, h.trans hab]
      · simp [h.not_gt, (hab.trans h).not_gt]
  have h1 : crossParity pre [(dg, a), (dh, b)] = 0 := crossParity_eq_zero fun x hx y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact (hpre x hx).le
    · exact ((hpre x hx).trans hab).le
  have h2 : crossParity pre ((dg, a) :: (dh, b) :: post) = crossParity pre post := by
    rw [show (dg, a) :: (dh, b) :: post = [(dg, a), (dh, b)] ++ post from rfl,
      crossParity_append_right, h1, zero_add]
  rw [sortingSign_append, sortingSign_append, h2, sortingSign_cons, sortingSign_cons,
    crossParity_perm_right (List.Perm.refl _)]
  have e1 : crossParity [(dg, a)] ((dh, b) :: post) =
      dg * degreeTotal (post.filter fun y => y.2 < a) := by
    simp [crossParity, degreeTotal, hab.not_gt]
  have e2 : crossParity [(dh, b)] post = dh * degreeTotal (post.filter fun y => y.2 < a) := by
    simp [crossParity, degreeTotal, hb]
  rw [e1, e2, add_mul, Int.negOnePow_add]
  ac_rfl

omit [LinearOrder α] in
/-- **Two factors merged**, at most one of them with a parameter, over an integral of `n`
dimensions more. -/
theorem dataSign_merge (dim n : ℤ) (pre post : List (ℤ × Option (ℤ × ℕ))) (qW qU : ℤ)
    (pW pU : Option (ℤ × ℕ)) (h : pW = none ∨ pU = none) :
    dataSign (dim + n) (pre ++ (qW, pW) :: (qU, pU) :: post) =
      (n * (degreeTotal (dataItems pre) + degreeTotal pW.toList + degreeTotal pU.toList) +
          qW * degreeTotal pU.toList).negOnePow *
        dataSign dim (pre ++ (qW + qU - n, pW.or pU) :: post) := by
  rw [dataSign_add_dim, dataSign_append_eq_sign_mul, dataSign_append_eq_sign_mul]
  simp only [dataSign, dataItems_cons, dataItems_append, degreeTotal_append,
    crossParity_append_right]
  obtain ⟨A, hA⟩ := exists_eq_negOnePow (dataSign dim pre)
  obtain ⟨B, hB⟩ := exists_eq_negOnePow (dataSign dim post)
  simp only [hA, hB, ← Int.negOnePow_add]
  refine negOnePow_congr_cast ?_
  rcases h with rfl | rfl
  · cases pU <;> simp [degreeTotal, crossParity] <;> ring_nf <;> simp [CharTwo.sub_eq_add]
  · cases pW <;> simp [degreeTotal, crossParity] <;> ring_nf <;> simp [CharTwo.sub_eq_add]

/-- The sum over ordered pairs of a sum of both entries. -/
theorem sum_lt_add {R : Type*} [CommRing R] {k : ℕ} (f : Fin k → R) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i < j), (f i + f j) = ((k : R) - 1) * ∑ i, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : ∀ i : Fin k, (univ.filter fun j => i.succ < j) =
        (univ.filter fun j => i < j).map (Fin.succEmb k) := fun i => by
      ext j
      cases j using Fin.cases <;> simp [(Fin.succ_pos i).not_gt]
    have h0 : (univ.filter fun j : Fin (k + 1) => 0 < j) = univ.map (Fin.succEmb k) := by
      ext j
      cases j using Fin.cases <;> simp
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [h0, hlt, Finset.sum_map, Fin.coe_succEmb, ih fun i => f i.succ]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring

/-- The number of ordered pairs. -/
theorem sum_lt_one (k : ℕ) :
    ∑ i : Fin k, ((univ.filter fun j => i < j).card : ℤ) = (k.choose 2 : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : ∀ i : Fin k, (univ.filter fun j => i.succ < j) =
        (univ.filter fun j => i < j).map (Fin.succEmb k) := fun i => by
      ext j
      cases j using Fin.cases <;> simp [(Fin.succ_pos i).not_gt]
    have h0 : (univ.filter fun j : Fin (k + 1) => 0 < j) = univ.map (Fin.succEmb k) := by
      ext j
      cases j using Fin.cases <;> simp
    rw [Fin.sum_univ_succ, h0, Nat.choose_succ_succ', Nat.choose_one_right]
    simp only [hlt, Finset.card_map, ih, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring

/-- **The seam fields of both pieces with the sign of their contraction**: for parameters of total
parity `e` the sign does not depend on the form degrees `q`. -/
theorem contractionSign_mul_interleavingSign (n : ℕ) {k : ℕ} (q : Fin k → Fin (n + 1)) (e : ℤ)
    (d₁ d₂ : ℤ) (he : ((∑ i, ((n : ℤ) - 1 - (q i : ℕ)) : ℤ) : ZMod 2) = e) :
    contractionSign n q e * interleavingSign n q *
        ((((∑ i, ∑ j ∈ univ.filter (fun j => i < j), (q i : ℤ) * ((n : ℤ) - 1 - (q j : ℕ))) +
            (∑ i, (q i : ℤ)) * e + d₁ * e +
          ((∑ i, ∑ j ∈ univ.filter (fun j => i < j),
              ((n : ℤ) - (q i : ℕ)) * ((n : ℤ) - 1 - (q j : ℕ))) +
            (∑ i, ((n : ℤ) - (q i : ℕ))) * e + d₂ * e)).negOnePow : ℤˣ) : ℤ) =
      ((((n + 1) * (k.choose 2 : ℤ) + e * (d₁ + d₂ + k + 1)).negOnePow : ℤˣ) : ℤ) := by
  simp only [contractionSign, interleavingSign, ← Int.cast_mul, ← Units.val_mul,
    ← Int.negOnePow_add]
  congr 2
  refine negOnePow_congr_cast ?_
  set t : Fin k → ZMod 2 := fun i => (n : ZMod 2) + 1 + (q i : ℕ) with ht
  have hsub : ∀ a b : ZMod 2, a - b = a + b := by decide
  have hT : ∑ i, t i = e := by
    rw [← he]; push_cast; exact Finset.sum_congr rfl fun i _ => by simp only [hsub]; rfl
  have hC : ((k.choose 2 : ℕ) : ZMod 2) =
      ∑ i : Fin k, ((univ.filter fun j => i < j).card : ZMod 2) := by
    simpa using (congrArg (fun z : ℤ => (z : ZMod 2)) (sum_lt_one k)).symm
  have hsingle : ∑ i, t i * (1 + ((q i : ℕ) : ZMod 2)) = ((n : ZMod 2) + 1) * ∑ i, t i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ht]
    generalize ((q i : ℕ) : ZMod 2) = a
    generalize (n : ZMod 2) = b
    revert a b
    decide
  have hpair : ∀ i j : Fin k,
      t i * t j + ((n : ZMod 2) + (q i : ℕ)) * (q j : ℕ) + (q i : ℕ) * t j +
          ((n : ZMod 2) + (q i : ℕ)) * t j =
        ((n : ZMod 2) + 1) * (t i + t j) + ((n : ZMod 2) + 1) := fun i j => by
    simp only [ht]
    generalize ((q i : ℕ) : ZMod 2) = a
    generalize ((q j : ℕ) : ZMod 2) = c
    generalize (n : ZMod 2) = b
    revert a b c
    decide
  have hp := Finset.sum_congr rfl fun i (_ : i ∈ (univ : Finset (Fin k))) =>
    Finset.sum_congr rfl fun j (_ : j ∈ univ.filter fun j => i < j) => hpair i j
  have h2 := sum_lt_add t
  have hq : ∑ i, ((n : ZMod 2) + (q i : ℕ)) = k * n + ∑ i, ((q i : ℕ) : ZMod 2) := by
    simp [Finset.sum_add_distrib]
  have hsq : ∀ x : ZMod 2, x * x = x := by decide
  have hdbl : ∀ x : ZMod 2, x + x = 0 := by decide
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hp h2
  simp only [← Finset.sum_mul, hT, ← hC] at hp h2 hsingle
  push_cast
  simp only [hsub]
  simp only [hsub] at h2
  rw [hq]
  simp only [ht, ← Finset.mul_sum] at hp hsingle h2 hT ⊢
  have h20 : (2 : ZMod 2) = 0 := rfl
  linear_combination hsingle + hp + ((n : ZMod 2) + 1) * h2 +
    e * hT + hsq e + hdbl (∑ i, ((q i : ℕ) : ZMod 2)) * e +
      ((e : ZMod 2) + e * k * n + e * n) * h20

end BVBFV
