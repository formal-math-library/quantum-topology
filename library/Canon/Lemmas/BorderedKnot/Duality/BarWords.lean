/-
The bar differential of a slice algebra at the two ends of a list.
-/
import Canon.Lemmas.BorderedKnot.Duality.Graded
import Canon.Lemmas.BorderedKnot.Duality.KoszulCells

/-!
# The bar differential of a slice algebra

The bar differential is known from the first entry of a list and from the last one.  It squares to
zero, keeps the weights at every point and lowers the degree by one.  At the lists with a given
last entry it is the differential of their beginnings and two corrections, one by derivatives and
one by products with the last entry.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Duality.spread_barD_barD`: the bar differential squares to zero.
* `BorderedKnot.Duality.spread_barD_append`: its coefficients at lists with a given last entry.
* `BorderedKnot.Duality.gradings_of_mem_barD`: weights and degree.
-/

namespace BorderedKnot

open Finsupp SliceAlgebra Coefficients DAOperations

namespace Coefficients

variable {α : Type*} (mul : α → α → α →₀ ZMod 2) (d : α → α →₀ ZMod 2)

/-- The product of an entry with the first entry of a list. -/
noncomputable def front (a : α) : List α → List α →₀ ZMod 2
  | [] => 0
  | b :: r => mapDomain (· :: r) (mul a b)

/-- The bar differential of a list with a first entry. -/
theorem barD_cons (a : α) (w : List α) : barD mul d (a :: w) =
    mapDomain (· :: w) (d a) + mapDomain (a :: ·) (barD mul d w) + front mul a w := by
  cases w with
  | nil => simp [barD, dList, pList, front]
  | cons b r =>
    simp only [barD, dList, pList, front, mapDomain_add]
    abel

/-- The bar differential of a list with two last entries. -/
theorem barD_append_pair (w : List α) (b a : α) : barD mul d (w ++ [b, a]) =
    mapDomain (· ++ [a]) (barD mul d (w ++ [b])) + mapDomain (w ++ [b, ·]) (d a) +
      mapDomain (w ++ [·]) (mul b a) := by
  induction w with
  | nil =>
    simp [barD, dList, pList, ← mapDomain_comp, Function.comp_def]
  | cons c w ih =>
    rw [List.cons_append, List.cons_append, barD_cons, barD_cons, ih]
    simp only [mapDomain_add, ← mapDomain_comp, Function.comp_def, List.cons_append,
      List.append_assoc]
    cases w with
    | nil =>
      simp only [List.nil_append, front, ← mapDomain_comp, Function.comp_def, List.cons_append]
      abel
    | cons e w =>
      simp only [front, List.cons_append, ← mapDomain_comp, Function.comp_def, List.append_assoc,
        List.nil_append]
      abel

/-- Two independent changes of entries commute. -/
theorem spread_cons_comm (u : α →₀ ZMod 2) (v : List α →₀ ZMod 2) :
    spread (fun c => mapDomain (c :: ·) v) u = spread (fun l => mapDomain (· :: l) u) v := by
  simp only [mapDomain_eq_spread]
  exact spread_comm (fun c l => single (c :: l) 1) u v

end Coefficients

namespace Duality

variable {m k : ℕ} {S : Finset ℕ}

/-- The coefficients of the derivatives of the derivatives vanish. -/
theorem spread_diffCoef_diffCoef (a : PureElement m k S) :
    spread diffCoef (diffCoef a) = 0 := by
  rw [diffCoef, ← toFinsupp_differential, differential_differential, map_zero]

/-- The coefficients obey the Leibniz rule. -/
theorem spread_diffCoef_mulCoef (a b : PureElement m k S) : spread diffCoef (mulCoef a b) =
    spread (fun c => mulCoef c b) (diffCoef a) + spread (mulCoef a) (diffCoef b) := by
  have h := congrArg toFinsupp (differential_mul (basisElem a) (basisElem b))
  rw [toFinsupp_differential, map_add, toFinsupp_mul, toFinsupp_mul, toFinsupp_mul] at h
  simpa [diffCoef] using h

/-- The coefficients are associative. -/
theorem spread_mulCoef_mulCoef (a b c : PureElement m k S) :
    spread (fun e => mulCoef e c) (mulCoef a b) = spread (mulCoef a) (mulCoef b c) := by
  have h := congrArg toFinsupp (mul_assoc (basisElem a) (basisElem b) (basisElem c))
  rw [toFinsupp_mul, toFinsupp_mul, toFinsupp_mul, toFinsupp_mul] at h
  simpa using h

/-- The bar differential squares to zero. -/
theorem spread_barD_barD (w : List (PureElement m k S)) :
    spread (barD mulCoef diffCoef) (barD mulCoef diffCoef w) = 0 := by
  induction w with
  | nil => simp [barD, dList, pList]
  | cons a w ih =>
    rw [barD_cons]
    simp only [map_add, spread_mapDomain, barD_cons, spread_add]
    have h1 : spread (fun c => mapDomain (fun x => x :: w) (diffCoef c)) (diffCoef a) = 0 := by
      rw [← mapDomain_spread, spread_diffCoef_diffCoef, mapDomain_zero]
    have h2 : spread (fun c => mapDomain (fun u => c :: u) (barD mulCoef diffCoef w)) (diffCoef a) =
        spread (fun u => mapDomain (fun c => c :: u) (diffCoef a)) (barD mulCoef diffCoef w) :=
      spread_cons_comm _ _
    have h3 : spread (fun u => mapDomain (fun x => a :: x) (barD mulCoef diffCoef u))
        (barD mulCoef diffCoef w) = 0 := by
      rw [← mapDomain_spread, ih, mapDomain_zero]
    rw [h1, h2, h3]
    cases w with
    | nil => simp [front, barD, dList, pList]
    | cons b r =>
      have e1 : spread (fun c => front mulCoef c (b :: r)) (diffCoef a) =
          mapDomain (· :: r) (spread (fun c => mulCoef c b) (diffCoef a)) := by
        simp [front]
      have e2 : spread (front mulCoef a) (barD mulCoef diffCoef (b :: r)) =
          mapDomain (· :: r) (spread (mulCoef a) (diffCoef b)) +
            spread (fun u => mapDomain (fun x => x :: u) (mulCoef a b))
              (barD mulCoef diffCoef r) + spread (front mulCoef a) (front mulCoef b r) := by
        simp [barD_cons, front]
      have e3 : spread (barD mulCoef diffCoef) (front mulCoef a (b :: r)) =
          mapDomain (· :: r) (spread diffCoef (mulCoef a b)) +
            spread (fun c => mapDomain (fun u => c :: u) (barD mulCoef diffCoef r)) (mulCoef a b) +
              spread (fun c => front mulCoef c r) (mulCoef a b) := by
        simp [barD_cons, front, spread_add]
      have e4 : spread (fun c => front mulCoef c r) (mulCoef a b) =
          spread (front mulCoef a) (front mulCoef b r) := by
        cases r with
        | nil => simp [front]
        | cons c r =>
          simp only [front, spread_mapDomain, ← mapDomain_spread, spread_mulCoef_mulCoef]
      rw [e1, e2, e3, e4, spread_cons_comm, spread_diffCoef_mulCoef, mapDomain_add]
      generalize mapDomain (· :: r) (spread (fun c => mulCoef c b) (diffCoef a)) = A
      generalize mapDomain (· :: r) (spread (mulCoef a) (diffCoef b)) = B
      generalize spread (fun u => mapDomain (fun x => x :: u) (mulCoef a b))
        (barD mulCoef diffCoef r) = C
      generalize spread (front mulCoef a) (front mulCoef b r) = D
      generalize spread (fun u => mapDomain (fun c => c :: u) (diffCoef a))
        (barD mulCoef diffCoef (b :: r)) = E
      abel_nf
      simp [two_smul, ZModModule.add_self]

/-- The bar differential of a combination squares to zero. -/
theorem spread_spread_barD (l : List (PureElement m k S) →₀ ZMod 2) :
    spread (barD mulCoef diffCoef) (spread (barD mulCoef diffCoef) l) = 0 := by
  rw [spread_spread]
  exact spread_eq_zero fun w _ => spread_barD_barD w

/-- The lists that end with an entry, without it. -/
noncomputable def comp (c : PureElement m k S) :
    (List (PureElement m k S) →₀ ZMod 2) →ₗ[ZMod 2] List (PureElement m k S) →₀ ZMod 2 :=
  Finsupp.lcomapDomain (· ++ [c]) (List.append_left_injective [c])

/-- The coefficients of the lists that end with an entry. -/
@[simp]
theorem comp_apply (c : PureElement m k S) (l : List (PureElement m k S) →₀ ZMod 2)
    (w : List (PureElement m k S)) : comp c l w = l (w ++ [c]) :=
  rfl

/-- A list can be cancelled in front of one more entry. -/
theorem injective_append_singleton (v : List (PureElement m k S)) :
    Function.Injective (v ++ [·]) := fun a b h => by simpa using h

/-- The last entries of the lists that begin with a given list. -/
noncomputable def row (v : List (PureElement m k S)) :
    (List (PureElement m k S) →₀ ZMod 2) →ₗ[ZMod 2] SliceAlgebra m k S :=
  toFinsupp.symm.toLinearMap ∘ₗ Finsupp.lcomapDomain (v ++ [·]) (injective_append_singleton v)

/-- The coefficients of the last entries. -/
@[simp]
theorem coeff_row (v : List (PureElement m k S)) (l : List (PureElement m k S) →₀ ZMod 2)
    (a : PureElement m k S) : coeff (row v l) a = l (v ++ [a]) :=
  rfl

open Classical in
/-- The coefficients of the bar differential of a list at lists with a given last entry. -/
theorem barD_append_apply (B : Finset (PureElement m k S)) (w : List (PureElement m k S))
    (hB : ∀ b ∈ w, b ∈ B) (a : PureElement m k S) (v : List (PureElement m k S))
    (c : PureElement m k S) :
    barD mulCoef diffCoef (w ++ [a]) (v ++ [c]) = (if a = c then barD mulCoef diffCoef w v else 0) +
      (if w = v then diffCoef a c else 0) + ∑ b ∈ B, if w = v ++ [b] then mulCoef b a c else 0 := by
  have hd : ∀ (u : List (PureElement m k S)) (f : PureElement m k S →₀ ZMod 2),
      mapDomain (u ++ [·]) f (v ++ [c]) = if u = v then f c else 0 := fun u f => by
    split_ifs with h
    · subst h
      exact mapDomain_apply (injective_append_singleton u) f c
    · exact mapDomain_of_notMem_range _ _ fun ⟨x, hx⟩ => h (List.append_inj_left' hx rfl)
  rcases List.eq_nil_or_concat w with rfl | ⟨w, b, rfl⟩
  · rw [List.nil_append, barD_cons]
    have hz : barD mulCoef diffCoef ([] : List (PureElement m k S)) = 0 := by
      simp [barD, dList, pList]
    have := hd [] (diffCoef a)
    simp only [List.nil_append] at this
    simp [hz, front, this]
  · rw [List.concat_eq_append] at hB ⊢
    rw [List.append_assoc, List.cons_append, List.nil_append, barD_append_pair]
    simp only [Finsupp.add_apply]
    refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
    · split_ifs with h
      · subst h
        exact mapDomain_apply (List.append_left_injective [a]) _ v
      · exact mapDomain_of_notMem_range _ _ fun ⟨x, hx⟩ =>
          h (by simpa using List.append_inj_right' hx rfl)
    · have := hd (w ++ [b]) (diffCoef a)
      simpa using this
    · rw [hd, Finset.sum_eq_single b (fun e _ hne => if_neg fun h => hne ?_)
        (fun h => absurd (hB b (by simp)) h)]
      · simp
      · simpa using (List.append_inj_right' h rfl).symm

open Classical in
/-- The bar differential at the lists with a given last entry. -/
theorem spread_barD_append (B : Finset (PureElement m k S))
    (l : List (PureElement m k S) →₀ ZMod 2) (hB : ∀ u ∈ l.support, ∀ b ∈ u, b ∈ B)
    (v : List (PureElement m k S)) (c : PureElement m k S) :
    spread (barD mulCoef diffCoef) l (v ++ [c]) = spread (barD mulCoef diffCoef) (comp c l) v +
      coeff (differential (row v l)) c +
        ∑ b ∈ B, coeff (basisElem b * row (v ++ [b]) l) c := by
  have key : ∀ u ∈ l.support, spread (barD mulCoef diffCoef) (single u 1) (v ++ [c]) =
      spread (barD mulCoef diffCoef) (comp c (single u 1)) v +
        coeff (differential (row v (single u 1))) c +
          ∑ b ∈ B, coeff (basisElem b * row (v ++ [b]) (single u 1)) c := fun u hu => by
    rcases List.eq_nil_or_concat u with rfl | ⟨w, a, rfl⟩
    · have hc : comp c (single ([] : List (PureElement m k S)) (1 : ZMod 2)) = 0 :=
        Finsupp.ext fun x => by simp
      have hr : ∀ x : List (PureElement m k S),
          row x (single ([] : List (PureElement m k S)) (1 : ZMod 2)) = 0 := fun x =>
        toFinsupp.injective (Finsupp.ext fun e => by rw [← coeff_eq]; simp)
      simp [hc, hr, barD, dList, pList, coeff_eq]
    · rw [List.concat_eq_append] at hu ⊢
      rw [spread_single, barD_append_apply B w (fun b hb => hB _ hu b (by simp [hb]))]
      have hc : comp c (single (w ++ [a]) (1 : ZMod 2)) = if a = c then single w 1 else 0 :=
        Finsupp.ext fun x => by
          rw [comp_apply, Finsupp.single_apply]
          split_ifs with h h' <;> simp_all
      have hr : ∀ x : List (PureElement m k S),
          row x (single (w ++ [a]) (1 : ZMod 2)) = if w = x then basisElem a else 0 := fun x =>
        toFinsupp.injective (Finsupp.ext fun e => by
          rw [← coeff_eq, coeff_row, Finsupp.single_apply]
          split_ifs with h h' <;> simp_all)
      refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) (Finset.sum_congr rfl fun b _ => ?_)
      · rw [hc]
        split_ifs <;> simp
      · rw [hr]
        split_ifs <;> simp [coeff_eq, diffCoef]
      · rw [hr]
        split_ifs <;> simp [coeff_eq, mulCoef, mul_def, mulHom_basisElem]
  have hone : ∀ r : ZMod 2, r ≠ 0 → r = 1 := by decide
  conv_lhs => rw [← Finsupp.sum_single l, Finsupp.sum]
  conv_rhs => rw [← Finsupp.sum_single l, Finsupp.sum]
  simp only [map_sum, Finsupp.finsetSum_apply, coeff_eq, Finset.mul_sum]
  rw [Finset.sum_comm (s := B), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [hone _ (Finsupp.mem_support_iff.1 hu)]
  exact key u hu

/-- The bar differential keeps the weights and lowers the degree by one. -/
theorem gradings_of_mem_barD {w w' : List (PureElement m k S)}
    (h : w' ∈ (barD mulCoef diffCoef w).support) :
    inputWeight w' = inputWeight w ∧ wordDegree w' = wordDegree w - 1 := by
  classical
  rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
  · obtain ⟨p, a, r, j, b, rfl, rfl, hj⟩ := exists_of_mem_dList h
    obtain ⟨-, -, ht⟩ := PureElement.of_deriv_eq_some hj
    obtain ⟨hja, -, -, -, hg⟩ := data_of_deriv hj
    refine ⟨by simp [inputWeight_append, inputWeight, funext_iff, ht], ?_⟩
    have hm : b.maslov = a.maslov - 1 := by
      have := Finset.card_erase_add_one hja
      simp only [PureElement.maslov, ht, hg]
      omega
    simp [wordDegree, hm]
    ring
  · obtain ⟨p, a, b, r, c, rfl, rfl, hc⟩ := exists_of_mem_pList h
    refine ⟨by simp [inputWeight_append, inputWeight, funext_iff, PureElement.totalWeight_mul hc,
      add_assoc],
      ?_⟩
    simp [wordDegree, PureElement.maslov_mul hc]
    ring

end Duality

end BorderedKnot
