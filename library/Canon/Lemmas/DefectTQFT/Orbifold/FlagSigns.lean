import Canon.DefectTQFT.Orbifold.DualStratification
import Canon.Lemmas.DefectTQFT.Bord.Map
import Mathlib.Data.List.GetD

/-!
# Signs of listings along flags

The inversions of a concatenation, the listing gained along a flag that grows by one vertex at a
time, and the sign of a determinant with respect to a listing of its columns.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

## Main definitions

* `DefectTQFT.natSign σ l`: the sign of a listing, from those of the increasing listings.
-/

noncomputable section

open Finset

namespace DefectTQFT

/-- The sign of the listing `l` when `σ` gives those of the increasing listings. -/
def natSign (σ : Finset ℕ → ℤˣ) (l : List ℕ) : ℤˣ :=
  σ l.toFinset * (-1) ^ inversions l

variable {V : Type*} [LinearOrder V]

/-- An increasing listing has no inversions. -/
theorem inversions_eq_zero :
    ∀ {l : List V}, l.Pairwise (· ≤ ·) → inversions l = 0
  | [], _ => rfl
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    rw [inversions, inversions_eq_zero h.2, add_zero, List.countP_eq_zero]
    exact fun b hb => by simpa using h.1 b hb

/-- The inversions of a list in `Fin N` are those of the numbers. -/
theorem inversions_map_val {N : ℕ} : ∀ l : List (Fin N), inversions (l.map Fin.val) = inversions l
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, inversions, inversions, inversions_map_val l, List.countP_map]
    simp [Function.comp_def]

/-- The inversions of a concatenation of lists without repetitions. -/
theorem inversions_append : ∀ {w₁ w₂ : List V}, w₁.Nodup → w₂.Nodup →
    inversions (w₁ ++ w₂) = inversions w₁ + inversions w₂ +
      ((w₁.toFinset ×ˢ w₂.toFinset).filter fun p => p.2 < p.1).card
  | [], w₂, _, _ => by simp [inversions]
  | a :: w₁, w₂, h, h₂ => by
    obtain ⟨ha, h₁⟩ := List.nodup_cons.1 h
    rw [List.cons_append, inversions, inversions, inversions_append h₁ h₂, List.countP_append]
    have e : (((a :: w₁).toFinset ×ˢ w₂.toFinset).filter fun p => p.2 < p.1).card =
        w₂.countP (fun b => decide (b < a)) +
          ((w₁.toFinset ×ˢ w₂.toFinset).filter fun p => p.2 < p.1).card := by
      have ha' : a ∉ w₁.toFinset := by simpa using ha
      simp only [List.toFinset_cons, card_filter, sum_product]
      rw [sum_insert ha', ← card_filter]
      congr 1
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (h₂.filter _),
        List.toFinset_filter]
      simp
    omega

/-- The sign of a concatenation through the sorted parts. -/
theorem natSign_append (σ : Finset ℕ → ℤˣ) {w₁ w₂ : List ℕ} (h₁ : w₁.Nodup) (h₂ : w₂.Nodup) :
    natSign σ (w₁ ++ w₂) = (-1) ^ inversions w₁ * (-1) ^ inversions w₂ *
      natSign σ (w₁.toFinset.sort (· ≤ ·) ++ w₂.toFinset.sort (· ≤ ·)) := by
  rw [natSign, natSign, List.toFinset_append, List.toFinset_append, Finset.sort_toFinset,
    Finset.sort_toFinset, inversions_append h₁ h₂,
    inversions_append (Finset.sort_nodup _ _) (Finset.sort_nodup _ _), Finset.sort_toFinset,
    Finset.sort_toFinset, pow_add, pow_add, pow_add, pow_add]
  have z : ∀ s : Finset ℕ, inversions (s.sort (· ≤ ·)) = 0 := fun s =>
    inversions_eq_zero (Finset.pairwise_sort _ _)
  rw [z, z]
  simp only [pow_zero, one_mul, mul_one]
  ac_rfl

/-- The flag listing of a concatenation. -/
theorem flagList_append : ∀ (l l' : List (Finset V)) (t : Finset V),
    flagList t (l ++ l') = flagList t l ++ flagList (l.getLastD t) l'
  | [], _, _ => rfl
  | s :: l, l', t => by
    rw [List.cons_append, flagList, flagList, flagList_append l l' s, List.getLastD_cons,
      List.append_assoc]

/-- Along sets growing by one vertex the listing has one vertex for each set, and each set adds to
the first the part of the listing up to it. -/
theorem flagList_grow : ∀ {l : List (Finset V)} {t : Finset V},
    List.IsChain (fun a b => a ⊆ b ∧ b.card = a.card + 1) (t :: l) →
    ∃ w : List V, flagList t l = w ∧ w.Nodup ∧ w.length = l.length ∧ (∀ x ∈ w, x ∉ t) ∧
      (∀ i, (h : i < l.length) → l[i] = t ∪ (w.take (i + 1)).toFinset) ∧
      l.getLastD t = t ∪ w.toFinset
  | [], t, _ => ⟨[], rfl, List.nodup_nil, rfl, by simp, by simp, by simp⟩
  | s :: l, t, h => by
    obtain ⟨⟨hts, hcard⟩, h'⟩ := List.isChain_cons_cons.1 h
    obtain ⟨w, hw, hnd, hlen, hout, hget, hlast⟩ := flagList_grow h'
    obtain ⟨x, hx⟩ := card_eq_one.1 (show (s \ t).card = 1 by
      rw [card_sdiff_of_subset hts, hcard]; omega)
    have hs : s = t ∪ {x} := by rw [← hx, union_sdiff_of_subset hts]
    have hxs : x ∈ s ∧ x ∉ t := mem_sdiff.1 (hx ▸ mem_singleton_self x)
    refine ⟨x :: w, ?_, List.nodup_cons.2 ⟨fun hm => hout x hm hxs.1, hnd⟩, by simp [hlen],
      ?_, ?_, ?_⟩
    · rw [flagList, hw, hx, sort_singleton]
      rfl
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hxs.2
      · exact fun hyt => hout y hy (hts hyt)
    · rintro (_ | i) hi
      · simpa using hs
      · simp only [List.getElem_cons_succ, List.take_succ_cons, List.toFinset_cons]
        rw [hget i (by simpa using hi), hs, insert_eq, union_assoc]
    · rw [List.getLastD_cons, hlast, List.toFinset_cons, hs, insert_eq, union_assoc]

/-- The inversions of a listing are the pairs of places in the wrong order. -/
theorem inversions_eq_card : ∀ (l : List ℕ),
    inversions l = ((range l.length ×ˢ range l.length).filter
      fun p => p.1 < p.2 ∧ l.getD p.2 0 < l.getD p.1 0).card
  | [] => by simp [inversions]
  | a :: l => by
    rw [inversions, inversions_eq_card l, List.length_cons, card_filter, card_filter, sum_product,
      sum_product, sum_range_succ' (n := l.length)]
    simp only [sum_range_succ', List.getD_cons_succ, List.getD_cons_zero, Nat.add_lt_add_iff_right,
      Nat.not_lt_zero, lt_self_iff_false, false_and, if_false, add_zero, Nat.zero_lt_succ, true_and]
    rw [add_comm]
    congr 1
    induction l with
    | nil => simp
    | cons b l ih =>
      rw [List.countP_cons, List.length_cons, sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [ih]
      simp [add_comm]

/-- A determinant with columns listed by `l` is that in increasing order times the sign of `l`. -/
theorem det_listing {k : ℕ} {s : Finset ℕ} (hs : s.card = k) {l : List ℕ} (hl : l.Nodup)
    (hls : l.toFinset = s) (M : Fin k → ℕ → ℝ) :
    (Matrix.of fun i j : Fin k => M i (l.getD j 0)).det =
      ((((-1 : ℤˣ) ^ inversions l : ℤˣ) : ℤ) : ℝ) *
        (Matrix.of fun i j : Fin k => M i (s.orderEmbOfFin hs j)).det := by
  subst hs
  have hlen : l.length = s.card := hls ▸ (List.toFinset_card_of_nodup hl).symm
  have hinj : Set.InjOn (fun i => l.getD i 0) (range s.card : Set ℕ) := fun a ha b hb h => by
    rw [coe_range, Set.mem_Iio, ← hlen] at ha hb
    simp only [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at h
    exact (hl.getElem_inj_iff).1 h
  have himg : (range s.card).image (fun i => l.getD i 0) = s := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      rw [← hls, List.getD_eq_getElem _ _ (hlen ▸ mem_range.1 hi)]
      exact List.mem_toFinset.2 (List.getElem_mem _)
    · rw [card_image_of_injOn hinj, card_range]
  have key := det_of_relabel hinj (card_range _) (congrArg Finset.card himg) fun v j => M j v
  have e1 : ∀ (i : Fin s.card), (range s.card).orderEmbOfFin (card_range _) i = (i : ℕ) :=
    fun i => (congrFun (orderEmbOfFin_unique (f := fun i : Fin s.card => (i : ℕ)) (card_range _)
      (fun j => mem_range.2 j.isLt) Fin.val_strictMono) i).symm
  have e2 : ∀ i, ((range s.card).image fun i => l.getD i 0).orderEmbOfFin
      (congrArg Finset.card himg) i = s.orderEmbOfFin rfl i := fun i => by
    simp only [himg]
  simp only [e1, e2] at key
  rw [← Matrix.det_transpose, ← Matrix.det_transpose
    (Matrix.of fun i j : Fin s.card => M i (s.orderEmbOfFin rfl j))]
  have hrel : relabelSign (fun i => l.getD i 0) (range s.card) = (-1) ^ inversions l := by
    rw [relabelSign, inversions_eq_card, hlen]
  rw [← hrel]
  exact key

end DefectTQFT

end
