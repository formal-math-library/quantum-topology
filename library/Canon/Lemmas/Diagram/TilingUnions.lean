/-
Known parts of a tiling that are put together.
-/
import Canon.Lemmas.Diagram.TilingSearch
import Canon.Lemmas.Diagram.TilingSizes

/-!
# Unions of known parts of a tiling

In each case of a search some parts of the tiling are known: the codes of their unions tell how many
arcs lead out.  So known parts can be added to each other one after the other, and the tests of
`TilingTests.lean` say whether at most eight arcs lead out each time.

## Main definition

* `RefinedNotions.sizeAt`: the number of crossings in a known part.

## Main results

* `RefinedNotions.IsKnown.of_chain`: known parts that are added one after the other.
* `RefinedNotions.IsKnown.of_gather`: a union of known parts.
-/

open Diagram

namespace RefinedNotions

open TilingSearch

variable {D : PD} {t : D.Crossing → ℕ} {u : List D.Dart} {w : D.Dart → ℕ}
  {V : List (ℕ × List D.Dart)} {Y : Set D.Crossing}

/-- The number of the arcs that lead out of known parts, as their code tells it. -/
theorem IsKnown.code_mod_eq (hk : IsKnown D t u w V) (hV : u.length + 3 * V.length ≤ 126)
    (hY : outer D Y ⊆ seen D t (numbers V)) : code D w Y % 127 = D.numOut Y := by
  rw [hk.isNumbering.code_mod hY]
  refine Nat.mod_eq_of_lt (Nat.lt_succ_of_le (le_trans ?_ hV))
  have h1 : w '' outer D Y ⊆ Set.Iio (u.length + 3 * V.length) := by
    rintro _ ⟨d, hd, rfl⟩
    exact hk.lt d (hY hd)
  have h2 := Set.ncard_le_ncard h1 (Set.finite_Iio _)
  rwa [(hk.isNumbering.injOn hY).ncard_image, ← Finset.coe_range, Set.ncard_coe_finset,
    Finset.card_range] at h2

/-- The number of crossings in the known part at the place `v`. -/
noncomputable def sizeAt (t : D.Crossing → ℕ) (V : List (ℕ × List D.Dart)) (v : ℕ) : ℕ :=
  (t ⁻¹' {(V.getD v (0, [])).1}).ncard

/-- A known part is added to others. -/
theorem IsKnown.code_insert (hk : IsKnown D t u w V) {I : Finset ℕ} (hI : (I : Set ℕ) ⊆ numbers V)
    {v : ℕ × List D.Dart} (hv : v ∈ V) (hvI : v.1 ∉ I) :
    code D w (t ⁻¹' (insert v.1 I : Finset ℕ)) =
      code D w (t ⁻¹' I) ^^^ (weights w v.2).sum := by
  have h1 : v.1 ∈ numbers V := List.mem_cons_of_mem _ (List.mem_map_of_mem hv)
  have h2 := outer_subset_seen (D := D) (t := t) (Set.singleton_subset_iff.2 h1)
  rw [Finset.coe_insert, ← Set.union_singleton, Set.preimage_union, hk.isNumbering.code_union
    (outer_subset_seen hI) h2 (Disjoint.preimage t (Set.disjoint_singleton_right.2 hvI)),
    hk.isNumbering.code_eq_sum h2 (hk.isRim v hv).1.nodup (hk.isRim v hv).1.mem_iff]

/-- **Known parts that are added one after the other.**  If `r` crossings are left when the parts
with the numbers in `I` are put together, then `G r I` holds. -/
theorem IsKnown.of_chain (hk : IsKnown D t u w V) (hV : u.length + 3 * V.length ≤ 126)
    {C : Prop} {G : ℕ → Finset ℕ → Prop} {ok : ℕ → ℕ → Bool} {c R K : ℕ} (hc : c < 15)
    (hs : ∀ v < V.length, 0 < sizeAt t V v ∧ sizeAt t V v ≤ c + 1)
    (hG : ∀ r (I : Finset ℕ), I.card < K → G r I → ∀ i ∈ V.map Prod.fst, i ∉ I →
      D.numOut (t ⁻¹' (insert i I : Finset ℕ)) ≤ 8 → ok r (t ⁻¹' {i}).ncard = true →
        (r ≤ (t ⁻¹' {i}).ncard → C) ∧
          ((t ⁻¹' {i}).ncard < r → G (r - (t ⁻¹' {i}).ncard) (insert i I)))
    {g : ℕ → ℕ → Bool} (hg : ∀ E x, IsSizes V.length R (sizeAt t V) E x → g E x = true → C)
    {n m r q E x : ℕ} {I : Finset ℕ} (hI : (I : Set ℕ) ⊆ numbers V)
    (hIK : I.card + n ≤ K) (hm : ∀ v (hv : v < V.length), V[v].1 ∈ I ↔ m.testBit v = true)
    (hGI : G r I) (hE : IsSizes V.length R (sizeAt t V) E x)
    (h : chain ok c (V.map fun v => image w v.2) g n (code D w (t ⁻¹' I)) m r q E x = true) :
    C := by
  classical
  induction n generalizing m r q E x I with
  | zero => exact hg E x hE h
  | succ n ih =>
    set p := Nat.land q 31
    set A := code D w (t ⁻¹' (I : Set ℕ)) with hA
    have h0 : ((V.map fun v => image w v.2).drop p).rec false (fun e _ _ =>
      (Nat.beq (Nat.land (Nat.shiftRight m p) 1) 0).rec false
        ((Nat.ble (Nat.mod (Nat.xor A e.1) 127) 8).rec false
          (ask c p E x fun s E x => (ok r s).rec (g E x)
            ((Nat.ble r s).rec (chain ok c (V.map fun v => image w v.2) g n (Nat.xor A e.1)
              (Nat.lor m (Nat.shiftLeft 1 p)) (Nat.sub r s) (Nat.div q 32) E x) true)))) = true := h
    rcases lt_or_ge p V.length with hp | hp
    swap
    · rw [List.drop_eq_nil_of_le (by simpa using hp)] at h0
      exact absurd h0 Bool.false_ne_true
    have h1 : (V.map fun v => image w v.2).drop p =
        image w V[p].2 :: (V.drop (p + 1)).map fun v => image w v.2 := by
      rw [← List.map_drop, List.drop_eq_getElem_cons hp, List.map_cons]
    rw [h1] at h0
    change (Nat.beq (Nat.land (Nat.shiftRight m p) 1) 0).rec false
      ((Nat.ble (Nat.mod (Nat.xor A (image w V[p].2).1) 127) 8).rec false _) = true at h0
    cases h2 : Nat.beq (Nat.land (Nat.shiftRight m p) 1) 0 <;> rw [h2] at h0
    · exact absurd h0 Bool.false_ne_true
    cases h3 : Nat.ble (Nat.mod (Nat.xor A (image w V[p].2).1) 127) 8 <;> rw [h3] at h0
    · exact absurd h0 Bool.false_ne_true
    have hpI : V[p].1 ∉ I := by
      rw [hm p hp, Nat.testBit, Nat.and_comm]
      exact fun h4 => (bne_iff_ne.1 h4) (Nat.eq_of_beq_eq_true h2)
    have hpV : V[p] ∈ V := List.getElem_mem hp
    have hpN : V[p].1 ∈ numbers V := List.mem_cons_of_mem _ (List.mem_map_of_mem hpV)
    have hcode : code D w (t ⁻¹' (insert V[p].1 I : Finset ℕ)) = Nat.xor A (image w V[p].2).1 :=
      hk.code_insert hI hpV hpI
    have hI' : ((insert V[p].1 I : Finset ℕ) : Set ℕ) ⊆ numbers V := by
      rw [Finset.coe_insert]
      exact Set.insert_subset hpN hI
    have h8 : D.numOut (t ⁻¹' (insert V[p].1 I : Finset ℕ)) ≤ 8 := by
      rw [← hk.code_mod_eq hV (outer_subset_seen hI'), hcode]
      exact Nat.le_of_ble_eq_true h3
    obtain ⟨E', x', hE', h4⟩ := hE.of_ask hp (hs p hp).1 (hs p hp).2 hc h0
    have hsz : sizeAt t V p = (t ⁻¹' {V[p].1}).ncard := by
      simp [sizeAt, hp]
    rw [hsz] at h4
    cases h5 : ok r (t ⁻¹' {V[p].1}).ncard <;> rw [h5] at h4
    · exact hg E' x' hE' h4
    obtain ⟨h6, h7⟩ := hG r I (by omega) hGI _ (List.mem_map_of_mem hpV) hpI h8 h5
    cases h9 : Nat.ble r (t ⁻¹' {V[p].1}).ncard <;> rw [h9] at h4
    · refine ih hI' (by rw [Finset.card_insert_of_notMem hpI]; omega) (fun v hv => ?_)
        (h7 (not_le.1 fun h10 => ?_)) hE' (hcode ▸ h4)
      · change _ ↔ (m ||| (1 <<< p)).testBit v = true
        rw [Finset.mem_insert, hm v hv, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
          Bool.or_eq_true, decide_eq_true_iff, or_comm]
        refine or_congr_right ⟨fun h10 => ?_, fun h10 => by subst h10; rfl⟩
        have h11 := (List.nodup_cons.1 hk.nodup).2
        exact ((h11.getElem_inj_iff (i := v) (j := p) (hi := by simpa) (hj := by simpa)).1
          (by simpa using h10)).symm
      · rw [Nat.ble_eq_true_of_le h10] at h9
        cases h9
    · exact h6 (Nat.le_of_ble_eq_true h9)

/-- **A union of known parts.** -/
theorem IsKnown.of_gather (hk : IsKnown D t u w V) {f : ℕ → List ℕ → Bool} {C : Prop}
    (hf : ∀ (I : Finset ℕ) l, (∀ i ∈ I, i ∈ V.map Prod.fst) → (∀ v ∈ l, v < V.length) →
      I.card = l.length → (l.map (sizeAt t V)).sum = (t ⁻¹' I).ncard →
        f (code D w (t ⁻¹' I)) l = true → C) {V₁ V₂ : List (ℕ × List D.Dart)} (hV : V = V₁ ++ V₂)
    {q : ℕ} {I : Finset ℕ} {l : List ℕ} (hI : ∀ i ∈ I, i ∈ V₁.map Prod.fst)
    (hl : ∀ v ∈ l, v < V.length) (hc : I.card = l.length)
    (hs : (l.map (sizeAt t V)).sum = (t ⁻¹' I).ncard)
    (h : gather f (V₂.map fun v => image w v.2) V₁.length q (code D w (t ⁻¹' I)) l = true) : C := by
  classical
  induction V₂ generalizing V₁ q I l with
  | nil => exact hf I l (by simpa [hV] using hI) hl hc hs h
  | cons v V₂ ih =>
    have h0 : (Nat.beq (Nat.land q 1) 0).rec
        (gather f (V₂.map fun v => image w v.2) (V₁.length + 1) (q / 2)
          (code D w (t ⁻¹' I) ^^^ (image w v.2).1) (V₁.length :: l))
        (gather f (V₂.map fun v => image w v.2) (V₁.length + 1) (q / 2) (code D w (t ⁻¹' I)) l) =
          true := h
    have h1 : (V₁ ++ [v]).length = V₁.length + 1 := by simp
    have h2 : V = (V₁ ++ [v]) ++ V₂ := by simp [hV]
    cases h3 : Nat.beq (Nat.land q 1) 0 <;> rw [h3] at h0
    · have hv : v ∈ V := by simp [hV]
      have hnd := (List.nodup_cons.1 hk.nodup).2
      rw [hV, List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons,
        List.mem_append, not_or] at hnd
      have hvI : v.1 ∉ I := fun h4 => hnd.1.1 (hI _ h4)
      have hIN : (I : Set ℕ) ⊆ numbers V := fun i hi => List.mem_cons_of_mem _ (by
        rw [hV, List.map_append]
        exact List.mem_append_left _ (hI i hi))
      have hsz : sizeAt t V V₁.length = (t ⁻¹' {v.1}).ncard := by simp [sizeAt, hV]
      refine ih h2 (I := insert v.1 I) (l := V₁.length :: l) (fun i hi => ?_) (fun j hj => ?_)
        (by rw [Finset.card_insert_of_notMem hvI, hc, List.length_cons]) ?_ (by
          rw [h1, hk.code_insert hIN hv hvI]
          exact h0)
      · rw [List.map_append, List.mem_append]
        exact (Finset.mem_insert.1 hi).symm.imp (hI i) fun h4 => by simp [h4]
      · rcases List.mem_cons.1 hj with rfl | hj
        · simp [hV]
        · exact hl j hj
      · rw [List.map_cons, List.sum_cons, hs, hsz, Finset.coe_insert, ← Set.singleton_union,
          Set.preimage_union, Set.ncard_union_eq (Disjoint.preimage t
            (Set.disjoint_singleton_left.2 hvI))]
    · refine ih h2 (fun i hi => ?_) hl hc hs (by
        rw [h1]
        exact h0)
      rw [List.map_append]
      exact List.mem_append_left _ (hI i hi)

end RefinedNotions
