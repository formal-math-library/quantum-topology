/-
The strands under the word which interleaves two rows of arcs.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.BlockPass
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.CrossedBlocks
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.Shuffle
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.PlaceStrands

/-!
# The strands of two interleaved rows

In the pairs of the interleaved rows the first row is outside: it is the first member on first
legs and the second on second legs.  Each crossing of the word, run forwards or backwards, joins
the two rows, so with one row forgotten the word only renumbers the strands.

## Main definitions

* `FiniteTypeFoundations.mixCopies`: two lists interleaved by the word.

## Main results

* `FiniteTypeFoundations.crossingsMeet_shuffleWord`: each crossing joins both rows.
* `FiniteTypeFoundations.toPerm_inv_shuffle`: the strand at each place of the pairs.
* `FiniteTypeFoundations.CylinderLie.forget_sortedPairs`: one row forgotten after sorting.
-/

open Braid Braid.BraidGroup
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

variable {β : Type*}

/-- Two lists pair by pair, the pair of the second inside that of the first. -/
def mixCopies : List β → List β → List β
  | a :: a' :: A, b :: b' :: B => a :: b :: b' :: a' :: mixCopies A B
  | _, _ => []

theorem length_mixCopies : ∀ (m : ℕ) (A B : List β), A.length = 2 * m → B.length = 2 * m →
    (mixCopies A B).length = 4 * m
  | 0, A, B, hA, hB => by
    obtain rfl := List.eq_nil_of_length_eq_zero hA
    rfl
  | m + 1, a :: a' :: A, b :: b' :: B, hA, hB => by
    simp only [mixCopies, List.length_cons] at hA hB ⊢
    rw [length_mixCopies m A B (by omega) (by omega)]
    omega

/-- The entry at each place of two interleaved lists. -/
theorem getElem?_mixCopies : ∀ (m : ℕ) (A B : List β), A.length = 2 * m → B.length = 2 * m →
    ∀ o, (mixCopies A B)[o]? = if o % 2 = o / 2 % 2 then A[o / 2]? else B[o / 2]?
  | 0, A, B, hA, hB, o => by
    obtain rfl := List.eq_nil_of_length_eq_zero hA
    obtain rfl := List.eq_nil_of_length_eq_zero hB
    simp [mixCopies]
  | m + 1, a :: a' :: A, b :: b' :: B, hA, hB, o => by
    match o with
    | 0 | 1 | 2 | 3 => simp [mixCopies]
    | o + 4 =>
      have h := getElem?_mixCopies m A B (by simp at hA; omega) (by simp at hB; omega) o
      simp only [show (o + 4) / 2 = o / 2 + 1 + 1 by omega, show (o + 4) % 2 = o % 2 by omega,
        show (o / 2 + 1 + 1) % 2 = o / 2 % 2 by omega]
      simpa [mixCopies] using h

/-- **The word interleaves two rows**, and each of its crossings joins both, one of them
marked. -/
theorem crossingsMeet_shuffleWord : ∀ (m : ℕ) (A B R : List Bool), A.length = 2 * m →
    B.length = 2 * m → ((∀ a ∈ A, a = true) ∨ ∀ b ∈ B, b = true) →
      CrossingsMeet (shuffleWord m) (A ++ (B ++ R))
  | 0, _, _, _, _, _, _ => trivial
  | m + 1, a :: a' :: A, b :: b' :: B, R, hA, hB, h => by
    have hA' : A.length = 2 * m := by simp at hA; omega
    have hB' : B.length = 2 * m := by simp at hB; omega
    have h₁ := (crossingsMeet_blockWord false A [b, b'] (B ++ R) (h.imp
      (fun h x hx => h x (by simp [hx]))
      fun h x hx => h x (by simp at hx ⊢; tauto))).1
    obtain ⟨h₂, e₂⟩ := crossingsMeet_blockWord false [a'] [b, b'] (A ++ (B ++ R)) (h.imp
      (fun h x hx => h x (by simp at hx ⊢; tauto)) fun h x hx => h x (by simp at hx ⊢; tauto))
    have h₃ := crossingsMeet_shuffleWord m A B R hA' hB'
      (h.imp (fun h x hx => h x (by simp [hx])) fun h x hx => h x (by simp [hx]))
    have m₁ := crossingsMeet_shiftBy [a, a'] _ _ h₁
    have m₂ := crossingsMeet_shiftBy [a] _ _ h₂
    have m₃ := crossingsMeet_shiftBy [a, b, b', a'] _ _ h₃
    have p₁ : permuteBy (shiftBy [a, a'].length (blockWord false (2 * m) 2))
        ([a, a'] ++ (A ++ ([b, b'] ++ (B ++ R)))) =
          [a] ++ ([a'] ++ ([b, b'] ++ (A ++ (B ++ R)))) := by
      rw [permuteBy_shiftBy, ← hA']
      exact congrArg ([a, a'] ++ ·) (permuteBy_blockWord false A [b, b'] (B ++ R))
    have p₂ : permuteBy (shiftBy [a].length (blockWord false 1 2))
        ([a] ++ ([a'] ++ ([b, b'] ++ (A ++ (B ++ R))))) =
          [a, b, b', a'] ++ (A ++ (B ++ R)) := by
      rw [permuteBy_shiftBy]
      exact congrArg ([a] ++ ·) (permuteBy_blockWord false [a'] [b, b'] (A ++ (B ++ R)))
    rw [hA'] at m₁
    show CrossingsMeet (shiftBy [a, a'].length (blockWord false (2 * m) 2) ++
      shiftBy [a].length (blockWord false 1 2) ++ shiftBy [a, b, b', a'].length (shuffleWord m))
        ([a, a'] ++ (A ++ ([b, b'] ++ (B ++ R))))
    rw [List.append_assoc, crossingsMeet_append, p₁, crossingsMeet_append, p₂]
    exact ⟨m₁, m₂, m₃⟩

/-- The rows as interleaved. -/
theorem permuteBy_shuffleWord : ∀ (m : ℕ) (A B R : List β), A.length = 2 * m →
    B.length = 2 * m → permuteBy (shuffleWord m) (A ++ (B ++ R)) = mixCopies A B ++ R
  | 0, A, B, R, hA, hB => by
    obtain rfl := List.eq_nil_of_length_eq_zero hA
    obtain rfl := List.eq_nil_of_length_eq_zero hB
    rfl
  | m + 1, a :: a' :: A, b :: b' :: B, R, hA, hB => by
    have hA' : A.length = 2 * m := by simp at hA; omega
    show permuteBy (shiftBy [a, a'].length (blockWord false (2 * m) 2) ++
      shiftBy [a].length (blockWord false 1 2) ++ shiftBy [a, b, b', a'].length (shuffleWord m))
        ([a, a'] ++ (A ++ ([b, b'] ++ (B ++ R)))) = _
    have e₁ := permuteBy_blockWord false A [b, b'] (B ++ R)
    rw [hA'] at e₁
    rw [permuteBy_append, permuteBy_append, permuteBy_shiftBy]
    erw [e₁]
    show permuteBy _ (permuteBy _ ([a] ++ ([a'] ++ ([b, b'] ++ (A ++ (B ++ R)))))) = _
    rw [permuteBy_shiftBy]
    erw [permuteBy_blockWord false [a'] [b, b'] (A ++ (B ++ R))]
    show permuteBy _ ([a, b, b', a'] ++ (A ++ (B ++ R))) = _
    rw [permuteBy_shiftBy, permuteBy_shuffleWord m A B R hA' (by simp at hB; omega)]
    rfl

/-- The word stays among the legs of the two rows. -/
theorem lt_of_mem_shuffleWord : ∀ m : ℕ, ∀ c ∈ shuffleWord m, c.1 + 1 < 4 * m
  | 0 => by simp [shuffleWord]
  | m + 1 => fun c hc => by
    simp only [shuffleWord, shiftBy, List.mem_append, List.mem_map] at hc
    rcases hc with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · have := lt_of_mem_blockWord he
      simp only
      omega
    · have := lt_of_mem_blockWord he
      simp only
      omega
    · have := lt_of_mem_shuffleWord m e he
      simp only
      omega

theorem swapAt_swapAt : ∀ (i : ℕ) (L : List β), swapAt i (swapAt i L) = L
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, _ :: _ :: _ => rfl
  | _ + 1, [] => rfl
  | i + 1, a :: L => congrArg (a :: ·) (swapAt_swapAt i L)

/-- Crossings with a marked strand have one also backwards. -/
theorem crossingsMeet_reverse : ∀ (w : List (ℕ × Bool)) (L : List Bool), CrossingsMeet w L →
    CrossingsMeet (w.map fun c => (c.1, !c.2)).reverse (permuteBy w L) ∧
      permuteBy (w.map fun c => (c.1, !c.2)).reverse (permuteBy w L) = L
  | [], _, _ => ⟨trivial, rfl⟩
  | c :: w, L, ⟨hc, hw⟩ => by
    obtain ⟨hm, he⟩ := crossingsMeet_reverse w _ hw
    rw [List.map_cons, List.reverse_cons, crossingsMeet_append, permuteBy_append]
    refine ⟨⟨hm, ?_⟩, ?_⟩
    · show CrossingsMeet _ (permuteBy _ (permuteBy w (swapAt c.1 L)))
      rw [he]
      refine ⟨?_, trivial⟩
      rcases lt_or_ge (c.1 + 1) L.length with h | h
      · simp only [getD_swapAt h, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact hc.symm
      · rwa [swapAt_of_le _ _ h]
    · show permuteBy _ (permuteBy _ (permuteBy w (swapAt c.1 L))) = L
      rw [he]
      exact swapAt_swapAt _ _

theorem positions_invRev {n : ℕ} (v : List (Fin (n - 1) × Bool)) :
    positions (FreeGroup.invRev v) = ((positions v).map fun c => (c.1, !c.2)).reverse := by
  simp [positions, FreeGroup.invRev, List.map_reverse, Function.comp_def]

/-- **The strand of the rows at each place of the pairs.** -/
theorem toPerm_inv_shuffle {n o m : ℕ} {v : List (Fin (n - 1) × Bool)}
    (hv : positions v = shiftBy o (shuffleWord m)) (h : o + 4 * m ≤ n) (j : Fin n) :
    (toPerm n (BraidGroup.mk n (FreeGroup.mk (FreeGroup.invRev v))) j).val =
      if j.val < o ∨ o + 4 * m ≤ j.val then j.val
      else o + (if (j.val - o) % 2 = (j.val - o) / 2 % 2 then 0 else 2 * m) +
        (j.val - o) / 2 := by
  rw [← FreeGroup.inv_mk, map_inv, map_inv, Equiv.Perm.inv_def]
  have hrange : List.range n = List.range' 0 o ++ (List.range' o (2 * m) ++
      (List.range' (o + 2 * m) (2 * m) ++ List.range' (o + 4 * m) (n - (o + 4 * m)))) := by
    rw [List.range_eq_range', show o + 4 * m = o + 2 * m + 2 * m by omega,
      List.range'_append_1, List.range'_append_1]
    nth_rewrite 2 [show o = 0 + o by omega]
    rw [List.range'_append_1]
    congr 1
    omega
  have k := permuteBy_positions_ofFn v fun i : Fin n => i.val
  rw [List.ofFn_eq_map, List.map_coe_finRange_eq_range, hv, hrange] at k
  rw [show shiftBy o (shuffleWord m) = shiftBy (List.range' 0 o).length (shuffleWord m) by
    rw [List.length_range'], permuteBy_shiftBy,
    permuteBy_shuffleWord m _ _ _ List.length_range' List.length_range'] at k
  have hj := congrArg (fun l : List ℕ => l[j.val]?) k
  simp only [List.getElem?_ofFn, Fin.is_lt, dif_pos, Fin.eta, Function.comp_apply,
    List.getElem?_append, List.length_range',
    length_mixCopies m _ _ List.length_range' List.length_range',
    getElem?_mixCopies m _ _ List.length_range' List.length_range'] at hj
  repeat' split_ifs at hj with _
  all_goals rw [List.getElem?_range' (by omega)] at hj
  all_goals simp only [Option.some.injEq, one_mul] at hj
  all_goals split_ifs <;> omega

namespace CylinderLie

open Braid.PureBraidGroup

variable {g m : ℕ}

/-- **One family forgotten from doubled and sorted legs** leaves the braid on the other. -/
theorem forget_sortedPairs (ψ : ↥(PureBraidGroup (2 * (g + m + g))) →*
      ↥(PureBraidGroup (2 * (g + (m + m) + g))))
    (z : ↥(PureBraidGroup (2 * (g + (m + m) + g))))
    (hψ : ∀ (σ : ℕ → Bool) (W : Finset (Fin (2 * (g + (m + m) + g)))),
      (∀ p, p ∈ W ↔ 2 * g ≤ p.val ∧ p.val < 2 * g + 2 * (2 * m) ∧
        (p.val - 2 * g) % 2 = (σ ((p.val - 2 * g) / 2)).toNat) →
      ∀ r : ↥(PureBraidGroup (2 * (g + (m + m) + g))) →*
        ↥(PureBraidGroup (2 * (g + (m + m) + g))),
      (∀ a b (x : ↥(PureBraidGroup _)), (x : BraidGroup _) = A a b →
        r x = if a ∈ W ∨ b ∈ W then 1 else x) →
      ∀ e : Fin (2 * (g + m + g)) → Fin (2 * (g + (m + m) + g)),
      (∀ s, (e s).val = if s.val < 2 * g then s.val else if s.val < 2 * g + 2 * m then
        2 * g + 2 * (s.val - 2 * g) + (!σ (s.val - 2 * g)).toNat else s.val + 2 * m) →
      ∀ φ : ↥(PureBraidGroup (2 * (g + m + g))) →* ↥(PureBraidGroup (2 * (g + (m + m) + g))),
      (∀ s t (x : ↥(PureBraidGroup _)), (x : BraidGroup _) = A s t →
        (φ x : BraidGroup _) = A (e s) (e t)) →
      ∀ y, r (ψ y) = φ y)
    (hz : ∀ (W : Finset (Fin (2 * (g + (m + m) + g))))
      (r : ↥(PureBraidGroup (2 * (g + (m + m) + g))) →*
        ↥(PureBraidGroup (2 * (g + (m + m) + g)))),
      (∀ a b (x : ↥(PureBraidGroup _)), (x : BraidGroup _) = A a b →
        r x = if a ∈ W ∨ b ∈ W then 1 else x) →
      (∀ p q : Fin _, 2 * g ≤ p.val → p.val < 2 * g + 4 * m → (p.val - 2 * g) % 2 = 0 →
        q.val = p.val + 1 → p ∈ W ∨ q ∈ W) → r z = 1)
    {v : List (Fin (2 * (g + (m + m) + g) - 1) × Bool)}
    (hv : positions v = shiftBy (2 * g) (shuffleWord m)) (c : Bool)
    (W : Finset (Fin (2 * (g + (m + m) + g))))
    (hW : ∀ p, p ∈ W ↔ 2 * g + c.toNat * (2 * m) ≤ p.val ∧
      p.val < 2 * g + c.toNat * (2 * m) + 2 * m)
    (r : ↥(PureBraidGroup (2 * (g + (m + m) + g))) →*
      ↥(PureBraidGroup (2 * (g + (m + m) + g))))
    (hr : ∀ a b (x : ↥(PureBraidGroup _)), (x : BraidGroup _) = A a b →
      r x = if a ∈ W ∨ b ∈ W then 1 else x)
    (e : Fin (2 * (g + m + g)) → Fin (2 * (g + (m + m) + g)))
    (he : ∀ p, (e p).val = if p.val < 2 * g + c.toNat * (2 * m) then p.val else p.val + 2 * m)
    (φ : ↥(PureBraidGroup (2 * (g + m + g))) →* ↥(PureBraidGroup (2 * (g + (m + m) + g))))
    (hφ : ∀ s t (x : ↥(PureBraidGroup _)), (x : BraidGroup _) = A s t →
      (φ x : BraidGroup _) = A (e s) (e t))
    (y : ↥(PureBraidGroup (2 * (g + m + g)))) :
    r (MulAut.conjNormal (BraidGroup.mk _ (FreeGroup.mk v))⁻¹ (z * ψ y)) = φ y := by
  rw [← map_inv (BraidGroup.mk _), FreeGroup.inv_mk]
  set B := BraidGroup.mk _ (FreeGroup.mk (FreeGroup.invRev v)) with hB
  have hπ := fun j => toPerm_inv_shuffle hv (by omega) j
  rw [← hB] at hπ
  -- the row `c` marked
  have hmeet : CrossingsMeet (positions (FreeGroup.invRev v))
      (List.ofFn fun j => decide (toPerm _ B j ∈ W)) := by
    have hmarks : ∀ k lo, lo + k ≤ 2 * (g + (m + m) + g) →
        ((List.ofFn fun j => decide (j ∈ W)).drop lo).take k =
          (List.range' lo k).map fun i => decide (2 * g + c.toNat * (2 * m) ≤ i ∧
            i < 2 * g + c.toNat * (2 * m) + 2 * m) := fun k lo hlo => by
      refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
      simp [hW]
    set L := List.ofFn fun j : Fin (2 * (g + (m + m) + g)) => decide (j ∈ W) with hL
    have hlen : L.length = 2 * (g + (m + m) + g) := List.length_ofFn
    have hsplit : L.take (2 * g) ++ ((L.drop (2 * g)).take (2 * m) ++
        ((L.drop (2 * g + 2 * m)).take (2 * m) ++ L.drop (2 * g + 2 * m + 2 * m))) = L := by
      rw [show L.drop (2 * g + 2 * m + 2 * m) = (L.drop (2 * g + 2 * m)).drop (2 * m) by
          rw [List.drop_drop], List.take_append_drop,
        show L.drop (2 * g + 2 * m) = (L.drop (2 * g)).drop (2 * m) by rw [List.drop_drop],
        List.take_append_drop, List.take_append_drop]
    have hm : CrossingsMeet (positions v) L := by
      have h := crossingsMeet_shiftBy (L.take (2 * g)) _ _ (crossingsMeet_shuffleWord m
        ((L.drop (2 * g)).take (2 * m)) ((L.drop (2 * g + 2 * m)).take (2 * m))
        (L.drop (2 * g + 2 * m + 2 * m)) (by simp [hlen]; omega) (by simp [hlen]; omega) ?_)
      · rwa [hsplit, List.length_take, hlen, Nat.min_eq_left (by omega), ← hv] at h
      · rw [hmarks _ _ (by omega), hmarks _ _ (by omega)]
        cases c
        · exact Or.inl (by simp; omega)
        · exact Or.inr (by simp; omega)
    have h := (crossingsMeet_reverse _ _ hm).1
    rw [← positions_invRev, hL, permuteBy_positions_ofFn] at h
    have e : toPerm _ B = (toPerm _ (BraidGroup.mk _ (FreeGroup.mk v))).symm := by
      rw [hB, ← FreeGroup.inv_mk, map_inv, map_inv, Equiv.Perm.inv_def]
    rw [e]
    exact h
  let H := r.comp (MulAut.conjNormal (H := PureBraidGroup (2 * (g + (m + m) + g))) B).toMonoidHom
  have hH : ∀ s t, H ⟨A s t, A_mem s t⟩ = r ⟨A (toPerm _ B s) (toPerm _ B t), A_mem _ _⟩ :=
    fun s t => PureBraid.forget_conj hr _ hmeet s t
  let W' : Finset (Fin (2 * (g + (m + m) + g))) := Finset.univ.filter fun p => toPerm _ B p ∈ W
  obtain ⟨r', hr'⟩ := PureBraid.exists_forget W'
  have hHr' : H = H.comp r' := PureBraid.hom_ext fun s t => by
    show H _ = H (r' _)
    rw [hr' s t _ rfl]
    split_ifs with h
    · rw [hH, map_one, hr _ _ _ rfl, if_pos]
      simpa [W'] using h
    · rfl
  -- in each pair of a first leg the first member is of the first row
  let σ : ℕ → Bool := fun k => c ^^ decide (k % 2 = 1)
  have hW' : ∀ p, p ∈ W' ↔ 2 * g ≤ p.val ∧ p.val < 2 * g + 2 * (2 * m) ∧
      (p.val - 2 * g) % 2 = (σ ((p.val - 2 * g) / 2)).toNat := fun p => by
    simp only [W', σ, Finset.mem_filter, Finset.mem_univ, true_and, hW, hπ]
    cases c <;> rcases Nat.mod_two_eq_zero_or_one ((p.val - 2 * g) / 2) with hk | hk <;>
      rcases Nat.mod_two_eq_zero_or_one (p.val - 2 * g) with hp | hp <;>
      simp [hk, hp] <;> split_ifs <;> omega
  let e' : Fin (2 * (g + m + g)) → Fin (2 * (g + (m + m) + g)) := fun s =>
    ⟨if s.val < 2 * g then s.val else if s.val < 2 * g + 2 * m then
      2 * g + 2 * (s.val - 2 * g) + (!σ (s.val - 2 * g)).toNat else s.val + 2 * m, by
      have := s.isLt
      have := (!σ (s.val - 2 * g)).toNat_le
      split_ifs <;> omega⟩
  obtain ⟨φ', -, hφ'⟩ := exists_place e' fun s t h => by
    have := (!σ (s.val - 2 * g)).toNat_le
    have := (!σ (t.val - 2 * g)).toNat_le
    simp only [e', Fin.lt_def] at h ⊢
    split_ifs <;> omega
  have hv' : ∀ p, toPerm _ B (e' p) = e p := fun p => Fin.ext (by
    have := p.isLt
    simp only [hπ, he, e', σ]
    rcases Nat.mod_two_eq_zero_or_one (p.val - 2 * g) with hk | hk <;>
      cases c <;> simp [hk] <;> split_ifs <;> omega)
  have hout : ∀ p, e p ∉ W := fun p => by
    have := p.isLt
    simp only [hW, he]
    cases c <;> simp <;> split_ifs <;> omega
  have h₂ : H.comp φ' = φ := PureBraid.hom_ext fun s t => by
    rw [MonoidHom.comp_apply, show φ' ⟨A s t, A_mem s t⟩ = ⟨_, A_mem (e' s) (e' t)⟩ from
      Subtype.ext (hφ' s t _ rfl), hH, hr _ _ _ rfl,
      if_neg (by simp only [hv']; exact fun h => h.elim (hout s) (hout t))]
    exact Subtype.ext (by simp only [hv']; exact (hφ s t _ rfl).symm)
  show H _ = _
  rw [hHr', MonoidHom.comp_apply, map_mul r', hψ σ W' hW' r' hr' e' (fun _ => rfl) φ' hφ',
    hz W' r' hr' fun p q h₁ h₂ h₃ h₄ => ?_, one_mul, ← MonoidHom.comp_apply, h₂]
  have e : (q.val - 2 * g) / 2 = (p.val - 2 * g) / 2 := by omega
  rw [hW', hW', e]
  cases σ ((p.val - 2 * g) / 2) <;> simp <;> omega

end CylinderLie

end FiniteTypeFoundations

end
