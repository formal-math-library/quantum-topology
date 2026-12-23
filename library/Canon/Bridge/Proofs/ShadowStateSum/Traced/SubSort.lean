import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.TracedSort

/-!
# A sorted row of bundles of some strands traced

Of the `n` places of each entry of a row only some carry strands. The word that sorts the bundles
of these strands is traced along a link when in each step the strands wanted and those passed meet
once each, in the order of the word, and all others keep their points.

## Main definitions

* `Canon.ShadowRow.subRow`: the strands of a row;
* `Canon.ShadowRow.subSortCrossings`: the crossings of the steps.

## Main results

* `Canon.ShadowRow.traced_subSortBundles`.
-/

noncomputable section

namespace Canon.ShadowRow

open SlicedTangle
open ChainMail (passedRow restRow sortedRow sortedRow_step sortedRow_nodup sortedRow_of_length_le
  IsPassed mem_passedRow sortBundles perm_take_append_drop restRow_zero slot)

universe u v

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {β : Type u} {n : ℕ}

/-- The strands of a row of bundles of the strands `S`, from left to right. -/
def subRow (S : β → List (Fin n)) (R : List β) : List (β × Fin n) :=
  R.flatMap fun y => (S y).map fun m => (y, m)

variable {S : β → List (Fin n)}

theorem mem_subRow {R : List β} {a : β × Fin n} : a ∈ subRow S R ↔ a.1 ∈ R ∧ a.2 ∈ S a.1 := by
  obtain ⟨y, i⟩ := a
  simp [subRow]

theorem subRow_append (R R' : List β) : subRow S (R ++ R') = subRow S R ++ subRow S R' := by
  simp [subRow]

theorem map_subRow {γ : Type*} {R : List β} {f : β → List γ} {e : β × Fin n → γ}
    (he : ∀ y, f y = (S y).map fun m => e (y, m)) : (subRow S R).map e = R.flatMap f := by
  simp [subRow, List.map_flatMap, funext he, Function.comp_def]

variable [DecidableEq β]

/-- The crossings of the steps from `k` on, each pair of points by the passed and the wanted
strand, the passed one over. -/
def subSortCrossings (S : β → List (Fin n)) (L L' : List β)
    (up lo : β × Fin n → β × Fin n → E) (k : ℕ) : List (E × E) :=
  (List.range' k (L'.length - k)).flatMap fun j => ((L'.drop j).take 1).flatMap fun x =>
    braidCrossings true (subRow S (passedRow L L' j x)) (subRow S [x]) up lo

variable {L L' : List β} {κ : Type v} {K : Link} {ends : β → List (TangleEnd κ)}
  {e : β × Fin n → TangleEnd κ} {P : ℕ → β × Fin n → E} {up lo : β × Fin n → β × Fin n → E}

/-- The word that sorts a row is traced by the points `P k` of the lines between its steps. -/
theorem traced_subSortBundles (he : ∀ y, ends y = (S y).map fun m => e (y, m)) (hn : L'.Nodup)
    (h : L.Perm L')
    (hsimple : ∀ k ≤ L'.length, ∀ a, a.1 ∈ L → a.2 ∈ S a.1 → K.IsSimplePoint (P k a))
    (hstay : ∀ k, ∀ hk : k < L'.length, ∀ a, a.1 ∈ L → a.2 ∈ S a.1 → ¬IsPassed L L' k a.1 → a.1 ≠ L'[k] →
      P (k + 1) a = P k a)
    (hpassed : ∀ k, ∀ hk : k < L'.length, ∀ a ∈ subRow S (passedRow L L' k L'[k]),
      K.Visits (e a).2 (P k a) ((subRow S [L'[k]]).map (up a)) (P (k + 1) a))
    (hwanted : ∀ k, ∀ hk : k < L'.length, ∀ b ∈ subRow S [L'[k]],
      K.Visits (e b).2 (P k b)
        ((subRow S (passedRow L L' k L'[k])).reverse.map (lo · b)) (P (k + 1) b))
    (hcross : ∀ k, ∀ hk : k < L'.length, ∀ a ∈ subRow S (passedRow L L' k L'[k]),
      ∀ b ∈ subRow S [L'[k]], K.Crosses true (e a).2 (e b).2 (up a b) (lo a b)) :
    Traced K (sortBundles (Coupon := NoCoupon κ) ends L L' h).slices
      ((subRow S L).map (P 0)) ((subRow S L').map (P L'.length))
      (subSortCrossings S L L' up lo 0) := by
  suffices key : ∀ R' k, k ≤ L'.length → L'.drop k = R' → ∀ R, R = restRow L L' k →
      ∀ hR : R.Perm R', Traced K
        ((sortBundles (Coupon := NoCoupon κ) ends R R' hR).slices.map
          (Slice.whisker · ((L'.take k).flatMap ends) []))
        ((subRow S (sortedRow L L' k)).map (P k)) ((subRow S L').map (P L'.length))
        (subSortCrossings S L L' up lo k) by
    simpa using key L' 0 (Nat.zero_le _) rfl L restRow_zero.symm h
  intro R'
  induction R' with
  | nil =>
    intro k hk hd R hR hperm
    obtain rfl : k = L'.length := by
      have := List.drop_eq_nil_iff.1 hd
      omega
    rw [sortBundles, slices_copy, slices_id, List.map_nil, sortedRow_of_length_le h le_rfl,
      subSortCrossings, Nat.sub_self, List.range'_zero, List.flatMap_nil]
    exact .nil _
  | cons x R'' ih =>
    intro k hk hd R hR hperm
    have hk' : k < L'.length := by
      by_contra hlt
      rw [List.drop_eq_nil_of_le (not_lt.1 hlt)] at hd
      simp at hd
    obtain ⟨hx, hd'⟩ : x = L'[k] ∧ L'.drop (k + 1) = R'' := by
      rw [List.drop_eq_getElem_cons hk'] at hd
      exact ⟨(List.cons.inj hd).1.symm, (List.cons.inj hd).2⟩
    subst hx
    subst hR
    obtain ⟨A, B, eR, eR', hA⟩ := sortedRow_step h hn hk'
    have hidx : (restRow L L' k).idxOf L'[k] = A.length := by
      rw [eR, List.idxOf_append_of_notMem hA, List.idxOf_cons_self, Nat.add_zero]
    have hta : (restRow L L' k).take ((restRow L L' k).idxOf L'[k]) = A := by
      rw [hidx, eR, List.take_left]
    have htb : (restRow L L' k).drop ((restRow L L' k).idxOf L'[k] + 1) = B := by
      rw [hidx, eR, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left, List.drop_one, List.tail_cons]
    have hih := ih (k + 1) hk' hd' _
      (show (restRow L L' k).take ((restRow L L' k).idxOf L'[k]) ++
        (restRow L L' k).drop ((restRow L L' k).idxOf L'[k] + 1) = restRow L L' (k + 1) by
          rw [hta, htb, eR'])
      (perm_take_append_drop hperm)
    have hstill : ∀ y, y ∈ L'.take k ∨ y ∈ B → y ∈ L ∧ ¬IsPassed L L' k y ∧ y ≠ L'[k] := by
      intro y hy
      have hd₀ := sortedRow_nodup h hn k
      rw [sortedRow, eR] at hd₀
      have hyL : y ∈ L := by
        rcases hy with hy | hy
        · exact h.mem_iff.2 (List.mem_of_mem_take hy)
        · exact List.mem_of_mem_filter
            (show y ∈ restRow L L' k by rw [eR]; simp [hy])
      have hyA : y ∉ A := fun hyA => by
        rcases hy with hy | hy
        · exact List.disjoint_of_nodup_append hd₀ hy (by simp [hyA])
        · exact List.disjoint_of_nodup_append (List.nodup_append.1 hd₀).2.1 hyA (by simp [hy])
      refine ⟨hyL, fun hp => hyA ?_, fun e => ?_⟩
      · have := (mem_passedRow h hn hk').2 ⟨hyL, hp⟩
        rwa [passedRow, hta] at this
      · subst e
        rcases hy with hy | hy
        · exact List.disjoint_of_nodup_append hd₀ hy (by simp)
        · exact (List.nodup_cons.1 (List.nodup_append.1 (List.nodup_append.1 hd₀).2.1).2.1).1 hy
    have hpass : passedRow L L' k L'[k] = A := hta
    have hAL : ∀ a ∈ (subRow S A : List (β × Fin n)), a.1 ∈ L := fun a ha =>
      ((mem_passedRow h hn hk').1 (hpass.symm ▸ (mem_subRow.1 ha).1)).1
    have hmid : Traced K (SlicedTangle.braidWord true (A.flatMap ends) (ends L'[k]))
        ((subRow S A).map (P k) ++ (subRow S [L'[k]]).map (P k))
        ((subRow S [L'[k]]).map (P (k + 1)) ++ (subRow S A).map (P (k + 1)))
        (braidCrossings true (subRow S A) (subRow S [L'[k]]) up lo) := by
      rw [← map_subRow he, show ends L'[k] = (subRow S [L'[k]]).map e by
        rw [map_subRow he]; simp]
      refine Traced.braidWord true e e (subRow S [L'[k]]) (ps := P k) (qs := P (k + 1))
        (pt := P k) (subRow S A) (qt := P (k + 1)) (fun a ha => hsimple k hk'.le a (hAL a ha) (mem_subRow.1 ha).2)
        (fun b hb => hsimple k hk'.le b (h.mem_iff.2 ?_) (mem_subRow.1 hb).2) (hpass ▸ hpassed k hk')
        (hpass ▸ hwanted k hk') (hpass ▸ hcross k hk')
      rw [mem_subRow, List.mem_singleton] at hb
      rw [hb.1]
      exact List.getElem_mem hk'
    have hstep := hmid.whisker (l := (L'.take k).flatMap ends) (r := B.flatMap ends)
      (Pl := (subRow S (L'.take k)).map (P (k + 1))) (Pr := (subRow S B).map (P (k + 1)))
      (by rw [← map_subRow he, List.length_map, List.length_map])
      (by rw [← map_subRow he, List.length_map, List.length_map])
      (fun p hp => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
        exact hsimple _ hk' a (hstill a.1 (.inl (mem_subRow.1 ha).1)).1 (mem_subRow.1 ha).2)
      (fun p hp => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
        exact hsimple _ hk' a (hstill a.1 (.inr (mem_subRow.1 ha).1)).1 (mem_subRow.1 ha).2)
    have hbot : (subRow S (sortedRow L L' k)).map (P k) =
        (subRow S (L'.take k)).map (P (k + 1)) ++ ((subRow S A).map (P k) ++
          (subRow S [L'[k]]).map (P k) ++ (subRow S B).map (P (k + 1))) := by
      have hB : ∀ R : List β, (∀ y ∈ R, y ∈ L'.take k ∨ y ∈ B) →
          (subRow S R).map (P (k + 1)) = (subRow S R).map (P k) := fun R hR =>
        List.map_congr_left fun a ha => by
          obtain ⟨h₁, h₂, h₃⟩ := hstill a.1 (hR a.1 (mem_subRow.1 ha).1)
          exact hstay k hk' a h₁ (mem_subRow.1 ha).2 h₂ h₃
      rw [hB _ fun y hy => .inl hy, hB _ fun y hy => .inr hy, sortedRow, eR,
        show A ++ L'[k] :: B = A ++ [L'[k]] ++ B by simp]
      simp only [subRow_append, List.map_append, List.append_assoc]
    have htop : (subRow S (sortedRow L L' (k + 1))).map (P (k + 1)) =
        (subRow S (L'.take k)).map (P (k + 1)) ++ ((subRow S [L'[k]]).map (P (k + 1)) ++
          (subRow S A).map (P (k + 1)) ++ (subRow S B).map (P (k + 1))) := by
      rw [sortedRow, eR', List.take_succ_eq_append_getElem hk']
      simp only [subRow_append, List.map_append, List.append_assoc]
    rw [← hbot, ← htop] at hstep
    have hX : subSortCrossings S L L' up lo k =
        braidCrossings true (subRow S A) (subRow S [L'[k]]) up lo ++
          subSortCrossings S L L' up lo (k + 1) := by
      rw [subSortCrossings, subSortCrossings, show L'.length - k = L'.length - (k + 1) + 1 by omega,
        List.range'_succ, List.flatMap_cons]
      congr 1
      rw [List.drop_eq_getElem_cons hk', List.take_succ_cons, List.take_zero,
        List.flatMap_singleton, hpass]
    rw [hX]
    convert hstep.append hih using 1
    simp only [sortBundles, slices_comp, slices_copy, slices_whiskerRight, slices_whiskerLeft,
      List.map_append, List.map_map, List.take_succ_eq_append_getElem hk', List.flatMap_append,
      List.flatMap_singleton, Function.comp_def, Slice.whisker_whisker,
      List.append_nil, hta, htb]

end Canon.ShadowRow

end
