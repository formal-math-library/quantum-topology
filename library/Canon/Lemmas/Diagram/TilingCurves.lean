/-
Closed curves through the known parts of a tiling.
-/
import Canon.Lemmas.Diagram.TilingSearch
import Canon.Lemmas.Diagram.TilingTests

/-!
# Closed curves through known parts of a tiling

A curve in a diagram runs straight on at each crossing.  If it runs through known parts, then it
takes two opposite ends of a part that is a single crossing, or all four ends of any part.  So the
arcs at these ends occur twice.  In a diagram of a knot there is no such curve outside the part `0`.

## Main result

* `RefinedNotions.IsKnown.passes_eq_nil`: no curve runs outside the part `0`.
-/

open Diagram

namespace RefinedNotions

namespace TilingSearch

variable {α β : Type*} {L : List (List α)} {n i q j : ℕ} {a : α}

theorem pass_eq (q : ℕ) (l : List α) :
    pass q l = pass (q % 4) l := by
  have h1 : Nat.land (q % 4) 1 = Nat.land q 1 := by
    change q % 4 &&& 1 = q &&& 1
    rw [Nat.and_one_is_mod, Nat.and_one_is_mod]
    omega
  have h2 : Nat.land (q % 4) 2 = Nat.land q 2 := by
    change q % 4 &&& 2 = q &&& 2
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_and, Nat.testBit_and, show 4 = 2 ^ 2 by norm_num, Nat.testBit_mod_two_pow,
      show 2 = 2 ^ 1 by norm_num, Nat.testBit_two_pow]
    by_cases h : 1 = j
    · simp [← h]
    · simp [h]
  unfold pass
  rw [h1, h2]

theorem pass_map (f : α → β) (q : ℕ) (l : List α) :
    pass q (l.map f) = (pass q l).map f := by
  unfold pass
  cases Nat.beq (Nat.land q 1) 0 <;> cases Nat.beq (Nat.land q 2) 0 <;>
    simp [List.map_take, List.map_drop]

theorem passes_map (f : α → β) (L : List (List α)) (q : ℕ) :
    passes (L.map (List.map f)) q = (passes L q).map f := by
  induction L generalizing q with
  | nil => rfl
  | cons l L ih =>
    change pass q (l.map f) ++ passes (L.map (List.map f)) (q / 4) =
      (pass q l ++ passes L (q / 4)).map f
    rw [ih, pass_map, List.map_append]

theorem pass_sublist (q : ℕ) (l : List α) : (pass q l).Sublist l := by
  have h : ∀ (c : Bool) (l' : List α), (c.rec l' [] : List α).Sublist l' := fun c l' => by
    cases c <;> simp
  have h1 : l = l.take 1 ++ ((l.drop 1).take 1 ++ ((l.drop 2).take 1 ++ l.drop 3)) := by
    match l with
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ => simp
  conv_rhs => rw [h1]
  exact (h _ _).append ((h _ _).append ((h _ _).append (h _ _)))

theorem passes_sublist (L : List (List α)) (q : ℕ) :
    (passes L q).Sublist L.flatten := by
  induction L generalizing q with
  | nil => exact List.Sublist.refl _
  | cons l L ih => exact (pass_sublist _ _).append (ih _)

theorem mem_passes {L : List (List α)} {q : ℕ} {a : α} :
    a ∈ passes L q ↔ ∃ i, ∃ h : i < L.length, a ∈ pass (q / 4 ^ i) L[i] := by
  induction L generalizing q with
  | nil => simp [passes]
  | cons l L ih =>
    change a ∈ pass q l ++ passes L (q / 4) ↔ _
    rw [List.mem_append, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨0, by simp, by simpa using h⟩
      · refine ⟨i + 1, by simpa using hi, ?_⟩
        rwa [pow_succ', ← Nat.div_div_eq_div_mul]
    · rintro ⟨i, hi, h⟩
      cases i with
      | zero => exact Or.inl (by simpa using h)
      | succ i =>
        refine Or.inr ⟨i, by simpa using hi, ?_⟩
        rwa [pow_succ', ← Nat.div_div_eq_div_mul] at h

theorem mem_halves {n i q j : ℕ} (hj : j < n) (h : q / 4 ^ j % 4 = 1 ∨ q / 4 ^ j % 4 = 2) :
    (i + j, 1) ∈ halves n i q := by
  induction n generalizing i q j with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    have h0 : halves (n + 1) i q = (Nat.beq (Nat.land (Nat.succ (Nat.land q 3)) 2) 0).rec
      ((i, 1) :: halves n (i + 1) (q / 4)) (halves n (i + 1) (q / 4)) := rfl
    rw [h0]
    cases j with
    | zero =>
      have h1 : Nat.land q 3 = q % 4 := Nat.and_two_pow_sub_one_eq_mod q 2
      rw [pow_zero, Nat.div_one] at h
      rw [h1]
      rcases h with h | h <;> rw [h] <;> exact List.mem_cons_self
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul] at h
      have h1 := ih (i := i + 1) (Nat.lt_of_succ_lt_succ hj) h
      rw [Nat.add_right_comm, Nat.add_assoc] at h1
      cases Nat.beq (Nat.land (Nat.succ (Nat.land q 3)) 2) 0
      · exact List.mem_cons_of_mem _ h1
      · exact h1

end TilingSearch

open TilingSearch

variable {D : PD} {t : D.Crossing → ℕ} {u : List D.Dart} {w : D.Dart → ℕ}
  {V : List (ℕ × List D.Dart)}

theorem testBit_pow (i j : ℕ) : (128 ^ i).testBit (7 * j) = decide (i = j) := by
  rw [show 128 = 2 ^ 7 by norm_num, ← pow_mul, Nat.testBit_two_pow]
  exact decide_eq_decide.2 (Nat.mul_right_inj (by norm_num))

/-- If the numbers of some darts cancel, then these darts are both ends of some arcs. -/
theorem IsNumbering.edge_mem {K : Set D.Dart} (h : IsNumbering D w K) {l : List D.Dart}
    (hl : l.Nodup) (hlK : ∀ d ∈ l, d ∈ K) (h0 : (weights w l).foldr Nat.xor 0 = 0) {d : D.Dart}
    (hd : d ∈ l) : D.edge d ∈ l := by
  have h1 : ∀ l : List D.Dart, w d ∉ l.map w →
      ((weights w l).foldr Nat.xor 0).testBit (7 * w d) = false := by
    intro l
    induction l with
    | nil => simp [weights]
    | cons e l ih =>
      intro h1
      rw [List.map_cons, List.mem_cons, not_or] at h1
      change (128 ^ w e ^^^ (weights w l).foldr Nat.xor 0).testBit _ = _
      rw [Nat.testBit_xor, ih h1.2, testBit_pow, decide_eq_false (Ne.symm h1.1)]
      rfl
  by_contra hcon
  have h2 : ∀ l' : List D.Dart, l'.Sublist l → d ∈ l' →
      ((weights w l').foldr Nat.xor 0).testBit (7 * w d) = true := by
    intro l'
    induction l' with
    | nil => simp
    | cons e l' ih =>
      intro h2 h3
      have h4 := (hl.sublist h2)
      rw [List.nodup_cons] at h4
      change (128 ^ w e ^^^ (weights w l').foldr Nat.xor 0).testBit _ = _
      rw [Nat.testBit_xor, testBit_pow]
      rcases List.mem_cons.1 h3 with rfl | h3
      · rw [h1 l' fun h5 => ?_, decide_eq_true rfl]
        · rfl
        obtain ⟨e, he, hed⟩ := List.mem_map.1 h5
        have he' := h2.subset (List.mem_cons_of_mem _ he)
        rcases h.eq_or_eq d (hlK d hd) e (hlK e he') hed with rfl | rfl
        · exact h4.1 he
        · exact hcon he'
      · have h5 : w e ≠ w d := fun h5 => by
          have he' := h2.subset List.mem_cons_self
          rcases h.eq_or_eq d (hlK d hd) e (hlK e he') h5 with rfl | rfl
          · exact h4.1 h3
          · exact hcon he'
        rw [ih ((List.sublist_cons_self _ _).trans h2) h3, decide_eq_false h5]
        rfl
  simpa [h0] using h2 l (List.Sublist.refl l) hd

/-- **No curve runs outside the part `0` of a diagram of a knot**: it would run through all of some
parts and through one half of some others, which are single crossings. -/
theorem IsKnown.passes_eq_nil (hk : IsKnown D t u w V) (hP : D.IsPrime) (hn : D.numComponentsB = 1)
    (hS : (t ⁻¹' {0}).Nonempty) {q : ℕ} (hq : ∀ i (hi : i < V.length),
      q / 4 ^ i % 4 = 1 ∨ q / 4 ^ i % 4 = 2 → ∃ c, t ⁻¹' {V[i].1} = {c})
    (h : (passes (V.map fun v => weights w v.2) q).foldr Nat.xor 0 = 0) :
    passes (V.map fun v => v.2) q = [] := by
  set L := passes (V.map fun v => v.2) q with hL
  have hmem : ∀ d, d ∈ L ↔ ∃ i, ∃ h : i < V.length, d ∈ pass (q / 4 ^ i) V[i].2 := fun d => by
    rw [hL, mem_passes]
    simp
  have hpass : ∀ i (hi : i < V.length), ∀ d ∈ pass (q / 4 ^ i) V[i].2, d ∈ V[i].2 ∧
      t d.1 = V[i].1 := fun i hi d hd =>
    have h1 := (pass_sublist _ _).subset hd
    ⟨h1, (((hk.isRim _ (List.getElem_mem hi)).1.mem_iff d).1 h1).1⟩
  have h2 : L.Nodup := by
    refine List.Nodup.sublist (passes_sublist _ _) (List.nodup_flatten.2 ⟨?_, ?_⟩)
    · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun v hv => (hk.isRim v hv).1.nodup
    · rw [List.pairwise_map]
      refine (List.pairwise_map.1 (List.nodup_cons.1 hk.nodup).2).imp_of_mem
        fun hv hv' hne d hd hd' => hne ?_
      exact (((hk.isRim _ hv).1.mem_iff d).1 hd).1.symm.trans
        (((hk.isRim _ hv').1.mem_iff d).1 hd').1
  have h3 : ∀ d ∈ L, D.edge d ∈ L := fun d hd => by
    refine hk.isNumbering.edge_mem h2 (fun e he => ?_) ?_ hd
    · obtain ⟨i, hi, he⟩ := (hmem e).1 he
      have hv := List.getElem_mem hi
      exact outer_subset_seen (Set.singleton_subset_iff.2 (List.mem_cons_of_mem _
        (List.mem_map_of_mem hv))) (((hk.isRim _ hv).1.mem_iff e).1 (hpass i hi e he).1)
    · rw [weights, hL, ← TilingSearch.passes_map, List.map_map]
      exact h
  -- the curve with all darts of the parts that it fills
  set Z : D.Dart → Prop := fun d => d ∈ L ∨ ∃ i, ∃ hi : i < V.length, q / 4 ^ i % 4 = 3 ∧
    t d.1 = V[i].1
  have hfull : ∀ i (hi : i < V.length), q / 4 ^ i % 4 = 3 → ∀ d ∈ V[i].2, d ∈ L := by
    intro i hi h4 d hd
    refine (hmem d).2 ⟨i, hi, ?_⟩
    rw [pass_eq, h4]
    have h5 := (hk.isRim _ (List.getElem_mem hi)).2
    match V[i].2, h5, hd with
    | [_, _, _, _], _, hd => exact hd
  have hZe : ∀ d, Z d → Z (D.edge d) := by
    rintro d (hd | ⟨i, hi, h4, hd⟩)
    · exact Or.inl (h3 d hd)
    · by_cases h5 : t (D.edge d).1 = V[i].1
      · exact Or.inr ⟨i, hi, h4, h5⟩
      · exact Or.inl (h3 d (hfull i hi h4 d
          (((hk.isRim _ (List.getElem_mem hi)).1.mem_iff d).2 ⟨hd, h5⟩)))
  have hZo : ∀ d, Z d → Z (D.opp d) := by
    rintro d (hd | ⟨i, hi, h4, hd⟩)
    swap
    · exact Or.inr ⟨i, hi, h4, hd⟩
    obtain ⟨i, hi, hd⟩ := (hmem d).1 hd
    have h4 : q / 4 ^ i % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rw [pass_eq] at hd
    have key : ∀ a, q / 4 ^ i % 4 = a → a = 1 ∨ a = 2 → Z (D.opp d) := by
      intro a ha h5
      rw [ha] at hd
      refine Or.inl ((hmem _).2 ⟨i, hi, ?_⟩)
      rw [pass_eq, ha]
      obtain ⟨c, hc⟩ := hq i hi (ha.symm ▸ h5)
      obtain ⟨x, hx⟩ := hS
      have h6 := hk.isRim _ (List.getElem_mem hi)
      rw [hc] at h6
      have h7 := hP.isRim_singleton c ⟨x, fun h7 => by
        have h8 : x ∈ t ⁻¹' {V[i].1} := by rwa [hc]
        exact (List.nodup_cons.1 hk.nodup).1 (List.mem_map.2 ⟨_, List.getElem_mem hi,
          h8.symm.trans hx⟩)⟩
      obtain ⟨n, hn4, hn⟩ := List.isRotated_iff_mod.1 (h7.isRotated
        (hP.isDiscPart_of_numOut_lt (Set.singleton_nonempty c) (by
          rw [← h6.1.length_eq, h6.2]
          norm_num)) h6.1)
      rw [← hn] at hd ⊢
      have h8 : ∀ n ≤ 4, ∀ a, a = 1 ∨ a = 2 → ∀ i ∈ pass a ([(0 : ZMod 4), 1, 2, 3].rotate n),
          i + 2 ∈ pass a ([(0 : ZMod 4), 1, 2, 3].rotate n) := by
        rintro n hn a (rfl | rfl) <;> revert n <;> decide
      rw [show [(c, (0 : ZMod 4)), (c, 1), (c, 2), (c, 3)] = [(0 : ZMod 4), 1, 2, 3].map (c, ·) from
        rfl, ← List.map_rotate, TilingSearch.pass_map] at hd ⊢
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hd
      exact List.mem_map.2 ⟨j + 2, h8 n hn4 a h5 j hj, rfl⟩
    rcases (show q / 4 ^ i % 4 = 0 ∨ q / 4 ^ i % 4 = 1 ∨ q / 4 ^ i % 4 = 2 ∨ q / 4 ^ i % 4 = 3 by
      omega) with h5 | h5 | h5 | h5
    · rw [h5] at hd
      exact absurd hd (by simp [pass])
    · exact key 1 h5 (Or.inl rfl)
    · exact key 2 h5 (Or.inr rfl)
    · rw [← pass_eq] at hd
      exact Or.inr ⟨i, hi, h5, (hpass i hi d hd).2⟩
  by_contra hcon
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hcon
  obtain ⟨x, hx⟩ := hS
  have h5 : Subsingleton D.Component :=
    Fintype.card_le_one_iff_subsingleton.1 (D.card_component.trans hn).le
  have h6 := D.eq_of_componentOf_eq Z (fun e => propext ⟨fun he => D.edge_edge e ▸ hZe _ he,
    hZe e⟩) (fun e => propext ⟨fun he => D.opp_opp e ▸ hZo _ he, hZo e⟩)
      (Subsingleton.elim (D.componentOf d) (D.componentOf (x, 0)))
  have h7 : ∀ i (hi : i < V.length), V[i].1 ≠ 0 := fun i hi h7 =>
    (List.nodup_cons.1 hk.nodup).1 (List.mem_map.2 ⟨_, List.getElem_mem hi, h7⟩)
  rcases h6.mp (Or.inl hd) with h8 | ⟨i, hi, -, h8⟩
  · obtain ⟨i, hi, h8⟩ := (hmem _).1 h8
    exact h7 i hi ((hpass i hi _ h8).2.symm.trans hx)
  · exact h7 i hi (h8.symm.trans hx)

end RefinedNotions
