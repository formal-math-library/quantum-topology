/-
Searches through the tilings of a diagram.
-/
import Canon.Lemmas.Diagram.Tilings
import Canon.Lemmas.Diagram.TilingWalk

/-!
# Searches through the tilings of a diagram

The search `TilingSearch.run` goes through all the ways in which a part with a given rim and parts
with four ends make up a diagram.  The diagram is in one of the cases that the search reaches: parts
of the diagram are known then, and their ends have the numbers that the search has given them.  So
what follows in all cases holds for the diagram.

## Main results

* `RefinedNotions.IsTiling.of_walk`: what holds in all cases holds for the diagram, if some parts are
  known at first.
* `RefinedNotions.IsTiling.of_run`: the same from the beginning.
-/

open Diagram

namespace RefinedNotions

namespace TilingSearch

theorem next_ne {p : List ℕ} {f : List ℕ → List ℕ} (h : next p f ≠ []) : p ≠ [] ∧ f p ≠ [] := by
  cases p with
  | nil => exact absurd rfl h
  | cons a l => exact ⟨List.cons_ne_nil a l, h⟩

section

variable {K : ℕ → ℕ → Bool}
  {h : ℕ → ℕ → List ℕ → ℕ → List ℕ → ℕ → List (ℕ × List ℕ) → List ℕ → List ℕ}
  {u e B : List ℕ} {s z y i a : ℕ} {R : List (ℕ × List ℕ)} {p : List ℕ}

theorem joins_cons (hp : joins K h u s e z R (y :: B) i a p ≠ []) :
    (∃ p', joins K h u s e z R B (i + 1) (a + y) p' ≠ []) ∧ (Even i →
      (i = 0 → ∃ p', h 0 0 B (s - y) (y :: e) (z + y) R p' ≠ []) ∧
      (i ≠ 0 → K a (least i) = false →
        ∃ p', h 0 0 B (s - a - y) (y :: e) (z + y) ((a, u.take i) :: R) p' ≠ [])) := by
  have h0 : joins K h u s e z R (y :: B) i a p = (Nat.beq (Nat.land i 1) 0).rec
      (joins K h u s e z R B (i + 1) (a + y) p) ((Nat.beq i 0).rec
        ((K a (least i)).rec
          (next (h 0 0 B (s - a - y) (y :: e) (z + y) ((a, u.take i) :: R) p)
            (joins K h u s e z R B (i + 1) (a + y)))
          (joins K h u s e z R B (i + 1) (a + y) p))
        (next (h 0 0 B (s - y) (y :: e) (z + y) R p)
          (joins K h u s e z R B (i + 1) (a + y)))) := rfl
  rw [h0] at hp
  cases h1 : Nat.beq (Nat.land i 1) 0 <;> rw [h1] at hp
  · refine ⟨⟨p, hp⟩, fun hi => absurd ?_ (Nat.ne_of_beq_eq_false h1)⟩
    exact (Nat.and_one_is_mod i).trans (Nat.even_iff.1 hi)
  cases h2 : Nat.beq i 0 <;> rw [h2] at hp
  · have h3 := Nat.ne_of_beq_eq_false h2
    cases h4 : K a (least i) <;> rw [h4] at hp
    · exact ⟨⟨_, (next_ne hp).2⟩, fun _ => ⟨fun h5 => absurd h5 h3, fun _ _ =>
        ⟨p, (next_ne hp).1⟩⟩⟩
    · exact ⟨⟨p, hp⟩, fun _ => ⟨fun h5 => absurd h5 h3, fun _ h5 => by cases h5⟩⟩
  · exact ⟨⟨_, (next_ne hp).2⟩, fun _ => ⟨fun _ => ⟨p, (next_ne hp).1⟩, fun h5 =>
      absurd (Nat.eq_of_beq_eq_true h2) h5⟩⟩

/-- All ways to join a new end to an open one are tried. -/
theorem exists_of_joins {A : List ℕ} (hi : Even (i + A.length))
    (hp : joins K h u s e z R (A ++ y :: B) i a p ≠ []) :
    (i + A.length = 0 → ∃ p', h 0 0 B (s - y) (y :: e) (z + y) R p' ≠ []) ∧
      (i + A.length ≠ 0 → K (a + A.sum) (least (i + A.length)) = false →
        ∃ p', h 0 0 B (s - (a + A.sum) - y) (y :: e) (z + y)
          ((a + A.sum, u.take (i + A.length)) :: R) p' ≠ []) := by
  induction A generalizing i a p with
  | nil => exact (joins_cons hp).2 hi
  | cons b A ih =>
    obtain ⟨⟨p', hp'⟩, -⟩ := joins_cons hp
    have h1 := ih (by rwa [List.length_cons, Nat.add_comm A.length, ← Nat.add_assoc] at hi) hp'
    rwa [Nat.add_assoc i, Nat.add_comm 1, ← List.length_cons (a := b), Nat.add_assoc a,
      ← List.sum_cons] at h1

end

variable {D : PD} {Y : Set D.Crossing} {w : D.Dart → ℕ} {K : ℕ → ℕ → Bool}
  {g : List ℕ → ℕ → List (ℕ × List ℕ) → List ℕ → List ℕ}

/-- The numbers of some darts, with their sum. -/
def image (w : D.Dart → ℕ) (l : List D.Dart) : ℕ × List ℕ := ((weights w l).sum, weights w l)

theorem sum_weights_mod (w : D.Dart → ℕ) (l : List D.Dart) :
    (weights w l).sum % 127 = l.length % 127 := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    have h : 128 ^ w d % 127 = 1 := by
      rw [Nat.pow_mod, show 128 % 127 = 1 from rfl, one_pow]
      rfl
    change (128 ^ w d + (weights w l).sum) % 127 = _
    rw [Nat.add_mod, h, ih, List.length_cons, Nat.add_comm, Nat.mod_add_mod]

theorem eq_nil_of_sum_weights {l : List D.Dart} (h : (weights w l).sum = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons d l =>
    change 128 ^ w d + _ = 0 at h
    have := Nat.pow_pos (n := w d) (show 0 < 128 by norm_num)
    omega

/-- An open dart that does not lead to unknown crossings leads to an open dart round the same
hole. -/
theorem _root_.RefinedNotions.HasHoles.edge_mem {L : List (List D.Dart)} (h : HasHoles D Y L)
    {l : List D.Dart} (hl : l ∈ L) {d : D.Dart} (hd : d ∈ l) (hd' : (D.edge d).1 ∈ Y) :
    D.edge d ∈ l := by
  obtain ⟨T, h1, -, h3⟩ := h.hole l hl
  exact (h3 _ hd').1 (h1 d ((h3 d (h.fst_mem d (List.mem_flatten_of_mem hl hd))).2 hd))

/-- **All ways to place a new part are tried.** -/
theorem exists_of_place (hw : ∀ d, w (D.edge d) = w d)
    (hK : ∀ l L, HasHoles D Y (l :: L) → (∀ d ∈ l, (D.edge d).1 ∉ Y) → l ≠ [] →
      ∀ i ≤ l.length, K (weights w l).sum (least i) = false)
    {m u : List D.Dart} {L : List (List D.Dart)} {W e : List ℕ} {f z : ℕ} {p : List ℕ}
    (hW : List.Forall₂ (fun d c => (D.edge d).1 ∉ Y → 128 ^ w d = c) m W)
    (hL : HasHoles D Y ((m.reverse ++ u) :: L)) (hm : ∀ d ∈ m, D.edge d ∉ m)
    (hout : ∀ d ∈ u ++ L.flatten, (D.edge d).1 ∈ Y → D.edge d ∈ m)
    (hf : ∀ d ∈ u.take f, (D.edge d).1 ∉ Y) (hne : ∀ l ∈ L, l ≠ [])
    (hp : place K g W f (weights w (u.take f)).sum (weights w u) (weights w u).sum e z
      (L.map (image w)) p ≠ []) :
    ∃ L', HasHoles D Y L' ∧ (∀ d ∈ L'.flatten, (D.edge d).1 ∉ Y) ∧ (∀ l ∈ L', l ≠ []) ∧
      ∃ p', g (weights w m.reverse ++ e) (z + (weights w m).sum) (L'.map (image w)) p' ≠ [] := by
  induction hW generalizing u L e f z p with
  | nil =>
    rw [List.reverse_nil, List.nil_append] at hL
    have hout' : ∀ d ∈ u ++ L.flatten, (D.edge d).1 ∉ Y := fun d hd h =>
      List.not_mem_nil (hout d hd h)
    have h0 : place K g [] f (weights w (u.take f)).sum (weights w u) (weights w u).sum e z
        (L.map (image w)) p = (Nat.beq (weights w u).sum 0).rec
          ((K (weights w u).sum (least ((weights w u).sum % 127))).rec
            (g e z ((u :: L).map (image w)) p) p) (g e z (L.map (image w)) p) := rfl
    rw [h0] at hp
    cases h1 : Nat.beq (weights w u).sum 0 <;> rw [h1] at hp
    · have h2 : u ≠ [] := by
        rintro rfl
        exact Nat.ne_of_beq_eq_false h1 rfl
      rw [hK u L hL (fun d hd => hout' d (List.mem_append_left _ hd)) h2 _
        ((sum_weights_mod w u).trans_le (Nat.mod_le _ _))] at hp
      exact ⟨u :: L, hL, hout',
        fun l hl => (List.mem_cons.1 hl).elim (fun h => h ▸ h2) (hne l), p, hp⟩
    · obtain rfl := eq_nil_of_sum_weights (Nat.eq_of_beq_eq_true h1)
      exact ⟨L, hL.of_nil_cons, hout', hne, p, hp⟩
  | @cons d c m W hd hW ih =>
    have h0 : HasHoles D Y ((d :: (u ++ m.reverse)) :: L) := hL.of_isRotated (by
      rw [List.reverse_cons, List.append_assoc]
      exact List.isRotated_append)
    have hdm : ∀ d' ∈ u ++ L.flatten, (D.edge d').1 ∈ Y → D.edge d' ≠ d → D.edge d' ∈ m :=
      fun d' h1 h2 h3 => (List.mem_cons.1 (hout d' h1 h2)).resolve_left h3
    have hm' : ∀ d ∈ m, D.edge d ∉ m := fun d' h1 h2 =>
      hm d' (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)
    obtain ⟨hp1, hp2⟩ := next_ne (p := place K g W (f + 1) ((weights w (u.take f)).sum + c)
      (c :: weights w u) ((weights w u).sum + c) (c :: e) (z + c) (L.map (image w)) p)
      (f := joins K (place K g W) (weights w u) (weights w u).sum e z (L.map (image w))
        ((weights w u).drop f) f (weights w (u.take f)).sum) hp
    have hY : d.1 ∈ Y := h0.fst_mem d (by simp)
    have hmemY : ∀ d' ∈ u ++ L.flatten, d'.1 ∈ Y := fun d' h1 => h0.fst_mem d' (by
      rw [List.mem_append] at h1
      rw [List.flatten_cons, List.mem_append, List.mem_cons, List.mem_append]
      tauto)
    have hrev : ∀ e, weights w m.reverse ++ 128 ^ w d :: e = weights w (d :: m).reverse ++ e :=
      fun e => by simp [weights]
    have hsum : ∀ z, z + 128 ^ w d + (weights w m).sum = z + (weights w (d :: m)).sum := fun z =>
      Nat.add_assoc _ _ _
    by_cases hdY : (D.edge d).1 ∈ Y
    · obtain ⟨A, B, hAB, hH⟩ := h0.exists_split hdY
      have hdu : D.edge d ∈ u := by
        have h1 : D.edge d ∈ u ++ m.reverse := hAB ▸ by simp
        exact (List.mem_append.1 h1).resolve_right fun h2 =>
          hm d List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_reverse.1 h2))
      obtain ⟨A', B', rfl⟩ := List.append_of_mem hdu
      have hnd : D.edge d ∉ A' ++ (B' ++ m.reverse ++ L.flatten) ∧
          (A' ++ (B' ++ m.reverse ++ L.flatten)).Nodup := by
        have h1 : (d :: (A' ++ D.edge d :: (B' ++ m.reverse ++ L.flatten))).Nodup := by
          simpa [List.append_assoc] using h0.nodup
        exact List.nodup_cons.1 (List.nodup_middle.1 (List.nodup_cons.1 h1).2)
      have hdA := hnd.1
      simp only [List.mem_append, not_or] at hdA
      obtain ⟨rfl, -, rfl⟩ : A' = A ∧ D.edge d = D.edge d ∧ B' ++ m.reverse = B := by
        rw [List.append_assoc, List.cons_append] at hAB
        exact (List.append_cons_inj_of_notMem hdA.1 (by simpa using hdA.2.1)).1 hAB
      have hA : ∀ d' ∈ A', (D.edge d').1 ∉ Y := by
        intro d' h1 h2
        have h3 := hH.edge_mem List.mem_cons_self h1 h2
        have h4 := hdm d' (by simp [h1]) h2 fun h4 => ?_
        · exact (List.nodup_append'.1 hnd.2).2.2 h3 (by simp [h4])
        · exact hdA.1 (by rwa [← h4, D.edge_edge])
      have hfA : f ≤ A'.length := by
        by_contra! h1
        refine hf (D.edge d) ?_ (by rwa [D.edge_edge])
        rw [List.take_append, List.mem_append]
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h1
        rw [show f - A'.length = k + 1 by omega]
        exact Or.inr List.mem_cons_self
      have hBL : HasHoles D Y ((m.reverse ++ B') :: A' :: L) :=
        (hH.perm (List.Perm.swap _ _ _)).of_isRotated List.isRotated_append
      have hlen : f + (weights w (A'.drop f)).length = A'.length := by
        simp [weights, hfA]
      have hsumA : (weights w (A'.take f)).sum + (weights w (A'.drop f)).sum =
          (weights w A').sum := by
        rw [weights, weights, ← List.sum_append, ← List.map_append, List.take_append_drop]
        rfl
      have e1 : (weights w (A' ++ D.edge d :: B')).drop f =
          weights w (A'.drop f) ++ 128 ^ w d :: weights w B' := by
        rw [weights, ← List.map_drop, List.drop_append_of_le_length hfA, List.map_append,
          List.map_cons, hw]
        rfl
      have e2 : (weights w (A' ++ D.edge d :: B')).sum =
          (weights w A').sum + (128 ^ w d + (weights w B').sum) := by
        simp [weights, hw]
      have e3 : (weights w (A' ++ D.edge d :: B')).take A'.length = weights w A' := by
        simp [weights]
      rw [e1, List.take_append_of_le_length hfA] at hp2
      have hjoin := exists_of_joins (by rw [hlen]; exact hH.even_length) hp2
      rw [hlen, hsumA, e2, e3] at hjoin
      have hout' : ∀ d' ∈ B' ++ (A' :: L).flatten, (D.edge d').1 ∈ Y → D.edge d' ∈ m := by
        intro d' h1 h2
        rw [List.flatten_cons, List.mem_append, List.mem_append] at h1
        refine hdm d' ?_ h2 fun h3 => ?_
        · rw [List.mem_append, List.mem_append, List.mem_cons]
          tauto
        · rw [← h3, D.edge_edge] at hdA
          tauto
      rcases eq_or_ne A' [] with rfl | hA0
      · obtain ⟨p', hp'⟩ := hjoin.1 rfl
        rw [show (weights w []).sum + (128 ^ w d + (weights w B').sum) - 128 ^ w d =
          (weights w B').sum by simp [weights]] at hp'
        obtain ⟨L', h3, h4, h5, p'', hp''⟩ := ih (f := 0)
          (hBL.perm (List.Perm.swap _ _ _)).of_nil_cons hm' hout' (by simp) hne hp'
        exact ⟨L', h3, h4, h5, p'', by rwa [hrev, hsum] at hp''⟩
      · obtain ⟨p', hp'⟩ := hjoin.2 (by simpa using hA0) (hK _ _ hH hA hA0 _ le_rfl)
        rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hp'
        obtain ⟨L', h3, h4, h5, p'', hp''⟩ := ih (L := A' :: L) (f := 0) hBL hm' hout' (by simp)
          (fun l hl => (List.mem_cons.1 hl).elim (fun h => h ▸ hA0) (hne l)) hp'
        exact ⟨L', h3, h4, h5, p'', by rwa [hrev, hsum] at hp''⟩
    · obtain rfl := hd hdY
      have h1 : ∀ d' ∈ (d :: u) ++ L.flatten, (D.edge d').1 ∈ Y → D.edge d' ∈ m := by
        intro d' h1 h2
        rcases List.mem_cons.1 h1 with rfl | h1
        · exact absurd h2 hdY
        · refine hdm d' h1 h2 fun h3 => hdY ?_
          rw [← h3, D.edge_edge]
          exact hmemY d' h1
      have h2 : ∀ d' ∈ (d :: u).take (f + 1), (D.edge d').1 ∉ Y := by
        intro d' h2
        rcases List.mem_cons.1 h2 with rfl | h2
        · exact hdY
        · exact hf d' h2
      obtain ⟨L', h3, h4, h5, p', hp'⟩ := ih (by simpa using hL) hm' h1 h2 hne
        (show place K g W (f + 1) (weights w ((d :: u).take (f + 1))).sum (weights w (d :: u))
          (weights w (d :: u)).sum (128 ^ w d :: e) (z + 128 ^ w d) (L.map (image w)) p ≠ [] by
            simpa [weights, Nat.add_comm] using hp1)
      exact ⟨L', h3, h4, h5, p', by rwa [hrev, hsum] at hp'⟩

theorem exists_of_pick {k : ℕ} {P : List (ℕ × List ℕ)} {q A n : ℕ} {c : ℕ → ℕ → List ℕ}
    (hp : pick k P q A n c ≠ []) : ∃ U : List (ℕ × List ℕ), U.Sublist P ∧
      ∃ m, U.length + n = m + 1 ∧ m + 2 ≤ k ∧ c (U.foldl (fun A e => A ^^^ e.1) A) m ≠ [] := by
  induction P generalizing q A n with
  | nil =>
    refine ⟨[], .slnil, ?_⟩
    cases n with
    | zero => exact absurd rfl hp
    | succ m =>
      change (Nat.ble (m + 2) k).rec [] (c A m) ≠ [] at hp
      cases h : Nat.ble (m + 2) k <;> rw [h] at hp
      · exact absurd rfl hp
      · exact ⟨m, Nat.zero_add _, Nat.le_of_ble_eq_true h, hp⟩
  | cons e P ih =>
    change (Nat.beq (Nat.land q 1) 0).rec (pick k P (q / 2) (A ^^^ e.1) (n + 1) c)
      (pick k P (q / 2) A n c) ≠ [] at hp
    cases h : Nat.beq (Nat.land q 1) 0 <;> rw [h] at hp
    · obtain ⟨U, hU, m, hm, hmk, hc⟩ := ih hp
      exact ⟨e :: U, hU.cons_cons e, m, by rw [List.length_cons]; omega, hmk, hc⟩
    · obtain ⟨U, hU, m, hm, hmk, hc⟩ := ih hp
      exact ⟨U, hU.cons e, m, hm, hmk, hc⟩

theorem exists_of_tests {lim : ℕ → ℕ} {P : List (ℕ × List ℕ)} {k m q : ℕ}
    {c : (ℕ → ℕ → Bool) → List ℕ} (hp : tests lim P k m q c ≠ []) :
    ∃ T, c T ≠ [] ∧ ∀ a l, T a l = true → ∃ U : List (ℕ × List ℕ), U.Sublist P ∧
      (U = [] ∨ U.length < k) ∧
        (U.foldl (fun A e => A ^^^ e.1) 0 ^^^ a) % 127 ≤ lim (U.length + l) := by
  induction m generalizing q c with
  | zero =>
    refine ⟨_, hp, fun a l h => ⟨[], List.nil_sublist P, Or.inl rfl, ?_⟩⟩
    rw [List.foldl_nil, Nat.zero_xor, List.length_nil, Nat.zero_add]
    exact Nat.le_of_ble_eq_true h
  | succ m ih =>
    obtain ⟨U, hU, n, hn, hnk, hc⟩ := exists_of_pick hp
    obtain ⟨T, hT, hT'⟩ := ih hc
    refine ⟨_, hT, fun a l h => ?_⟩
    change (Nat.ble ((U.foldl (fun A e => A ^^^ e.1) 0 ^^^ a) % 127) (lim (n + l + 1))).rec
      (T a l) true = true at h
    cases h1 : Nat.ble ((U.foldl (fun A e => A ^^^ e.1) 0 ^^^ a) % 127) (lim (n + l + 1)) <;>
      rw [h1] at h
    · exact hT' a l h
    · refine ⟨U, hU, Or.inr (by omega), ?_⟩
      rw [show U.length + l = n + l + 1 by omega]
      exact Nat.le_of_ble_eq_true h1

theorem of_kills {T : ℕ → ℕ → Bool} {r z : ℕ} {Q : List (ℕ × List ℕ)} (h : kills T r z Q = true) :
    T z 1 = true ∨ (∃ s, Q = [s] ∧ T s.1 r = true) ∨
      (1 < Q.length ∧ ∃ s ∈ Q, T (z ^^^ s.1) (least (s.1 % 127) + 1) = true) := by
  have key : ∀ Q : List (ℕ × List ℕ), (Q.rec false fun s _ h =>
      (T (z ^^^ s.1) (least (s.1 % 127) + 1)).rec h true : Bool) = true →
        ∃ s ∈ Q, T (z ^^^ s.1) (least (s.1 % 127) + 1) = true := by
    intro Q
    induction Q with
    | nil => exact fun h => absurd h Bool.false_ne_true
    | cons s Q ih =>
      intro h
      cases h1 : T (z ^^^ s.1) (least (s.1 % 127) + 1)
      · change (T (z ^^^ s.1) (least (s.1 % 127) + 1)).rec _ true = true at h
        rw [h1] at h
        obtain ⟨s', hs', h2⟩ := ih h
        exact ⟨s', List.mem_cons_of_mem s hs', h2⟩
      · exact ⟨s, List.mem_cons_self, h1⟩
  cases h1 : T z 1
  · refine Or.inr ?_
    unfold kills at h
    rw [h1] at h
    match Q, h with
    | [], h => exact absurd h Bool.false_ne_true
    | [s], h => exact Or.inl ⟨s, rfl, h⟩
    | s :: s' :: Q, h => exact Or.inr ⟨by simp, key _ h⟩
  · exact Or.inl rfl

end TilingSearch

open TilingSearch

variable {D : PD} {t : D.Crossing → ℕ} {M : ℕ} {u : List D.Dart} {w : D.Dart → ℕ}
  {V : List (ℕ × List D.Dart)} {lim : ℕ → ℕ}

theorem code_congr {w' : D.Dart → ℕ} {Y : Set D.Crossing} (h : ∀ d ∈ outer D Y, w' d = w d) :
    code D w' Y = code D w Y := by
  simp only [code, Set.image_congr h]

/-- The arcs that lead out of known parts have numbers. -/
theorem outer_subset_seen {N I : Set ℕ} (h : I ⊆ N) : outer D (t ⁻¹' I) ⊆ seen D t N := fun d hd =>
  ⟨fun h1 => hd.2 (show t (D.edge d).1 ∈ I from h1 ▸ hd.1), Or.inl (h hd.1)⟩

/-- The code of some known parts. -/
theorem IsKnown.foldl_eq (h : IsKnown D t u w V) {U : List (ℕ × List D.Dart)} (hU : U.Sublist V)
    (A : ℕ) : (U.map fun v => image w v.2).foldl (fun A e => A ^^^ e.1) A =
      A ^^^ code D w (t ⁻¹' (U.map Prod.fst).toFinset) := by
  induction U generalizing A with
  | nil => simp [code, outer, spread]
  | cons v U ih =>
    have h1 : (v.1 :: U.map Prod.fst).Nodup := (List.nodup_cons.1 h.nodup).2.sublist (hU.map _)
    have h2 : ∀ i ∈ (v :: U).map Prod.fst, i ∈ numbers V := fun i hi =>
      List.mem_cons_of_mem _ (List.map_subset _ hU.subset hi)
    have h3 : ({v.1} : Set ℕ) ⊆ numbers V := Set.singleton_subset_iff.2 (h2 _ (by simp))
    have h4 : ((U.map Prod.fst).toFinset : Set ℕ) ⊆ numbers V := fun i hi =>
      h2 i (List.mem_cons_of_mem _ (List.mem_toFinset.1 hi))
    have h5 := (h.isRim v (hU.subset List.mem_cons_self)).1
    rw [List.map_cons, List.foldl_cons, ih ((List.sublist_cons_self v U).trans hU), List.map_cons,
      List.toFinset_cons, Finset.coe_insert, ← Set.singleton_union, Set.preimage_union,
      h.isNumbering.code_union (outer_subset_seen h3) (outer_subset_seen h4) ?_,
      h.isNumbering.code_eq_sum (outer_subset_seen h3) h5.nodup h5.mem_iff, Nat.xor_assoc]
    · rfl
    · refine Disjoint.preimage t (Set.disjoint_singleton_left.2 fun h6 => ?_)
      exact (List.nodup_cons.1 h1).1 (List.mem_toFinset.1 h6)

/-- More than `lim n` arcs lead out of `n` or more of the parts `1`, …, `M` together, unless these
are all of them. -/
def IsBound (D : PD) (t : D.Crossing → ℕ) (M : ℕ) (lim : ℕ → ℕ) : Prop :=
  ∀ I : Finset ℕ, I.Nonempty → I ⊂ Finset.Icc 1 M → ∀ n ≤ I.card, lim n < D.numOut (t ⁻¹' I)

theorem IsKnown.mem_Icc (h : IsTiling D t M) (hk : IsKnown D t u w V) {i : ℕ}
    (hi : i ∈ V.map Prod.fst) : i ∈ Finset.Icc 1 M := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hi
  obtain ⟨h1, h2⟩ := hk.isRim v hv
  obtain ⟨d, l, hl⟩ := List.exists_cons_of_length_eq_add_one h2
  have h3 : t d.1 = v.1 := ((h1.mem_iff d).1 (hl ▸ List.mem_cons_self)).1
  exact Finset.mem_Icc.2 ⟨Nat.pos_of_ne_zero fun h4 => (List.nodup_cons.1 hk.nodup).1
    (h4 ▸ List.mem_map_of_mem hv), h3 ▸ h.le d.1⟩

/-- Known parts and others have many ends together. -/
theorem IsKnown.lim_lt (h : IsTiling D t M) (hM : M ≤ 31) (hlim : IsBound D t M lim)
    (hk : IsKnown D t u w V) {U : List (ℕ × List D.Dart)} (hU : U.Sublist V) {J : Finset ℕ}
    (hJ : ∀ j ∈ J, 0 < j ∧ j ≤ M ∧ j ∉ U.map Prod.fst)
    (hJo : outer D (t ⁻¹' J) ⊆ seen D t (numbers V)) (hJ0 : J.Nonempty)
    {j : ℕ} (hj0 : 0 < j) (hjM : j ≤ M) (hjU : j ∉ U.map Prod.fst) (hj : j ∉ J) {l : ℕ}
    (hl : l ≤ J.card) :
    lim (U.length + l) < ((U.map fun v => image w v.2).foldl (fun A e => A ^^^ e.1) 0 ^^^
      code D w (t ⁻¹' J)) % 127 := by
  have h1 : ∀ i ∈ U.map Prod.fst, i ∈ Finset.Icc 1 M := fun i hi =>
    hk.mem_Icc h (List.map_subset _ hU.subset hi)
  have hdis : Disjoint (U.map Prod.fst).toFinset J := Finset.disjoint_left.2 fun i hi hi' =>
    (hJ i hi').2.2 (List.mem_toFinset.1 hi)
  set I := (U.map Prod.fst).toFinset ∪ J with hI
  have hIM : I ⊂ Finset.Icc 1 M := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun i hi => ?_, fun h2 => ?_⟩
    · rcases Finset.mem_union.1 hi with hi | hi
      · exact h1 i (List.mem_toFinset.1 hi)
      · exact Finset.mem_Icc.2 ⟨(hJ i hi).1, (hJ i hi).2.1⟩
    · have h3 : j ∈ I := h2 ▸ Finset.mem_Icc.2 ⟨hj0, hjM⟩
      rcases Finset.mem_union.1 h3 with h3 | h3
      exacts [hjU (List.mem_toFinset.1 h3), hj h3]
  have hcard : I.card = U.length + J.card := by
    rw [hI, Finset.card_union_of_disjoint hdis, List.toFinset_card_of_nodup, List.length_map]
    exact (List.nodup_cons.1 hk.nodup).2.sublist (hU.map _)
  have h2 := hlim I (hJ0.mono Finset.subset_union_right) hIM (U.length + l) (by omega)
  have h3 := h.numOut_le (J := I) fun h0 => by simpa using hIM.1 h0
  have h4 := Finset.card_lt_card hIM
  rw [Nat.card_Icc] at h4
  have h5 : outer D (t ⁻¹' ((U.map Prod.fst).toFinset : Set ℕ)) ⊆ seen D t (numbers V) :=
    outer_subset_seen fun i hi => List.mem_cons_of_mem _ (List.map_subset _ hU.subset
      (List.mem_toFinset.1 hi))
  have h6 : outer D (t ⁻¹' I) ⊆ seen D t (numbers V) := by
    intro d hd
    rw [hI, Finset.coe_union, Set.preimage_union] at hd
    rcases hd with ⟨hd | hd, hd'⟩
    · exact h5 ⟨hd, fun h6 => hd' (Or.inl h6)⟩
    · exact hJo ⟨hd, fun h6 => hd' (Or.inr h6)⟩
  rw [hk.foldl_eq hU, Nat.zero_xor, ← hk.isNumbering.code_union h5 hJo, ← Set.preimage_union,
    ← Finset.coe_union, ← hI, hk.isNumbering.code_mod h6, Nat.mod_eq_of_lt (by omega)]
  · exact h2
  · exact Disjoint.preimage t (Finset.disjoint_coe.2 hdis)

/-- What lies in a hole between known parts. -/
theorem IsKnown.exists_content (h : IsTiling D t M) (hD : D.numPieces ≤ 1)
    (hk : IsKnown D t u w V) {l : List D.Dart} {L : List (List D.Dart)} (hl : l ≠ [])
    (hL : HasHoles D (t ⁻¹' numbers V) (l :: L)) (hout : ∀ d ∈ l, t (D.edge d).1 ∉ numbers V) :
    ∃ J : Finset ℕ, J.Nonempty ∧ (∀ j ∈ J, j ≤ M ∧ j ∉ numbers V) ∧
      outer D (t ⁻¹' J) ⊆ seen D t (numbers V) ∧ code D w (t ⁻¹' J) = (weights w l).sum ∧
        l.length ≤ 4 * J.card ∧ HasHoles D (t ⁻¹' (numbers V ∪ J)) L := by
  obtain ⟨d₀, l₀, hd₀⟩ := List.exists_cons_of_ne_nil hl
  have hlN : ∀ d ∈ l, t d.1 ∈ numbers V := fun d hd =>
    hL.fst_mem d (List.mem_flatten_of_mem List.mem_cons_self hd)
  have hX : (t ⁻¹' numbers V).Nonempty := ⟨d₀.1, hlN d₀ (hd₀ ▸ List.mem_cons_self)⟩
  obtain ⟨J, hJ, hJL, hJo, hJc⟩ := h.exists_content hD List.mem_cons_self hX hL hout
  have h1 : outer D (t ⁻¹' J) ⊆ seen D t (numbers V) := fun d hd =>
    ⟨fun h1 => hd.2 (show t (D.edge d).1 ∈ J from h1 ▸ hd.1), Or.inr (hlN _ ((hJo d).1 hd))⟩
  refine ⟨J, ?_, fun j hj => (hJ j hj).symm, h1, ?_, hJc, hJL⟩
  · rw [← Finset.card_pos]
    have := List.length_pos_of_ne_nil hl
    omega
  · have h2 : l.Nodup := hL.nodup.sublist (List.sublist_append_left _ _)
    have h3 : Function.Injective D.edge := fun a b h => by rw [← D.edge_edge a, h, D.edge_edge]
    rw [hk.isNumbering.code_eq_sum h1 (h2.map h3) fun d => ?_]
    · rw [weights, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun d _ => by
        rw [Function.comp_apply, hk.isNumbering.edge])
    · rw [hJo, List.mem_map]
      exact ⟨fun ⟨e, he, hd⟩ => by rwa [← hd, D.edge_edge], fun hd => ⟨_, hd, D.edge_edge d⟩⟩

/-- **What holds in all cases of a search holds for the diagram.** -/
theorem IsTiling.of_walk (h : IsTiling D t M) (hM1 : 1 < M) (hM : M ≤ 31) (hD : D.numPieces ≤ 1)
    (hu : D.IsRim (t ⁻¹' {0}) u) (hlim : IsBound D t M lim)
    {leaf : List (ℕ × List ℕ) → List (ℕ × List ℕ) → ℕ → Bool} {C : Prop}
    (hleaf : ∀ w V L q, IsKnown D t u w V → HasHoles D (t ⁻¹' numbers V) L →
      (∀ d ∈ L.flatten, t (D.edge d).1 ∉ numbers V) → (∀ l ∈ L, l ≠ []) →
        leaf (V.map fun v => image w v.2) (L.map (image w)) q = true → C)
    {n : ℕ} {L : List (List D.Dart)} {p : List ℕ} (hk : IsKnown D t u w V)
    (hL : HasHoles D (t ⁻¹' numbers V) L) (hout : ∀ d ∈ L.flatten, t (D.edge d).1 ∉ numbers V)
    (hne : ∀ l ∈ L, l ≠ []) (hp : walk lim M u.length leaf n (V.map fun v => image w v.2) V.length
      (code D w (t ⁻¹' numbers V)) (L.map (image w)) p ≠ []) : C := by
  induction n generalizing w V L p with
  | zero => exact absurd rfl hp
  | succ n ih =>
    cases p with
    | nil => exact absurd rfl hp
    | cons b q =>
      set i := Nat.land (Nat.shiftRight b 1) 7
      set a := Nat.land (Nat.shiftRight b 4) 31
      set k := V.length
      set P := V.map fun v => image w v.2
      set o := code D w (t ⁻¹' numbers V)
      set c := 128 ^ (u.length + 3 * k)
      set r := M - (k + 1)
      have h0 : walk lim M u.length leaf (n + 1) P k o (L.map (image w)) (b :: q) =
        (Nat.beq (Nat.land b 1) 0).rec
          (tests lim P k (Nat.land (Nat.shiftRight b 9) 15) (Nat.shiftRight b 13) fun T =>
            (((L.map (image w)).getD i (0, [])).2.drop a ++
              ((L.map (image w)).getD i (0, [])).2.take a).rec [] fun x v _ =>
                place T (fun e z R p => (Nat.ble ((o ^^^ z) % 127) (4 * r)).rec p
                    ((kills T r z R).rec
                      (walk lim M u.length leaf n ((z, e) :: P) (k + 1) (o ^^^ z) R p) p))
                  [c, 128 * c, 16384 * c] 0 0 v (((L.map (image w)).getD i (0, [])).1 - x) [x] x
                  ((L.map (image w)).eraseIdx i) q)
          ((leaf P (L.map (image w)) (b / 2)).rec [] q) := rfl
      rw [h0] at hp
      cases hb : Nat.beq (Nat.land b 1) 0 <;> rw [hb] at hp
      · obtain ⟨T, hT, hT'⟩ := exists_of_tests hp
        -- the open end and the part behind it
        rcases lt_or_ge i L.length with hi | hi
        swap
        · rw [show (L.map (image w)).getD i (0, []) = (0, []) by simp [hi]] at hT
          simp only [List.drop_nil, List.take_nil, List.append_nil] at hT
          exact absurd rfl hT
        have hget : (L.map (image w)).getD i (0, []) = image w L[i] := by simp [hi]
        have hrot : (weights w L[i]).drop a ++ (weights w L[i]).take a =
            weights w (L[i].drop a ++ L[i].take a) := by simp [weights]
        rw [hget] at hT
        simp only [image] at hT
        rw [hrot] at hT
        have hL1 : HasHoles D (t ⁻¹' numbers V) ((L[i].drop a ++ L[i].take a) :: L.eraseIdx i) :=
          (hL.perm (List.getElem_cons_eraseIdx_perm hi).symm).of_isRotated (by
            nth_rw 1 [← List.take_append_drop a L[i]]
            exact List.isRotated_append)
        have hsum : (weights w L[i]).sum = (weights w (L[i].drop a ++ L[i].take a)).sum := by
          rw [← hrot, List.sum_append, Nat.add_comm, ← List.sum_append, List.take_append_drop]
        have hout1 : ∀ d ∈ (L[i].drop a ++ L[i].take a) ++ (L.eraseIdx i).flatten,
            t (D.edge d).1 ∉ numbers V := fun d hd => hout d (by
          refine (List.getElem_cons_eraseIdx_perm hi).flatten.mem_iff.1 ?_
          rw [List.flatten_cons, List.mem_append]
          refine (List.mem_append.1 hd).imp_left fun h1 => ?_
          rw [← List.take_append_drop a L[i], List.mem_append]
          exact (List.mem_append.1 h1).symm)
        have hne1 : ∀ l ∈ L.eraseIdx i, l ≠ [] := fun l hl => hne l (List.mem_of_mem_eraseIdx hl)
        rw [hsum, List.eraseIdx_map] at hT
        generalize L[i].drop a ++ L[i].take a = l at hT hL1 hout1
        generalize L.eraseIdx i = L₁ at hT hL1 hout1 hne1
        cases l with
        | nil => exact absurd rfl hT
        | cons x l =>
          set N := numbers V with hN
          have hxN : t x.1 ∈ N := hL1.fst_mem x (by simp)
          set y := D.edge x with hy
          set j := t y.1 with hj
          have hjN : j ∉ N := hout1 x (by simp)
          have hj0 : 0 < j := Nat.pos_of_ne_zero fun h1 => hjN (h1 ▸ List.mem_cons_self)
          have hxy : D.edge y = x := D.edge_edge x
          obtain ⟨s, hs, hs3⟩ : ∃ s : List D.Dart, D.IsRim (t ⁻¹' {j}) (y :: s.reverse) ∧
              s.length = 3 := by
            obtain ⟨l₀, h1, h2⟩ := h.exists_isRim hj0 (h.le y.1)
            obtain ⟨s, hs⟩ := h1.exists_cons (x := y) rfl fun h3 => hjN (h3 ▸ hxy.symm ▸ hxN)
            refine ⟨s.reverse, ?_, ?_⟩
            · rw [List.reverse_reverse]
              exact h1.of_isRotated hs
            · have := hs.perm.length_eq
              simp at this ⊢
              omega
          obtain ⟨w', hw, hk', hnew⟩ := hk.exists_cons hu hjN hs hs3 (hxy.symm ▸ hxN)
          have hV' : numbers ((j, s.reverse ++ [y]) :: V) = insert j N := numbers_cons _ _
          have hseen : ∀ d ∈ (x :: l) ++ L₁.flatten, d ∈ seen D t N := by
            intro d hd
            have h1 : t d.1 ∈ N := hL1.fst_mem d (by simpa using hd)
            exact ⟨fun h2 => hout1 d hd (h2 ▸ h1), Or.inl h1⟩
          have hwl : ∀ l' : List D.Dart, (∀ d ∈ l', d ∈ seen D t N) →
              weights w l' = weights w' l' :=
            fun l' hl' => List.map_congr_left fun d hd => by rw [hw d (hl' d hd)]
          have hL2 := hL1.union (h.preconnected hj0 (h.le y.1)) hs rfl
            (Disjoint.preimage t (Set.disjoint_singleton_right.2 hjN))
          rw [← Set.preimage_union, Set.union_singleton, ← hV'] at hL2
          have e1 : weights w l = weights w' l := hwl l fun d hd => hseen d (by simp [hd])
          have e2 : (weights w (x :: l)).sum - 128 ^ w x = (weights w' l).sum := by
            rw [← e1]
            exact Nat.add_sub_cancel_left _ _
          have e3 : L₁.map (image w) = L₁.map (image w') := List.map_congr_left fun l' hl' => by
            rw [image, image, hwl l' fun d hd => hseen d
              (List.mem_append_right _ (List.mem_flatten_of_mem hl' hd))]
          have hT1 : place T (fun e z R p => (Nat.ble ((o ^^^ z) % 127) (4 * r)).rec p
              ((kills T r z R).rec
                (walk lim M u.length leaf n ((z, e) :: P) (k + 1) (o ^^^ z) R p) p))
              [c, 128 * c, 16384 * c] 0 (weights w' (l.take 0)).sum (weights w' l)
                (weights w' l).sum [128 ^ w x] (128 ^ w x) (L₁.map (image w')) q ≠ [] := by
            rw [← e3, ← e2, ← e1]
            exact hT
          -- the tests fail for parts that are there
          have hP : ∀ v ∈ V, image w v.2 = image w' v.2 := fun v hv => by
            rw [image, image, hwl v.2 fun d hd => ?_]
            have h1 := ((hk.isRim v hv).1.mem_iff d).1 hd
            have h2 : t d.1 = v.1 := h1.1
            exact ⟨fun h3 => h1.2 (h3.symm.trans h2), Or.inl (h2 ▸ List.mem_cons_of_mem _
              (List.mem_map_of_mem hv))⟩
          have hfalse : ∀ J : Finset ℕ, J.Nonempty → (∀ j ∈ J, j ≤ M ∧ j ∉ N) →
              outer D (t ⁻¹' J) ⊆ seen D t (numbers ((j, s.reverse ++ [y]) :: V)) →
              (∀ U : List (ℕ × List D.Dart), U.Sublist V → U = [] ∨ U.length < k →
                ∃ j, 0 < j ∧ j ≤ M ∧ j ∉ U.map Prod.fst ∧ j ∉ J) →
              ∀ m ≤ J.card, T (code D w' (t ⁻¹' J)) m = false := by
            intro J hJ hJN hJo hex m hm
            by_contra h1
            obtain ⟨U₀, hU₀, h2, h3⟩ := hT' _ m (Bool.eq_true_of_not_eq_false h1)
            obtain ⟨U, hU, rfl⟩ := List.sublist_map_iff.1 hU₀
            obtain ⟨j', h4, h5, h6, h7⟩ := hex U hU (by simpa using h2)
            have h8 := hk'.lim_lt h hM hlim (hU.trans (List.sublist_cons_self _ _)) (fun j hj =>
              ⟨Nat.pos_of_ne_zero fun h8 => (hJN j hj).2 (h8 ▸ List.mem_cons_self), (hJN j hj).1,
                fun h8 => (hJN j hj).2 (List.mem_cons_of_mem _ (List.map_subset _ hU.subset h8))⟩)
              hJo hJ h4 h5 h6 h7 hm
            rw [← List.map_congr_left fun v hv => hP v (hU.subset hv)] at h8
            rw [List.length_map] at h3
            exact h8.not_ge h3
          have hjV : ∀ U : List (ℕ × List D.Dart), U.Sublist V → j ∉ U.map Prod.fst :=
            fun U hU h1 => hjN (List.mem_cons_of_mem _ (List.map_subset _ hU.subset h1))
          have hN' : ∀ {j'}, j' ∉ numbers ((j, s.reverse ++ [y]) :: V) → j' ≠ j ∧ j' ∉ N := by
            intro j' h1
            rw [hV', Set.mem_insert_iff, not_or] at h1
            exact h1
          have hK : ∀ l L, HasHoles D (t ⁻¹' numbers ((j, s.reverse ++ [y]) :: V)) (l :: L) →
              (∀ d ∈ l, (D.edge d).1 ∉ t ⁻¹' numbers ((j, s.reverse ++ [y]) :: V)) → l ≠ [] →
                ∀ i ≤ l.length, T (weights w' l).sum (least i) = false := by
            intro l L h1 h2 h3 i hi
            obtain ⟨J, hJ, hJN, hJo, hJc, hJl, -⟩ := hk'.exists_content h hD h3 h1 h2
            rw [← hJc]
            refine hfalse J hJ (fun j hj => ⟨(hJN j hj).1, (hN' (hJN j hj).2).2⟩) hJo (fun U hU _ =>
              ⟨j, hj0, h.le y.1, hjV U hU, fun h4 => (hN' (hJN j h4).2).1 rfl⟩) _ ?_
            change (i + 3) / 4 ≤ _
            omega
          have hrim : ∀ d, t d.1 = j → t (D.edge d).1 ≠ j → d = y ∨ d ∈ s := fun d h1 h2 =>
            (List.mem_cons.1 ((hs.mem_iff d).2 ⟨h1, h2⟩)).imp_right List.mem_reverse.1
          have hsj : ∀ d ∈ s, t d.1 = j ∧ t (D.edge d).1 ≠ j := fun d hd =>
            (hs.mem_iff d).1 (List.mem_cons_of_mem _ (List.mem_reverse.2 hd))
          have hW : List.Forall₂ (fun d c =>
              (D.edge d).1 ∉ t ⁻¹' numbers ((j, s.reverse ++ [y]) :: V) → 128 ^ w' d = c) s
                [c, 128 * c, 16384 * c] := by
            obtain ⟨s1, s2, s3, rfl⟩ := List.length_eq_three.1 hs3
            refine .cons (fun h1 => ?_) (.cons (fun h1 => ?_) (.cons (fun h1 => ?_) .nil))
            · rw [show w' s1 = _ from hnew 0 (by simp) (hN' h1).2]
              rfl
            · rw [show w' s2 = _ from hnew 1 (by simp) (hN' h1).2, pow_succ']
            · rw [show w' s3 = _ from hnew 2 (by simp) (hN' h1).2, pow_add, Nat.mul_comm]
              rfl
          have hout2 : ∀ d ∈ l ++ L₁.flatten,
              (D.edge d).1 ∈ t ⁻¹' numbers ((j, s.reverse ++ [y]) :: V) → D.edge d ∈ s := by
            intro d hd h1
            have h2 : d ∈ ((x :: l) :: L₁).flatten := List.mem_cons_of_mem x hd
            have h3 := hL1.fst_mem d h2
            rw [hV'] at h1
            have h4 : t (D.edge d).1 = j := h1.resolve_right (hout1 d h2)
            refine (hrim _ h4 fun h5 => hjN ?_).resolve_left fun h5 => ?_
            · rw [← h5, D.edge_edge]
              exact h3
            · have h6 : d = x := by rw [← D.edge_edge d, h5, hxy]
              exact (List.nodup_cons.1 hL1.nodup).1 (h6 ▸ hd)
          obtain ⟨L₂, hL3, hout3, hne3, p', hp'⟩ := exists_of_place hk'.isNumbering.edge hK hW hL2
            (fun d hd h1 => (hsj d hd).2 (hsj _ h1).1) hout2 (by simp) hne1 hT1
          -- the codes of the new part and of the known parts
          have hwy : w' y = w x :=
            (hk'.isNumbering.edge x).trans (hw x (hseen x List.mem_cons_self))
          have f1 : weights w' s.reverse ++ [128 ^ w x] = weights w' (s.reverse ++ [y]) := by
            simp [weights, hwy]
          have f2 : 128 ^ w x + (weights w' s).sum = (weights w' (s.reverse ++ [y])).sum := by
            rw [← f1, List.sum_append, Nat.add_comm]
            simp [weights]
          have hjs : ({j} : Set ℕ) ⊆ numbers ((j, s.reverse ++ [y]) :: V) := by
            rw [hV']
            exact Set.singleton_subset_iff.2 (Set.mem_insert j N)
          have hNs : N ⊆ numbers ((j, s.reverse ++ [y]) :: V) := by
            rw [hV']
            exact Set.subset_insert j N
          have f3 : (weights w' (s.reverse ++ [y])).sum = code D w' (t ⁻¹' {j}) := by
            have h1 := (hk'.isRim _ List.mem_cons_self).1
            exact (hk'.isNumbering.code_eq_sum (outer_subset_seen hjs) h1.nodup h1.mem_iff).symm
          have f4 : o = code D w' (t ⁻¹' N) :=
            (code_congr fun d hd => hw d (outer_subset_seen subset_rfl hd)).symm
          have f5 : o ^^^ (weights w' (s.reverse ++ [y])).sum =
              code D w' (t ⁻¹' numbers ((j, s.reverse ++ [y]) :: V)) := by
            rw [f3, f4, ← hk'.isNumbering.code_union (outer_subset_seen hNs) (outer_subset_seen hjs)
              (Disjoint.preimage t (Set.disjoint_singleton_right.2 hjN)), ← Set.preimage_union,
              Set.union_singleton, hV']
          simp only [f1, f2, f5] at hp'
          set V' := (j, s.reverse ++ [y]) :: V
          -- the parts that are not known yet
          have hV'M : (V'.map Prod.fst).toFinset ⊆ Finset.Icc 1 M := fun i hi =>
            hk'.mem_Icc h (List.mem_toFinset.1 hi)
          have hV'c : (V'.map Prod.fst).toFinset.card = k + 1 := by
            rw [List.toFinset_card_of_nodup (List.nodup_cons.1 hk'.nodup).2, List.length_map]
            rfl
          have hkM : k + 1 ≤ M := by simpa [hV'c] using Finset.card_le_card hV'M
          set J₀ := Finset.Icc 1 M \ (V'.map Prod.fst).toFinset
          have hJ₀ : J₀.card = r := by
            rw [Finset.card_sdiff_of_subset hV'M, hV'c, Nat.card_Icc, Nat.add_sub_cancel]
          have hJ₀' : ∀ i ≤ M, i ∈ J₀ ↔ i ∉ numbers V' := fun i hi => by
            simp only [J₀, numbers, Finset.mem_sdiff, Finset.mem_Icc, List.mem_toFinset,
              Set.mem_ofPred_eq, List.mem_cons, not_or]
            exact and_congr_left fun _ => ⟨fun h1 => by omega, fun h1 => ⟨by omega, hi⟩⟩
          have g1 : Nat.ble (code D w' (t ⁻¹' numbers V') % 127) (4 * r) = true := by
            refine Nat.ble_eq_true_of_le ?_
            rw [hk'.isNumbering.code_mod (outer_subset_seen subset_rfl), ← D.numOut_compl,
              show (t ⁻¹' numbers V')ᶜ = t ⁻¹' J₀ from Set.ext fun c => (hJ₀' _ (h.le c)).symm,
              ← hJ₀]
            exact (Nat.mod_le _ _).trans (h.numOut_le fun h1 =>
              (hJ₀' 0 (Nat.zero_le M)).1 h1 List.mem_cons_self)
          have g2 : kills T r (weights w' (s.reverse ++ [y])).sum (L₂.map (image w')) = false := by
            by_contra h1
            have hjJ : ∀ i ∈ ({j} : Finset ℕ), i ≤ M ∧ i ∉ N := fun i hi => by
              rw [Finset.mem_singleton.1 hi]
              exact ⟨h.le y.1, hjN⟩
            rcases of_kills (Bool.eq_true_of_not_eq_false h1) with
              h2 | ⟨s₀, h2, h3⟩ | ⟨h2, s₀, h3, h4⟩
            · rw [f3, ← Finset.coe_singleton, hfalse {j} (Finset.singleton_nonempty j) hjJ (by
                rw [Finset.coe_singleton]
                exact outer_subset_seen hjs) (fun U hU hU' => ?_) 1 (by simp)] at h2
              · exact Bool.false_ne_true h2
              obtain ⟨j', h3, h4⟩ := Finset.exists_mem_notMem_of_card_lt_card
                (s := insert j (U.map Prod.fst).toFinset) (t := Finset.Icc 1 M) (by
                  have h3 := Finset.card_insert_le j (U.map Prod.fst).toFinset
                  have h4 := List.toFinset_card_le (U.map Prod.fst)
                  rw [List.length_map] at h4
                  rw [Nat.card_Icc]
                  rcases hU' with rfl | hU'
                  · simpa using hM1
                  · omega)
              rw [Finset.mem_insert, List.mem_toFinset, not_or] at h4
              exact ⟨j', (Finset.mem_Icc.1 h3).1, (Finset.mem_Icc.1 h3).2, h4.2,
                by simpa using h4.1⟩
            · obtain ⟨l₂, h4, rfl⟩ : ∃ l₂, L₂ = [l₂] ∧ image w' l₂ = s₀ := by
                simpa [List.map_eq_singleton_iff] using h2
              subst h4
              obtain ⟨J, hJ, hJN, hJo, hJc, -, hJL⟩ := hk'.exists_content h hD
                (hne3 l₂ List.mem_cons_self) hL3 fun d hd => hout3 d (by simpa using hd)
              refine Bool.false_ne_true ((hfalse J hJ
                (fun i hi => ⟨(hJN i hi).1, (hN' (hJN i hi).2).2⟩) hJo (fun U hU _ =>
                  ⟨j, hj0, h.le y.1, hjV U hU, fun h4 => (hN' (hJN j h4).2).1 rfl⟩)
                r ?_).symm.trans (hJc ▸ h3))
              rw [← hJ₀]
              refine Finset.card_le_card fun i hi => ?_
              have h4 := Finset.mem_Icc.1 (Finset.mem_sdiff.1 hi).1
              obtain ⟨l₀, h5, h6⟩ := h.exists_isRim h4.1 h4.2
              obtain ⟨d, l', hl'⟩ := List.exists_cons_of_length_eq_add_one h6
              have h7 : t d.1 = i := ((h5.mem_iff d).1 (hl' ▸ List.mem_cons_self)).1
              have h8 := hJL.mem_of_flatten_eq_nil rfl hD ⟨x.1, Or.inl (hNs hxN)⟩ d.1
              exact h7 ▸ h8.resolve_left (h7 ▸ (hJ₀' i h4.2).1 hi)
            · obtain ⟨l₂, h5, rfl⟩ := List.mem_map.1 h3
              have h6 := List.perm_cons_erase h5
              obtain ⟨J, hJ, hJN, hJo, hJc, hJl, hJL⟩ := hk'.exists_content h hD
                (hne3 l₂ h5) (hL3.perm h6) fun d hd => hout3 d (List.mem_flatten_of_mem h5 hd)
              have hjJ' : j ∉ J := fun h7 => (hN' (hJN j h7).2).1 rfl
              obtain ⟨l₃, L₃, h7⟩ : ∃ l₃ L₃, L₂.erase l₂ = l₃ :: L₃ := by
                refine List.exists_cons_of_ne_nil fun h7 => ?_
                rw [List.length_map, h6.length_eq, h7] at h2
                exact absurd h2 (by simp)
              have h8 : l₃ ∈ L₂ := List.mem_of_mem_erase (h7 ▸ List.mem_cons_self)
              obtain ⟨d, l₄, h9⟩ := List.exists_cons_of_ne_nil (hne3 l₃ h8)
              have hd : d ∈ l₃ := h9 ▸ List.mem_cons_self
              have hd' := hout3 d (List.mem_flatten_of_mem h8 hd)
              have hdJ : t (D.edge d).1 ∉ J := fun h10 => hd' (hL3.fst_mem _
                (List.mem_flatten_of_mem h8 (hJL.edge_mem (h7 ▸ List.mem_cons_self) hd
                  (Or.inr h10))))
              have e4 : t ⁻¹' ((insert j J : Finset ℕ) : Set ℕ) = t ⁻¹' {j} ∪ t ⁻¹' J := by
                rw [Finset.coe_insert, ← Set.singleton_union, Set.preimage_union]
              have hd0 : ∀ i ∈ numbers V', t (D.edge d).1 ≠ i := by
                rintro i hi rfl
                exact hd' hi
              have e5 := hfalse (insert j J) (Finset.insert_nonempty j J) (fun i hi => by
                  rcases Finset.mem_insert.1 hi with rfl | hi
                  · exact ⟨h.le y.1, hjN⟩
                  · exact ⟨(hJN i hi).1, (hN' (hJN i hi).2).2⟩) (by
                  rw [e4]
                  rintro d ⟨h10 | h10, h11⟩
                  · exact outer_subset_seen hjs ⟨h10, fun h12 => h11 (Or.inl h12)⟩
                  · exact hJo ⟨h10, fun h12 => h11 (Or.inr h12)⟩)
                (fun U hU _ => ⟨t (D.edge d).1, Nat.pos_of_ne_zero (hd0 0 List.mem_cons_self),
                  h.le _, fun h10 => hd0 _ (hNs (List.mem_cons_of_mem _
                    (List.map_subset _ hU.subset h10))) rfl,
                  fun h10 => (Finset.mem_insert.1 h10).elim (hd0 j (hjs rfl)) hdJ⟩)
                (least ((image w' l₂).1 % 127) + 1) (by
                  rw [Finset.card_insert_of_notMem hjJ', image, sum_weights_mod]
                  have := Nat.mod_le l₂.length 127
                  change (l₂.length % 127 + 3) / 4 + 1 ≤ _
                  omega)
              rw [e4, hk'.isNumbering.code_union (outer_subset_seen hjs) hJo (Disjoint.preimage t
                (Set.disjoint_singleton_left.2 hjJ')), ← f3, hJc] at e5
              exact Bool.false_ne_true (e5.symm.trans h4)
          rw [g1, g2] at hp'
          refine ih hk' hL3 hout3 hne3 (p := p') ?_
          rw [show V'.map (fun v => image w' v.2) = _ :: P from ?_]
          · exact hp'
          · exact congrArg (_ :: ·) (List.map_congr_left fun v hv => (hP v hv).symm)
      · cases hl : leaf P (L.map (image w)) (b / 2) <;> rw [hl] at hp
        · exact absurd rfl hp
        · exact hleaf w V L _ hk hL hout hne hl

/-- The search starts with the arcs at the part `0`. -/
theorem IsTiling.exists_isKnown (hu : D.IsRim (t ⁻¹' {0}) u) : ∃ w, IsKnown D t u w [] := by
  classical
  have hedge : ∀ {d}, d ∈ u → D.edge d ∉ u := fun hd hd' =>
    ((hu.mem_iff _).1 hd).2 ((hu.mem_iff _).1 hd').1
  set w : D.Dart → ℕ := fun d => if d ∈ u then u.idxOf d else u.idxOf (D.edge d)
  have h1 : ∀ {d}, d ∈ u → w d = u.idxOf d := fun hd => if_pos hd
  have h2 : ∀ d, w (D.edge d) = w d := by
    intro d
    by_cases hd : d ∈ u
    · rw [h1 hd]
      exact (if_neg (hedge hd)).trans (by rw [D.edge_edge])
    by_cases hd' : D.edge d ∈ u
    · rw [h1 hd']
      exact (if_neg hd).symm
    · simp only [w, if_neg hd, if_neg hd', D.edge_edge]
      rw [List.idxOf_of_notMem hd, List.idxOf_of_notMem hd']
  have h3 : ∀ d ∈ seen D t (numbers (D := D) []), d ∈ u ∨ D.edge d ∈ u := by
    rintro d ⟨h3, h4⟩
    simp only [numbers, List.map_nil, List.mem_singleton, Set.mem_ofPred_eq] at h4
    refine h4.imp (fun h5 => (hu.mem_iff d).2 ⟨h5, fun h6 => h3 (h5.trans ?_)⟩) fun h5 =>
      (hu.mem_iff _).2 ⟨h5, fun h6 => h3 ?_⟩
    · exact Eq.symm h6
    · rw [D.edge_edge] at h6
      exact Eq.trans h6 h5.symm
  have key : ∀ {d e}, d ∈ u → e ∈ u → w e = w d → e = d := fun hd he h => by
    rw [h1 hd, h1 he] at h
    exact (List.idxOf_inj he).1 h
  refine ⟨w, by simp, by simp, ⟨h2, fun d hd e he h => ?_⟩, fun d hd => ?_, ?_⟩
  · rcases h3 d hd with h4 | h4 <;> rcases h3 e he with h5 | h5
    · exact Or.inl (key h4 h5 h)
    · exact Or.inr (by rw [← key h4 h5 ((h2 e).trans h), D.edge_edge])
    · exact Or.inr (key h4 h5 (h.trans (h2 d).symm))
    · exact Or.inl (by rw [← D.edge_edge e, key h4 h5 ((h2 e).trans (h.trans (h2 d).symm)),
        D.edge_edge])
  · rw [List.length_nil, Nat.mul_zero, Nat.add_zero]
    rcases h3 d hd with h4 | h4
    · exact h1 h4 ▸ List.idxOf_lt_length_iff.2 h4
    · rw [← h2, h1 h4]
      exact List.idxOf_lt_length_iff.2 h4
  · refine List.ext_getElem (by simp) fun i hi hi' => ?_
    rw [List.getElem_map, List.getElem_range, h1 (List.getElem_mem _), hu.nodup.idxOf_getElem]

/-- A search from a state on in which the diagram is. -/
theorem IsTiling.of_run_of_isKnown (h : IsTiling D t M) (hM1 : 1 < M) (hM : M ≤ 31)
    (hD : D.numPieces ≤ 1) (hu : D.IsRim (t ⁻¹' {0}) u) (hlim : IsBound D t M lim)
    {leaf : List (ℕ × List ℕ) → List (ℕ × List ℕ) → ℕ → Bool} {C : Prop}
    (hleaf : ∀ w V L q, IsKnown D t u w V → HasHoles D (t ⁻¹' numbers V) L →
      (∀ d ∈ L.flatten, t (D.edge d).1 ∉ numbers V) → (∀ l ∈ L, l ≠ []) →
        leaf (V.map fun v => image w v.2) (L.map (image w)) q = true → C)
    {L : List (List D.Dart)} {P H : List (List ℕ)} {p : List ℕ} (hk : IsKnown D t u w V)
    (hL : HasHoles D (t ⁻¹' numbers V) L) (hout : ∀ d ∈ L.flatten, t (D.edge d).1 ∉ numbers V)
    (hne : ∀ l ∈ L, l ≠ []) (hP : V.map (fun v => image w v.2) = P.map arcs)
    (hH : L.map (image w) = H.map arcs) (hp : run lim M u.length leaf P H p = true) : C := by
  refine h.of_walk hM1 hM hD hu hlim hleaf (n := M + 2) (p := p) hk hL hout hne fun h1 => ?_
  have h2 : P.length = V.length := by simpa using (congrArg List.length hP).symm
  have h3 : (arcs (List.range u.length)).1 = code D w (t ⁻¹' {0}) := by
    rw [hk.isNumbering.code_eq_sum (outer_subset_seen (Set.singleton_subset_iff.2
      List.mem_cons_self)) hu.nodup hu.mem_iff, ← hk.map_eq, arcs, List.map_map]
    rfl
  have h4 : code D w (t ⁻¹' numbers V) =
      (P.map arcs).foldl (fun A s => Nat.xor A s.1) (arcs (List.range u.length)).1 := by
    have h5 := hk.foldl_eq (List.Sublist.refl V) (code D w (t ⁻¹' {0}))
    have h6 : ((V.map Prod.fst).toFinset : Set ℕ) ⊆ numbers V := fun i hi =>
      List.mem_cons_of_mem _ (List.mem_toFinset.1 hi)
    rw [← hk.isNumbering.code_union (outer_subset_seen (Set.singleton_subset_iff.2
      List.mem_cons_self)) (outer_subset_seen h6) (Disjoint.preimage t
        (Set.disjoint_singleton_left.2 fun h7 =>
          (List.nodup_cons.1 hk.nodup).1 (List.mem_toFinset.1 h7))), ← Set.preimage_union] at h5
    rw [h3, ← hP]
    refine Eq.trans ?_ h5.symm
    congr 2
    ext i
    simp [numbers]
  rw [hP, hH, ← h2, h4] at h1
  have h5 : run lim M u.length leaf P H p = (walk lim M u.length leaf (M + 2) (P.map arcs) P.length
    ((P.map arcs).foldl (fun A s => Nat.xor A s.1) (arcs (List.range u.length)).1) (H.map arcs)
      p).rec false fun _ _ _ => true := rfl
  rw [h5, h1] at hp
  exact Bool.false_ne_true hp

/-- **What holds in all cases of a search holds for the diagram.**  The search may break off at some
states `X`, from which there are other searches. -/
theorem IsTiling.of_run (h : IsTiling D t M) (hM1 : 1 < M) (hM : M ≤ 31) (hD : D.numPieces ≤ 1)
    (hS : ((SimpleGraph.fromRel D.Adj).induce (t ⁻¹' {0})).Preconnected)
    (hu : D.IsRim (t ⁻¹' {0}) u) (hu0 : u ≠ []) (hlim : IsBound D t M lim)
    {leaf : List (ℕ × List ℕ) → ℕ → Bool} {C : Prop} (hleaf : ∀ w V q, IsKnown D t u w V →
      leaf (V.map fun v => image w v.2) q = true → C) {X : List (List (List ℕ) × List (List ℕ))}
    (hX : ∀ x ∈ X, ∃ p, run lim M u.length (fun P _ => leaf P) x.1 x.2 p = true) {p : List ℕ}
    (hp : run lim M u.length (resume X leaf) [] [List.range u.length] p = true) : C := by
  obtain ⟨w, hw⟩ := IsTiling.exists_isKnown hu
  have h1 : numbers (D := D) [] = {0} := by
    ext i
    simp [numbers]
  refine h.of_run_of_isKnown hM1 hM hD hu hlim (fun w V L q hk hL hout hne hq => ?_) hw (L := [u])
    (by rw [h1]; exact hasHoles_of_isRim hS hu) (fun d hd => ?_) (by simpa) rfl ?_ hp
  · unfold resume at hq
    cases h2 : Nat.land q 1 <;> rw [h2] at hq
    · exact hleaf w V _ hk hq
    · obtain ⟨x, hx, h3⟩ := List.any_eq_true.1 hq
      obtain ⟨h4, h5⟩ := Prod.ext_iff.1 (eq_of_beq h3)
      obtain ⟨p, hp⟩ := hX x hx
      exact h.of_run_of_isKnown hM1 hM hD hu hlim (fun w V L q hk _ _ _ => hleaf w V q hk) hk hL
        hout hne h4 h5 hp
  · rw [h1]
    exact ((hu.mem_iff d).1 (by simpa using hd)).2
  · rw [List.map_singleton, List.map_singleton, ← hw.map_eq, arcs, image, weights, List.map_map]
    rfl

end RefinedNotions
