/-
Counts of side pairs that are even in every band decompose.
-/
import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.FiniteOverCenter

/-!
# Even counts decompose

Read a count of side pairs as the transitions of closed walks: a walk enters a band at a side,
leaves it at the other, and the pair joins this side to the next one at which it enters.  If the
count splits off no balanced part, it is one closed walk which passes no side twice.  So if all
band counts are even, every band passed is passed once in each direction; then a band whose two
passages are nearest encloses a passage whose return lies outside, and the four arcs between
these passages give two balanced parts.  Hence the diagrams whose counts are odd in some band
generate all diagrams.

## Main results

* `Canon.ChordCalculus.exists_balanced_part_of_even`: an even count splits;
* `Canon.ChordCalculus.Rules.val_mem_of_odd`: connected diagrams odd in some band generate.
-/

namespace Canon.ChordCalculus

open Multiset

variable {β : Type*}

/-- The other side of the band of a side. -/
def across (s : β × Bool) : β × Bool := (s.1, !s.2)

/-- The other side of the other side is the side. -/
@[simp] lemma across_across (s : β × Bool) : across (across s) = s := by simp [across]

/-- The transitions of a walk given by the sides at which it enters bands. -/
def walkPairs : List (β × Bool) → Multiset (Sym2 (β × Bool))
  | [] => 0
  | [_] => 0
  | a :: b :: L => s(across a, b) ::ₘ walkPairs (b :: L)

/-- A walk of one passage has no transition. -/
@[simp] lemma walkPairs_singleton (a : β × Bool) : walkPairs [a] = 0 := rfl

/-- The first transition of a walk. -/
@[simp] lemma walkPairs_cons_cons (a b : β × Bool) (L : List (β × Bool)) :
    walkPairs (a :: b :: L) = s(across a, b) ::ₘ walkPairs (b :: L) := rfl

/-- A walk cut at one of its passages. -/
lemma walkPairs_append (x : β × Bool) (L' : List (β × Bool)) :
    ∀ L : List (β × Bool),
      walkPairs (L ++ x :: L') = walkPairs (L ++ [x]) + walkPairs (x :: L')
  | [] => by simp
  | [a] => by simp [singleton_add]
  | a :: b :: L => by
    simpa [cons_add] using congrArg (s(across a, b) ::ₘ ·) (walkPairs_append x L' (b :: L))

/-- A walk cut at two of its passages. -/
lemma walkPairs_append₂ (x y : β × Bool) (A B C : List (β × Bool)) :
    walkPairs (A ++ x :: (B ++ y :: C)) =
      walkPairs (A ++ [x]) + (walkPairs (x :: B ++ [y]) + walkPairs (y :: C)) := by
  rw [walkPairs_append x (B ++ y :: C) A,
    show x :: (B ++ y :: C) = (x :: B) ++ y :: C from rfl, walkPairs_append y C (x :: B)]

/-- The number of transitions of a walk. -/
lemma card_walkPairs : ∀ L : List (β × Bool), card (walkPairs L) = L.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: L => by simp [card_walkPairs (b :: L)]

/-- The excess of the first side of a band over its second in a count. -/
noncomputable def excess (m : Multiset (Sym2 (β × Bool))) (b : β) : ℤ :=
  sideDegree m (b, false) - sideDegree m (b, true)

/-- A count is balanced exactly when it has no excess. -/
lemma isBalanced_iff_excess (m : Multiset (Sym2 (β × Bool))) :
    IsBalanced m ↔ ∀ b, excess m b = 0 :=
  forall_congr' fun _ => by rw [excess]; omega

/-- The excess is additive. -/
lemma excess_add (m m' : Multiset (Sym2 (β × Bool))) (b : β) :
    excess (m + m') b = excess m b + excess m' b := by
  simp only [excess, sideDegree_add]
  push_cast
  ring

open Classical in
/-- The sign with which a side counts in the excess of a band. -/
noncomputable def sideSign (s : β × Bool) (b : β) : ℤ :=
  if s.1 = b then bif s.2 then -1 else 1 else 0

/-- The two sides of a band count with opposite signs. -/
lemma sideSign_across (s : β × Bool) (b : β) : sideSign (across s) b = -sideSign s b := by
  obtain ⟨c, e⟩ := s
  unfold sideSign across
  split_ifs <;> cases e <;> simp

open Classical in
/-- The side degrees of a walk without turns count its arrivals and its departures. -/
lemma sideDegree_walkPairs (s : β × Bool) :
    ∀ L : List (β × Bool), (∀ z ∈ walkPairs L, ¬z.IsDiag) →
      sideDegree (walkPairs L) s = L.dropLast.count (across s) + L.tail.count s
  | [], _ => by simp [walkPairs, sideDegree]
  | [_], _ => by simp [sideDegree]
  | a :: b :: L, h => by
    have hab : across a ≠ b := fun e => h s(across a, b) (by simp) e
    have ih := sideDegree_walkPairs s (b :: L) fun z hz => h z (by simp [hz])
    have ha : a = across s ↔ s = across a :=
      ⟨fun e => by simp [e], fun e => by simp [e]⟩
    simp only [sideDegree, walkPairs_cons_cons, countP_cons, Sym2.mem_iff,
      List.dropLast_cons_cons, List.tail_cons, List.count_cons, beq_iff_eq] at ih ⊢
    rw [ih]
    by_cases h1 : s = across a
    · subst h1
      simp only [hab, or_false, if_true, across_across, if_neg (Ne.symm hab)]
      omega
    · by_cases h2 : s = b
      · subst h2
        simp only [h1, or_true, if_true, ha, if_false]
        omega
      · simp only [h1, h2, or_false, if_false, ha, if_neg (Ne.symm h2)]
        omega

/-- The excess of one transition. -/
lemma excess_pair {u v : β × Bool} (h : u ≠ v) (b : β) :
    excess {s(u, v)} b = sideSign u b + sideSign v b := by
  classical
  obtain ⟨c, e⟩ := u
  obtain ⟨d, f⟩ := v
  simp only [excess, sideDegree, sideSign, ← cons_zero, countP_cons, countP_zero, Sym2.mem_iff,
    Prod.mk.injEq, ne_eq] at h ⊢
  cases e <;> cases f <;> by_cases hc : c = b <;> by_cases hd : d = b <;>
    simp_all [eq_comm]

/-- A walk without turns has the excess of its end minus its start. -/
lemma excess_walkPairs (b : β) :
    ∀ (L : List (β × Bool)) (a z : β × Bool), (∀ p ∈ walkPairs (a :: L ++ [z]), ¬p.IsDiag) →
      excess (walkPairs (a :: L ++ [z])) b = sideSign z b - sideSign a b
  | [], a, z, h => by
    rw [show walkPairs ([a] ++ [z]) = {s(across a, z)} by simp,
      excess_pair (fun e => h s(across a, z) (by simp) e), sideSign_across]
    ring
  | c :: L, a, z, h => by
    have hc : across a ≠ c := fun e => h s(across a, c) (by simp) e
    rw [show walkPairs (a :: (c :: L) ++ [z]) = {s(across a, c)} + walkPairs (c :: L ++ [z]) by
        simp [singleton_add], excess_add, excess_pair hc,
      excess_walkPairs b L c z fun p hp => h p (by simp at hp ⊢; exact .inr hp), sideSign_across]
    ring

/-- In a count that splits off no balanced part, a closed walk uses every pair. -/
lemma exists_closed_walk {m : Multiset (Sym2 (β × Bool))} (hm : m ≠ 0) (hb : IsBalanced m)
    (hd : ∀ z ∈ m, ¬z.IsDiag) (hind : ∀ t ≤ m, IsBalanced t → t = 0 ∨ t = m) :
    ∃ (a : β × Bool) (X : List (β × Bool)), walkPairs (a :: X ++ [a]) = m := by
  classical
  have hlen : ∀ (a : β × Bool) X z, walkPairs (a :: X ++ [z]) ≤ m → X.length < card m :=
    fun a X z h => by
      have := card_le_card h
      rw [card_walkPairs] at this
      simp at this
      omega
  by_contra hno
  have grow : ∀ n, ∃ a X z, walkPairs (a :: X ++ [z]) ≤ m ∧ X.length = n := by
    intro n
    induction n with
    | zero =>
      obtain ⟨p, hp⟩ := exists_mem_of_ne_zero hm
      induction p using Sym2.ind with | h u v => ?_
      exact ⟨across u, [], v, by simpa using hp, rfl⟩
    | succ n ih =>
      obtain ⟨a, X, z, hle, hn⟩ := ih
      obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.1 hle
      have hdw : ∀ p ∈ walkPairs (a :: X ++ [z]), ¬p.IsDiag := fun p hp =>
        hd p (mem_of_le hle hp)
      have hza : z ≠ a := fun e => by
        subst e
        refine hno ⟨z, X, (hind _ hle ((isBalanced_iff_excess _).2 fun b => ?_)).resolve_left ?_⟩
        · rw [excess_walkPairs b X z z hdw, sub_self]
        · rw [← card_eq_zero, card_walkPairs]; simp
      -- some further pair leaves by the other side of the last passage
      have hex := (isBalanced_iff_excess _).1 hb z.1
      rw [hR, excess_add, excess_walkPairs z.1 X a z hdw] at hex
      have hpos : 0 < sideDegree R (across z) := by
        obtain ⟨c, e⟩ := z
        obtain ⟨c', e'⟩ := a
        simp only [ne_eq, Prod.mk.injEq] at hza
        cases e <;> cases e' <;> by_cases h : c' = c <;>
          simp [excess, sideSign, across, h, eq_comm] at hex hza ⊢ <;> omega
      obtain ⟨p, hpR, hpz⟩ := countP_pos.1 hpos
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hpz
      refine ⟨a, X ++ [z], y, ?_, by simp [hn]⟩
      rw [show a :: (X ++ [z]) ++ [y] = (a :: X) ++ z :: [y] by simp, walkPairs_append, hR]
      exact Multiset.add_le_add_left (by simpa using hpR)
  obtain ⟨a, X, z, hle, hn⟩ := grow (card m)
  exact (hlen a X z hle).ne hn

/-- Passages at indices `i < k` cut a list. -/
lemma exists_split {α : Type*} (l : List α) {i k : ℕ} (hik : i < k) (hk : k < l.length) :
    ∃ A B C, l = A ++ l[i] :: B ++ l[k] :: C ∧ A.length = i ∧ B.length = k - i - 1 := by
  refine ⟨l.take i, (l.drop (i + 1)).take (k - i - 1), l.drop (k + 1), ?_, by simp; omega,
    by simp; omega⟩
  conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons (by omega : i < l.length)]
  rw [List.append_assoc, List.cons_append]
  congr 2
  conv_lhs => rw [← List.take_append_drop (k - i - 1) (l.drop (i + 1))]
  rw [List.drop_drop, show i + 1 + (k - i - 1) = k by omega, List.drop_eq_getElem_cons hk]

/-- **Even counts split.** A balanced count without turns, not empty and even in every band, has
a balanced part other than itself and the empty one. -/
theorem exists_balanced_part_of_even {m : Multiset (Sym2 (β × Bool))} (hm : m ≠ 0)
    (hb : IsBalanced m) (hd : ∀ z ∈ m, ¬z.IsDiag)
    (heven : ∀ b, Even (sideDegree m (b, false))) :
    ∃ t ≤ m, IsBalanced t ∧ t ≠ 0 ∧ t ≠ m := by
  classical
  by_contra hcon
  have hind : ∀ t ≤ m, IsBalanced t → t = 0 ∨ t = m := fun t h1 h2 => by
    by_contra h
    rw [not_or] at h
    exact hcon ⟨t, h1, h2, h.1, h.2⟩
  obtain ⟨a, X, hL⟩ := exists_closed_walk hm hb hd hind
  set w := a :: X with hw
  -- two parts that are not empty cannot have excess zero
  have key : ∀ t u : Multiset (Sym2 (β × Bool)), t + u = m → 0 < card t → 0 < card u →
      (∀ b, excess t b = 0) → False := fun t u htu ht hu he => by
    rcases hind t (htu ▸ le_add_right t u) ((isBalanced_iff_excess t).2 he) with rfl | rfl
    · simp at ht
    · have := congrArg card htu
      rw [card_add] at this
      omega
  have hdiag : ∀ {A : Multiset (Sym2 (β × Bool))}, A ≤ m → ∀ p ∈ A, ¬p.IsDiag :=
    fun h p hp => hd p (mem_of_le h hp)
  -- no side is passed twice
  have hnd : w.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    rintro ⟨i, hi⟩ ⟨k, hk⟩ heq
    by_contra hne
    wlog hik : i < k generalizing i k
    · refine this k hk i hi heq.symm (Ne.symm hne) ?_
      have : i ≠ k := fun e => hne (Fin.ext e)
      omega
    obtain ⟨A, B, C, hsplit, -, -⟩ := exists_split w hik hk
    simp only at heq
    rw [← heq] at hsplit
    set x := w[i]
    have hsum : walkPairs (x :: B ++ [x]) + (walkPairs (A ++ [x]) + walkPairs (x :: C ++ [a])) =
        m := by
      rw [← hL, show w ++ [a] = A ++ x :: (B ++ x :: (C ++ [a])) by rw [hsplit]; simp,
        walkPairs_append₂]
      exact add_left_comm _ _ _
    refine key _ _ hsum (by rw [card_walkPairs]; simp)
      (by rw [card_add, card_walkPairs, card_walkPairs]; simp) fun b => ?_
    rw [excess_walkPairs b B x x (hdiag (hsum ▸ le_add_right _ _)), sub_self]
  -- both sides of every band passed are passed
  have hflip : ∀ x ∈ w, across x ∈ w := by
    intro x hx
    have htail : ∀ y : β × Bool, (w ++ [a]).tail.count y = w.count y := fun y => by
      simp [hw, List.count_cons]
    have h := sideDegree_walkPairs (x.1, false) (w ++ [a]) (hL.symm ▸ hd)
    rw [hL, List.dropLast_concat, htail] at h
    have he := heven x.1
    rw [h] at he
    have h1 : w.count x = 1 := List.count_eq_one_of_mem hnd hx
    rw [← List.count_pos_iff]
    obtain ⟨c, e⟩ := x
    cases e <;> simp only [across, Bool.not_false, Bool.not_true] at h1 he ⊢ <;>
      obtain ⟨j, hj⟩ := he <;> omega
  -- the nearest pair of passages of one band
  have hex : ∃ d i j : ℕ, ∃ (hi : i < w.length) (hj : j < w.length),
      i + d = j ∧ 0 < d ∧ w[j] = across w[i] := by
    obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.1 (hflip a List.mem_cons_self)
    refine ⟨j, 0, j, by simp [hw], hj, by omega, Nat.pos_of_ne_zero fun h0 => ?_, by
      rw [hja]; simp [hw]⟩
    subst h0
    simp [hw, across, Prod.ext_iff] at hja
  obtain ⟨i, j, hi, hj, hij, hpos, hwj⟩ := Nat.find_spec hex
  have hmin := fun {d : ℕ} => Nat.find_min hex (m := d)
  set d := Nat.find hex
  obtain ⟨l, hl, hwl⟩ := List.mem_iff_getElem.1 (hflip _ (List.getElem_mem (show i + 1 < w.length
    by omega)))
  rcases eq_or_ne d 1 with hd1 | hd1
  · -- adjacent passages make a turn
    obtain rfl : j = i + 1 := by omega
    have hk : i + 1 < w.length := hj
    obtain ⟨A, B, C, hsplit, -, hB⟩ := exists_split w (show i < i + 1 by omega) hk
    obtain rfl : B = [] := List.length_eq_zero_iff.1 (by omega)
    refine hd s(across w[i], w[i + 1]) ?_ ?_
    · rw [← hL, show w ++ [a] = A ++ w[i] :: (w[i + 1] :: (C ++ [a])) by
        conv_lhs => rw [hsplit]
        simp, walkPairs_append]
      simp
    · simp [Sym2.mk_isDiag_iff, ← hwj]
  have hk : i + 1 < j := by omega
  have hl_out : l < i ∨ j < l := by
    by_contra h
    have h' : i ≤ l ∧ l ≤ j := by omega
    have hli : l ≠ i := fun e => by
      subst e
      have e1 : across (across w[l + 1]) = across w[l] := congrArg across hwl.symm
      rw [across_across, ← hwj] at e1
      have := (List.Nodup.getElem_inj_iff hnd).1 e1
      omega
    have hlj : l ≠ j := fun e => by
      subst e
      have e1 : w[i + 1] = w[i] := by
        have := congrArg across (hwl.symm.trans hwj)
        simpa using this
      have := (List.Nodup.getElem_inj_iff hnd).1 e1
      omega
    have hlk : l ≠ i + 1 := fun e => by
      subst e
      simp [across, Prod.ext_iff] at hwl
    exact hmin (show l - (i + 1) < d by omega)
      ⟨i + 1, l, by omega, hl, by omega, by omega, hwl⟩
  set p := w[i]
  set q := w[i + 1]
  rcases hl_out with hli | hlj
  · obtain ⟨A, B, C', hs1, hA, hB⟩ := exists_split w hli hi
    have hC' : C' = w.drop (i + 1) := by
      conv_rhs => rw [hs1]
      rw [List.drop_append]
      simp [show (A ++ w[l] :: B).length = i by simp; omega, List.drop_eq_nil_of_le]
    obtain ⟨A', B', C, hs2, hA', hB'⟩ := exists_split C' (i := 0) (k := j - i - 1) (by omega)
      (by rw [hC', List.length_drop]; omega)
    obtain rfl : A' = [] := List.length_eq_zero_iff.1 hA'
    have hq0 : C'[0]'(by rw [hC', List.length_drop]; omega) = q := by simp [hC', q]
    have hj0 : C'[j - i - 1]'(by rw [hC', List.length_drop]; omega) = across p := by
      simp only [hC', List.getElem_drop, show i + 1 + (j - i - 1) = j by omega]
      exact hwj
    rw [hq0, hj0, List.nil_append] at hs2
    rw [hwl, hs2] at hs1
    have hsum : (walkPairs (across q :: B ++ [p]) + walkPairs (q :: B' ++ [across p])) +
        (({s(across p, q)} : Multiset _) + (walkPairs (A ++ [across q]) +
          walkPairs (across p :: C ++ [a]))) = m := by
      rw [← hL, show w ++ [a] = A ++ across q :: (B ++ p :: (q :: (B' ++ across p :: (C ++ [a]))))
          by rw [hs1]; simp [p], walkPairs_append₂, walkPairs_cons_cons,
        show q :: (B' ++ across p :: (C ++ [a])) = (q :: B') ++ across p :: (C ++ [a]) from rfl,
        walkPairs_append (across p) (C ++ [a]) (q :: B'), ← singleton_add]
      simp only [List.cons_append]
      abel
    have hle : walkPairs (across q :: B ++ [p]) + walkPairs (q :: B' ++ [across p]) ≤ m :=
      hsum ▸ le_add_right _ _
    refine key _ _ hsum (by rw [card_add, card_walkPairs, card_walkPairs]; simp)
      (by rw [card_add]; simp) fun b => ?_
    rw [excess_add, excess_walkPairs b B _ _ (hdiag ((le_add_right _ _).trans hle)),
      excess_walkPairs b B' _ _ (hdiag ((le_add_left _ _).trans hle)), sideSign_across,
      sideSign_across]
    ring
  · obtain ⟨A, B, C', hs1, hA, hB⟩ := exists_split w hk hj
    have hAi : A = w.take i ++ [p] := by
      have h := congrArg (List.take (i + 1)) hs1
      rw [List.append_assoc, List.take_left' hA] at h
      rw [← h, List.take_succ_eq_append_getElem hi]
    have hC' : C' = w.drop (j + 1) := by
      conv_rhs => rw [hs1]
      rw [List.drop_append]
      simp [show (A ++ w[i + 1] :: B).length = j by simp; omega, List.drop_eq_nil_of_le]
    obtain ⟨C, D, hs2⟩ := List.append_of_mem (show w[l] ∈ C' by
      rw [hC', List.mem_drop_iff_getElem]
      exact ⟨l - (j + 1), by omega, by simp [show j + 1 + (l - (j + 1)) = l by omega]⟩)
    rw [hwj, hs2, hwl, hAi] at hs1
    have hsum : (({s(across p, q)} : Multiset _) + walkPairs (across p :: C ++ [across q])) +
        (walkPairs (q :: B ++ [across p]) + (walkPairs (w.take i ++ [p]) +
          walkPairs (across q :: D ++ [a]))) = m := by
      rw [← hL, show w ++ [a] = w.take i ++ p :: (q :: (B ++ across p :: (C ++ across q ::
          (D ++ [a])))) by conv_lhs => rw [hs1]
                           simp [q],
        walkPairs_append p (q :: (B ++ across p :: (C ++ across q :: (D ++ [a])))) (w.take i),
        walkPairs_cons_cons,
        show q :: (B ++ across p :: (C ++ across q :: (D ++ [a]))) =
          (q :: B) ++ across p :: (C ++ across q :: (D ++ [a])) from rfl,
        walkPairs_append₂ (across p) (across q) (q :: B) C (D ++ [a]), ← singleton_add]
      simp only [List.cons_append]
      abel
    have hle : ({s(across p, q)} : Multiset _) + walkPairs (across p :: C ++ [across q]) ≤ m :=
      hsum ▸ le_add_right _ _
    refine key _ _ hsum (by rw [card_add]; simp)
      (by rw [card_add, card_walkPairs]; simp) fun b => ?_
    rw [excess_add, excess_pair (fun e => hd s(across p, q) (mem_of_le hle (by simp)) e),
      excess_walkPairs b C _ _ (hdiag ((le_add_left _ _).trans hle)), sideSign_across,
      sideSign_across]
    ring

namespace Rules

variable {R K : Type*} [CommRing R] [Ring K] [Algebra R K] (C : Rules β R K)

/-- **Odd diagrams generate.** A subalgebra which holds the skein of every connected crossingless
diagram without turns that is odd in some band holds the skein of every diagram. -/
theorem val_mem_of_odd [Finite β] (S : Subalgebra R K)
    (h : ∀ l, IsState C.disc l → IsCrossingless C.pos l → ¬HasTurn l → IsConnected C.disc l →
      (∃ b, Odd (sideDegree (sidePairs l) (b, false))) → C.val l ∈ S)
    {l : List (Port β × Port β)} (hl : IsState C.disc l) : C.val l ∈ S := by
  classical
  have := Fintype.ofFinite β
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  have hlow : C.lower n ≤ Subalgebra.toSubmodule S := Submodule.span_le.2 <| by
    rintro _ ⟨m, ⟨hm, hlt⟩, rfl⟩
    exact ih _ hlt hm rfl
  refine (Submodule.span_le (p := Subalgebra.toSubmodule S)).2 ?_ (C.val_mem_resolved hl)
  rintro _ ⟨l₀, ⟨hl₀, hlen, hc, -⟩, rfl⟩
  rw [hn] at hlen
  by_cases ht : HasTurn l₀
  · exact hlow (hlen ▸ C.val_mem_lower_of_hasTurn hl₀ ht)
  have hside : ∀ c ∈ l₀, side c.1 ≠ side c.2 := fun c hc' e => ht ⟨c, hc', e⟩
  set m := sidePairs l₀
  have hgood : C.IsGood m :=
    ⟨hl₀.isBalanced hside, isNoncrossing_sidePairs C.pos_injective hc ht, fun s t hst => by
      obtain ⟨c, hc', e⟩ := List.mem_map.1 (show s(s, t) ∈ l₀.map sidePair from hst)
      have := hl₀.disc_eq c hc'
      simp only [sidePair, Sym2.eq_iff] at e
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [this, this.symm]⟩
  have hcard : Multiset.card m = l₀.length := (length_eq_card l₀).symm
  by_cases hsplit : ∃ t ≤ m, IsBalanced t ∧ t ≠ 0 ∧ t ≠ m
  · -- a product of shorter diagrams
    obtain ⟨t, htm, htb, ht0, htne⟩ := hsplit
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 htm
    have hub : IsBalanced u := fun b => by
      have := hgood.1 b
      rw [hu, sideDegree_add, sideDegree_add, htb b] at this
      exact Nat.add_left_cancel this
    have hu0 : u ≠ 0 := fun e => htne (by rw [hu, e, add_zero])
    have htg : C.IsGood t := hgood.mono htm htb
    have hug : C.IsGood u := hgood.mono (hu ▸ Multiset.le_add_left _ _) hub
    have hlt : ∀ v : Multiset (Sym2 (β × Bool)), ∀ hv : C.IsGood v,
        Multiset.card v < n → C.val (C.rep hv) ∈ S := fun v hv h =>
      ih _ (by rwa [length_eq_card, (C.rep_spec hv).2.2]) (C.rep_spec hv).1 rfl
    have hsum := congrArg Multiset.card hu
    rw [Multiset.card_add, hcard, hlen] at hsum
    have h1 := Multiset.card_pos.2 ht0
    have h2 := Multiset.card_pos.2 hu0
    have hag := C.agree_prod_rep [⟨t, htg⟩, ⟨u, hug⟩] (by simpa using hu.symm) hgood
    rw [hcard] at hag
    obtain ⟨v, hv⟩ := (C.agree_rep hl₀ rfl hgood).trans hag.symm
    rw [hlen] at hv
    have hprod : ([⟨t, htg⟩, ⟨u, hug⟩].map fun g : {m // C.IsGood m} => C.val (C.rep g.2)).prod
        ∈ S := by
      simpa using S.mul_mem (hlt t htg (by omega)) (hlt u hug (by omega))
    simpa using add_mem (hlow hv) ((Subalgebra.toSubmodule S).smul_mem (v : R) hprod)
  · rcases eq_or_ne l₀ [] with rfl | hne
    · rw [C.val_nil]
      exact S.one_mem
    have hm0 : m ≠ 0 := fun e => hne (List.length_eq_zero_iff.1 (by simp [← hcard, e]))
    refine h l₀ hl₀ hc ht ⟨hne, fun l' hsub hl' => or_iff_not_imp_left.2 fun h0 => ?_⟩ ?_
    · by_contra hne'
      refine hsplit ⟨sidePairs l', Multiset.coe_le.2 (hsub.map _).subperm,
        hl'.isBalanced fun c hc' => hside c (hsub.subset hc'), fun e => h0 ?_, fun e => hne' ?_⟩
      · exact List.length_eq_zero_iff.1 (by rw [length_eq_card, e, Multiset.card_zero])
      · exact hsub.eq_of_length (by rw [length_eq_card, e, hcard])
    · by_contra hno
      simp only [not_exists, Nat.not_odd_iff_even] at hno
      exact hsplit (exists_balanced_part_of_even hm0 hgood.1 hgood.2.1.1 hno)

end Rules

end Canon.ChordCalculus
