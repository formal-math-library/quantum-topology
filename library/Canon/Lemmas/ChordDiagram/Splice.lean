/-
Splicing a closed word into a word of a Gauss code: the combinatorics of connected sums.
-/
import Canon.Lemmas.ChordDiagram.Degree
import Canon.Lemmas.LinearAlgebra.QuotientBilinear
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Set.Function
import Mathlib.Data.Sum.Basic

/-!
# Splicing words into Gauss codes

The connected sum of a chord diagram on one circle with a chord diagram on `k` circles, along the
`i`-th circle, is computed on Gauss codes by putting the word of the first diagram, with its
letters renamed apart, in front of the `i`-th word of the second.  This file proves, for the class
in the space of chord diagrams of the spliced family of words,

* independence of the starting points and of the names of the chords
  (`ChordDiagram.Space.ofWords_spliceWords_congr`), by the generalised four-term relation;
* compatibility with the four-term relations in either diagram
  (`ChordDiagram.Space.fourTerm_le_ker_lift_splice`);
* compatibility with the one-term relations in the space of unframed chord diagrams
  (`ChordDiagram.ReducedSpace.oneTerm_le_ker_lift_splice`);
* the unit, associativity and commutativity identities, and additivity of the order.

The renamings `f` (for the spliced word) and `g` (for the family) are arbitrary injective maps
with disjoint images.
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable {k : ℕ} (R : Type*) [CommRing R]

/-- An injective renaming of the letters turns a family of words into a Gauss code exactly when
the family is one. -/
theorem isCode_map_iff {w : Fin k → List ℕ} {h : ℕ → ℕ}
    (hh : ∀ a ∈ flat w, ∀ b ∈ flat w, h a = h b → a = b) :
    IsCode (fun c => (w c).map h) ↔ IsCode w := by
  refine ⟨fun H => ?_, fun H => H.map h hh⟩
  rw [isCode_iff_flat] at H ⊢
  intro a ha
  have h1 := H (h a) (by rw [flat_map]; exact List.mem_map_of_mem ha)
  rwa [flat_map, count_map_of_injOn fun b hb hba => hh b hb a ha hba] at h1

/-- Renaming the letters of a family of words injectively does not change its class in the space
of chord diagrams. -/
theorem Space.ofWords_map (w : Fin k → List ℕ) (h : ℕ → ℕ)
    (hh : ∀ a ∈ flat w, ∀ b ∈ flat w, h a = h b → a = b) :
    Space.ofWords R (fun c => (w c).map h) = Space.ofWords R w := by
  by_cases hw : IsCode w
  · rw [Space.ofWords_of_isCode R (hw.map h hh), Space.ofWords_of_isCode R hw,
      OnCircles.mk_map hw h hh]
  · have hw' : ¬ IsCode (fun c => (w c).map h) := fun H => hw ((isCode_map_iff hh).mp H)
    unfold Space.ofWords
    rw [dif_neg hw, dif_neg hw']

/-- Rotating the words of a family does not change its class in the space of chord diagrams. -/
theorem Space.ofWords_of_isRotated {w v : Fin k → List ℕ} (h : ∀ c, w c ~r v c) :
    Space.ofWords R v = Space.ofWords R w := by
  by_cases hw : IsCode w
  · have hv := hw.of_isRotated h
    rw [Space.ofWords_of_isCode R hv, Space.ofWords_of_isCode R hw,
      OnCircles.mk_eq_of_isRotated hw hv h]
  · have hv : ¬ IsCode v := fun H => hw (H.of_isRotated fun c => (h c).symm)
    unfold Space.ofWords
    rw [dif_neg hw, dif_neg hv]

/-- Two ways of naming the letters of a family of words over any alphabet by natural numbers,
both without repetition, give the same class in the space of chord diagrams. -/
theorem Space.ofWords_map_congr {T : Type*} [Nonempty T] (W : Fin k → List T) (a b : T → ℕ)
    (ha : ∀ s t, (∃ c, s ∈ W c) → (∃ c, t ∈ W c) → a s = a t → s = t)
    (hb : ∀ s t, (∃ c, s ∈ W c) → (∃ c, t ∈ W c) → b s = b t → s = t) :
    Space.ofWords R (fun c => (W c).map b) = Space.ofWords R (fun c => (W c).map a) := by
  classical
  set S : Set T := {t | ∃ c, t ∈ W c} with hS
  have hinj : Set.InjOn a S := fun s hs t ht hst => ha s t hs ht hst
  have hleft : ∀ t ∈ S, Function.invFunOn a S (a t) = t := fun t ht =>
    hinj.leftInvOn_invFunOn ht
  have hfun : (fun c => (W c).map b)
      = fun c => ((W c).map a).map fun z => b (Function.invFunOn a S z) := by
    funext c
    rw [List.map_map]
    refine List.map_congr_left fun t ht => ?_
    show b t = b (Function.invFunOn a S (a t))
    rw [hleft t ⟨c, ht⟩]
  rw [hfun]
  apply Space.ofWords_map
  intro z hz z' hz' heq
  obtain ⟨c, hc⟩ := mem_flat.mp hz
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
  obtain ⟨c', hc'⟩ := mem_flat.mp hz'
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hc'
  rw [hleft t ⟨c, ht⟩, hleft t' ⟨c', ht'⟩] at heq
  rw [hb t t' ⟨c, ht⟩ ⟨c', ht'⟩ heq]

/-- The family of words obtained from `w` by putting the word `U` in front of its `i`-th word. -/
def prependAt {α : Type*} (w : Fin k → List α) (i : Fin k) (U : List α) : Fin k → List α :=
  Function.update w i (U ++ w i)

/-- The `i`-th word after putting `U` in front of it. -/
theorem prependAt_self {α : Type*} (w : Fin k → List α) (i : Fin k) (U : List α) :
    prependAt w i U i = U ++ w i := by
  unfold prependAt
  rw [Function.update_self]

/-- The other words are not changed by putting `U` in front of the `i`-th word. -/
theorem prependAt_of_ne {α : Type*} (w : Fin k → List α) {i c : Fin k} (h : c ≠ i) (U : List α) :
    prependAt w i U c = w c := by
  unfold prependAt
  rw [Function.update_of_ne h]

/-- Putting the empty word in front of a word changes nothing. -/
theorem prependAt_nil {α : Type*} (w : Fin k → List α) (i : Fin k) : prependAt w i [] = w := by
  unfold prependAt
  rw [List.nil_append, Function.update_eq_self]

/-- Putting two words in front of the same word, one after the other. -/
theorem prependAt_prependAt {α : Type*} (w : Fin k → List α) (i : Fin k) (U V : List α) :
    prependAt (prependAt w i V) i U = prependAt w i (U ++ V) := by
  unfold prependAt
  rw [Function.update_self, Function.update_idem, List.append_assoc]

/-- Putting words in front of two different words can be done in either order. -/
theorem prependAt_comm {α : Type*} (w : Fin k → List α) {i j : Fin k} (h : i ≠ j)
    (U V : List α) : prependAt (prependAt w j V) i U = prependAt (prependAt w i U) j V := by
  unfold prependAt
  rw [Function.update_of_ne h, Function.update_of_ne h.symm, Function.update_comm h]

/-- Renaming letters commutes with putting a word in front of the `i`-th word. -/
theorem prependAt_map {α β : Type*} (w : Fin k → List α) (i : Fin k) (U : List α) (f : α → β) :
    (fun c => (prependAt w i U c).map f) = prependAt (fun c => (w c).map f) i (U.map f) := by
  funext c
  by_cases hc : c = i
  · subst hc
    rw [prependAt_self, prependAt_self, List.map_append]
  · rw [prependAt_of_ne _ hc, prependAt_of_ne _ hc]

/-- A letter of the family with `U` put in front of the `i`-th word is a letter of `U` or of the
family. -/
theorem mem_prependAt {α : Type*} {w : Fin k → List α} {i c : Fin k} {U : List α} {s : α}
    (h : s ∈ prependAt w i U c) : s ∈ U ∨ s ∈ w c := by
  by_cases hc : c = i
  · subst hc
    rw [prependAt_self] at h
    exact List.mem_append.mp h
  · rw [prependAt_of_ne _ hc] at h
    exact Or.inr h

/-- The numbers of occurrences of a letter after putting `U` in front of the `i`-th word. -/
theorem count_flat_prependAt (w : Fin k → List ℕ) (i : Fin k) (U : List ℕ) (a : ℕ) :
    (flat (prependAt w i U)).count a = U.count a + (flat w).count a := by
  rw [count_flat, count_flat]
  have h : ∀ c, (prependAt w i U c).count a = (w c).count a + if c = i then U.count a else 0 := by
    intro c
    by_cases hc : c = i
    · subst hc
      rw [prependAt_self, List.count_append, if_pos rfl, add_comm]
    · rw [prependAt_of_ne _ hc, if_neg hc, add_zero]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [add_comm]

/-- A family of words is a Gauss code exactly when every natural number occurs in it twice or not
at all. -/
theorem isCode_iff_count {w : Fin k → List ℕ} :
    IsCode w ↔ ∀ a, (flat w).count a = 0 ∨ (flat w).count a = 2 := by
  rw [isCode_iff_flat]
  constructor
  · intro h a
    by_cases ha : a ∈ flat w
    · exact Or.inr (h a ha)
    · exact Or.inl (List.count_eq_zero.mpr ha)
  · intro h a ha
    rcases h a with h0 | h2
    · exact absurd ha (List.count_eq_zero.mp h0)
    · exact h2

/-- A family of words is a Gauss code with one foot of `b` missing exactly when `b` occurs once
and every other natural number occurs twice or not at all. -/
theorem isCodeMissing_iff_count {w : Fin k → List ℕ} {b : ℕ} :
    IsCodeMissing w b ↔ (flat w).count b = 1 ∧
      ∀ a, a ≠ b → (flat w).count a = 0 ∨ (flat w).count a = 2 := by
  unfold IsCodeMissing
  refine and_congr_right fun _ => ?_
  constructor
  · intro h a hab
    by_cases ha : a ∈ flat w
    · exact Or.inr (h a ha hab)
    · exact Or.inl (List.count_eq_zero.mpr ha)
  · intro h a ha hab
    rcases h a hab with h0 | h2
    · exact absurd ha (List.count_eq_zero.mp h0)
    · exact h2

/-- Putting a closed word, with letters not in the code, in front of a word of a Gauss code gives
a Gauss code. -/
theorem IsCode.prependAt {w : Fin k → List ℕ} (hw : IsCode w) (i : Fin k) {U : List ℕ}
    (hU : ∀ x ∈ U, U.count x = 2) (hd : ∀ x ∈ U, x ∉ flat w) : IsCode (prependAt w i U) := by
  rw [isCode_iff_count] at hw ⊢
  intro a
  rw [count_flat_prependAt]
  by_cases ha : a ∈ U
  · rw [hU a ha, List.count_eq_zero.mpr (hd a ha)]
    exact Or.inr rfl
  · rw [List.count_eq_zero.mpr ha, zero_add]
    exact hw a

/-- Putting a closed word, with letters not in the family, in front of a word of a Gauss code
with one foot of `b` missing gives again such a family. -/
theorem IsCodeMissing.prependAt_right {w : Fin k → List ℕ} {b : ℕ} (hw : IsCodeMissing w b)
    (i : Fin k) {U : List ℕ} (hU : ∀ x ∈ U, U.count x = 2) (hd : ∀ x ∈ U, x ∉ flat w) :
    IsCodeMissing (prependAt w i U) b := by
  rw [isCodeMissing_iff_count] at hw ⊢
  have hb : b ∉ U := fun hbU => hd b hbU (List.count_pos_iff.mp (by rw [hw.1]; exact one_pos))
  refine ⟨?_, fun a hab => ?_⟩
  · rw [count_flat_prependAt, List.count_eq_zero.mpr hb, zero_add, hw.1]
  · rw [count_flat_prependAt]
    by_cases ha : a ∈ U
    · rw [hU a ha, List.count_eq_zero.mpr (hd a ha)]
      exact Or.inr rfl
    · rw [List.count_eq_zero.mpr ha, zero_add]
      exact hw.2 a hab

/-- Putting a word that is closed but for one foot of `b`, with letters not in the code, in front
of a word of a Gauss code gives a Gauss code with one foot of `b` missing. -/
theorem IsCodeMissing.prependAt_left {w : Fin k → List ℕ} (hw : IsCode w) (i : Fin k)
    {U : List ℕ} {b : ℕ} (hb : U.count b = 1) (hU : ∀ x ∈ U, x ≠ b → U.count x = 2)
    (hd : ∀ x ∈ U, x ∉ flat w) : IsCodeMissing (prependAt w i U) b := by
  rw [isCode_iff_count] at hw
  rw [isCodeMissing_iff_count]
  have hbU : b ∈ U := List.count_pos_iff.mp (by rw [hb]; exact one_pos)
  refine ⟨?_, fun a hab => ?_⟩
  · rw [count_flat_prependAt, hb, List.count_eq_zero.mpr (hd b hbU)]
  · rw [count_flat_prependAt]
    by_cases ha : a ∈ U
    · rw [hU a ha hab, List.count_eq_zero.mpr (hd a ha)]
      exact Or.inr rfl
    · rw [List.count_eq_zero.mpr ha, zero_add]
      exact hw a


/-- Removing one foot of a chord from a Gauss code leaves a Gauss code with that foot missing. -/
theorem IsCodeMissing.of_isCode_insertAt {w : Fin k → List ℕ} {c : Fin k} {p b : ℕ}
    (hp : p ≤ (w c).length) (h : IsCode (insertAt w c p b)) : IsCodeMissing w b := by
  rw [isCode_iff_count] at h
  rw [isCodeMissing_iff_count]
  have hb := h b
  rw [count_flat_insertAt w c hp, if_pos rfl] at hb
  refine ⟨by omega, fun a hab => ?_⟩
  have ha := h a
  rw [count_flat_insertAt w c hp, if_neg hab, add_zero] at ha
  exact ha

/-- The generalised four-term relation for a stretch at the start of a word: a foot of `x` may be
moved from the front of a stretch `U`, closed but for `x`, to its end. -/
theorem Space.ofWords_update_slide {W : Fin k → List ℕ} {x : ℕ} (hW : IsCodeMissing W x)
    (i : Fin k) (U t : List ℕ) (hWi : W i = U ++ t) (hU : ∀ z ∈ U, z ≠ x → U.count z = 2) :
    Space.ofWords R (Function.update W i (U ++ x :: t))
      = Space.ofWords R (Function.update W i (x :: (U ++ t))) := by
  have h := Space.ofWords_insertAt_stretch R hW i [] U t (by simpa using hWi) hU
  have e1 : insertAt W i (([] : List ℕ).length + U.length) x
      = Function.update W i (U ++ x :: t) := by
    unfold insertAt
    rw [hWi, List.length_nil, zero_add, insertIdx_append_length]
  have e2 : insertAt W i ([] : List ℕ).length x = Function.update W i (x :: (U ++ t)) := by
    unfold insertAt
    rw [hWi, List.length_nil, List.insertIdx_zero]
  rw [e1, e2] at h
  exact h

/-- The class of a Gauss code with a closed word spliced in does not depend on where the closed
word is cut open. -/
theorem Space.ofWords_prependAt_rotate {w : Fin k → List ℕ} (hw : IsCode w) (i : Fin k)
    {U : List ℕ} (hU : ∀ x ∈ U, U.count x = 2) (hd : ∀ x ∈ U, x ∉ flat w) (n : ℕ) :
    Space.ofWords R (prependAt w i (U.rotate n)) = Space.ofWords R (prependAt w i U) := by
  induction n with
  | zero => rw [List.rotate_zero]
  | succ n ih =>
    rw [← ih, ← List.rotate_rotate]
    have hU' : ∀ x ∈ U.rotate n, (U.rotate n).count x = 2 := fun x hx => by
      rw [(List.rotate_perm U n).count_eq]
      exact hU x (List.mem_rotate.mp hx)
    have hd' : ∀ x ∈ U.rotate n, x ∉ flat w := fun x hx => hd x (List.mem_rotate.mp hx)
    generalize U.rotate n = V at hU' hd'
    cases V with
    | nil => rw [List.rotate_nil]
    | cons y V' =>
      have e : (y :: V').rotate 1 = V' ++ [y] := by
        simp
      rw [e]
      have hy : V'.count y = 1 := by
        have := hU' y List.mem_cons_self
        rw [List.count_cons_self] at this
        omega
      have hV' : ∀ z ∈ V', z ≠ y → V'.count z = 2 := fun z hz hzy => by
        have := hU' z (List.mem_cons_of_mem _ hz)
        rwa [List.count_cons_of_ne (Ne.symm hzy)] at this
      have hdV : ∀ z ∈ V', z ∉ flat w := fun z hz => hd' z (List.mem_cons_of_mem _ hz)
      have hmiss := IsCodeMissing.prependAt_left hw i hy hV' hdV
      have h := Space.ofWords_update_slide R hmiss i V' (w i) (prependAt_self w i V') hV'
      have e1 : Function.update (prependAt w i V') i (V' ++ y :: w i)
          = prependAt w i (V' ++ [y]) := by
        unfold prependAt
        rw [Function.update_idem]
        simp
      have e2 : Function.update (prependAt w i V') i (y :: (V' ++ w i))
          = prependAt w i (y :: V') := by
        unfold prependAt
        rw [Function.update_idem]
        simp
      rw [e1, e2] at h
      exact h

/-- The class of a Gauss code with a closed word spliced into its `i`-th word does not change
when the first letter of that word is moved to its end. -/
theorem Space.ofWords_prependAt_rotate_one_base {w : Fin k → List ℕ} (hw : IsCode w) (i : Fin k)
    {U : List ℕ} (hU : ∀ x ∈ U, U.count x = 2) (hd : ∀ x ∈ U, x ∉ flat w) :
    Space.ofWords R (prependAt (Function.update w i ((w i).rotate 1)) i U)
      = Space.ofWords R (prependAt w i U) := by
  cases hwi : w i with
  | nil => rw [List.rotate_nil, ← hwi, Function.update_eq_self]
  | cons x t =>
    have e : (x :: t).rotate 1 = t ++ [x] := by
      simp
    rw [e]
    have hw0 : insertAt (Function.update w i t) i 0 x = w := by
      unfold insertAt
      rw [Function.update_self, List.insertIdx_zero, Function.update_idem, ← hwi,
        Function.update_eq_self]
    have hmiss0 : IsCodeMissing (Function.update w i t) x :=
      IsCodeMissing.of_isCode_insertAt (Nat.zero_le _) (hw0.symm ▸ hw)
    have hd0 : ∀ z ∈ U, z ∉ flat (Function.update w i t) := fun z hz h =>
      hd z hz (by
        rw [← hw0, mem_flat_insertAt _ _ (Nat.zero_le _)]
        exact Or.inr h)
    have hmiss := hmiss0.prependAt_right i hU hd0
    have hWi : prependAt (Function.update w i t) i U i = U ++ t := by
      rw [prependAt_self, Function.update_self]
    have h := Space.ofWords_update_slide R hmiss i U t hWi (fun z hz _ => hU z hz)
    have e1 : Function.update (prependAt (Function.update w i t) i U) i (U ++ x :: t)
        = prependAt w i U := by
      unfold prependAt
      rw [Function.update_idem, Function.update_idem, hwi]
    rw [e1] at h
    rw [h]
    apply Space.ofWords_of_isRotated
    intro c
    by_cases hc : c = i
    · subst hc
      rw [Function.update_self, prependAt_self, Function.update_self]
      refine ⟨1, ?_⟩
      have e3 : (x :: (U ++ t)).rotate 1 = U ++ t ++ [x] := by
        simp
      rw [e3, List.append_assoc]
    · rw [Function.update_of_ne hc, prependAt_of_ne _ hc, prependAt_of_ne _ hc,
        Function.update_of_ne hc, Function.update_of_ne hc]

/-- The class of a Gauss code with a closed word spliced into its `i`-th word does not change
when that word is rotated. -/
theorem Space.ofWords_prependAt_rotate_base {w : Fin k → List ℕ} (hw : IsCode w) (i : Fin k)
    {U : List ℕ} (hU : ∀ x ∈ U, U.count x = 2) (hd : ∀ x ∈ U, x ∉ flat w) (n : ℕ) :
    Space.ofWords R (prependAt (Function.update w i ((w i).rotate n)) i U)
      = Space.ofWords R (prependAt w i U) := by
  induction n with
  | zero => rw [List.rotate_zero, Function.update_eq_self]
  | succ n ih =>
    rw [← ih]
    have hrot : ∀ c, w c ~r Function.update w i ((w i).rotate n) c := fun c => by
      by_cases hc : c = i
      · subst hc
        rw [Function.update_self]
        exact ⟨n, rfl⟩
      · rw [Function.update_of_ne hc]
    have hw₁ : IsCode (Function.update w i ((w i).rotate n)) := hw.of_isRotated hrot
    have hd₁ : ∀ x ∈ U, x ∉ flat (Function.update w i ((w i).rotate n)) := fun x hx h =>
      hd x hx ((mem_flat_of_isRotated hrot).mp h)
    have h := Space.ofWords_prependAt_rotate_one_base R hw₁ i hU hd₁
    rw [Function.update_self, Function.update_idem, List.rotate_rotate] at h
    exact h

/-- The class of a Gauss code with a closed word spliced into its `i`-th word does not depend on
the starting points of the words of the code. -/
theorem Space.ofWords_prependAt_of_isRotated {w w' : Fin k → List ℕ} (hw : IsCode w)
    (h : ∀ c, w c ~r w' c) (i : Fin k) {U : List ℕ} (hU : ∀ x ∈ U, U.count x = 2)
    (hd : ∀ x ∈ U, x ∉ flat w) :
    Space.ofWords R (prependAt w' i U) = Space.ofWords R (prependAt w i U) := by
  obtain ⟨n, hn⟩ := h i
  rw [← Space.ofWords_prependAt_rotate_base R hw i hU hd n]
  apply Space.ofWords_of_isRotated
  intro c
  by_cases hc : c = i
  · subst hc
    rw [prependAt_self, prependAt_self, Function.update_self, hn]
  · rw [prependAt_of_ne _ hc, prependAt_of_ne _ hc, Function.update_of_ne hc]
    exact h c


/-- The family of words of a connected sum along the `i`-th circle: the word of `u`, its letters
renamed by `f`, is put in front of the `i`-th word of `w`, whose letters are renamed by `g`. -/
def spliceWords (f g : ℕ → ℕ) (i : Fin k) (u : Fin 1 → List ℕ) (w : Fin k → List ℕ) :
    Fin k → List ℕ :=
  prependAt (fun c => (w c).map g) i ((u 0).map f)

/-- The concatenation of a family of one word is that word. -/
theorem flat_fin_one (u : Fin 1 → List ℕ) : flat u = u 0 := by
  unfold flat
  simp [List.ofFn_succ]

/-- The word of a Gauss code on one circle stays closed under an injective renaming. -/
theorem IsCode.closed_map {u : Fin 1 → List ℕ} (hu : IsCode u) {f : ℕ → ℕ}
    (hf : Function.Injective f) : ∀ x ∈ (u 0).map f, ((u 0).map f).count x = 2 := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  rw [List.count_map_of_injective _ f hf]
  have h := isCode_iff_flat.mp hu y (by rw [flat_fin_one]; exact hy)
  rwa [flat_fin_one] at h

/-- Letters renamed by `f` do not occur in a family renamed by `g` when the images of `f` and `g`
are disjoint. -/
theorem not_mem_flat_map_of_ne {f g : ℕ → ℕ} (hfg : ∀ x y, f x ≠ g y) (U : List ℕ)
    (w : Fin k → List ℕ) : ∀ x ∈ U.map f, x ∉ flat (fun c => (w c).map g) := by
  intro x hx h
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  rw [flat_map] at h
  obtain ⟨z, -, hz⟩ := List.mem_map.mp h
  exact hfg y z hz.symm

/-- Splicing Gauss codes with letters renamed apart gives a Gauss code. -/
theorem IsCode.spliceWords {f g : ℕ → ℕ} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ x y, f x ≠ g y) (i : Fin k) {u : Fin 1 → List ℕ} {w : Fin k → List ℕ}
    (hu : IsCode u) (hw : IsCode w) : IsCode (spliceWords f g i u w) :=
  (hw.map g fun _ _ _ _ h => hg h).prependAt i (hu.closed_map hf)
    (not_mem_flat_map_of_ne hfg _ _)

/-- The class of a spliced family of words depends only on the two chord diagrams: two Gauss
codes of the same diagram on one circle, spliced into two Gauss codes of the same diagram on `k`
circles, give the same class. -/
theorem Space.ofWords_spliceWords_congr {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ x y, f x ≠ g y) (i : Fin k)
    {u u' : Fin 1 → List ℕ} {w w' : Fin k → List ℕ} (hu : IsCode u) (hu' : IsCode u')
    (hw : IsCode w) (hw' : IsCode w') (hA : OnCircles.mk u' hu' = OnCircles.mk u hu)
    (hD : OnCircles.mk w' hw' = OnCircles.mk w hw) :
    Space.ofWords R (spliceWords f g i u' w') = Space.ofWords R (spliceWords f g i u w) := by
  obtain ⟨r, φ, hφ, hu'eq⟩ := (OnCircles.mk_eq_mk_iff hu hu').mp hA
  obtain ⟨r', ψ, hψ, hw'eq⟩ := (OnCircles.mk_eq_mk_iff hw hw').mp hD
  have hrot : ∀ c, w c ~r (w c).rotate (r' c) := fun c => ⟨r' c, rfl⟩
  have hw₁ : IsCode fun c => (w c).rotate (r' c) := hw.rotate r'
  have step1 : Space.ofWords R (spliceWords f g i u' w')
      = Space.ofWords R (spliceWords f g i (fun c => (u c).rotate (r c))
          fun c => (w c).rotate (r' c)) := by
    have key := Space.ofWords_map_congr R
      (prependAt (fun c => ((w c).rotate (r' c)).map Sum.inr) i
        (((u 0).rotate (r 0)).map Sum.inl) : Fin k → List (ℕ ⊕ ℕ))
      (Sum.elim f g) (Sum.elim (f ∘ φ) (g ∘ ψ)) ?_ ?_
    · rw [prependAt_map, prependAt_map] at key
      have eb : prependAt (fun c => (((w c).rotate (r' c)).map Sum.inr).map
            (Sum.elim (f ∘ φ) (g ∘ ψ))) i
            ((((u 0).rotate (r 0)).map Sum.inl).map (Sum.elim (f ∘ φ) (g ∘ ψ)))
          = spliceWords f g i u' w' := by
        unfold spliceWords
        congr 1
        · funext c
          rw [List.map_map, hw'eq c, List.map_map]
          rfl
        · rw [List.map_map, hu'eq 0, List.map_map]
          rfl
      have ea : prependAt (fun c => (((w c).rotate (r' c)).map Sum.inr).map (Sum.elim f g)) i
            ((((u 0).rotate (r 0)).map Sum.inl).map (Sum.elim f g))
          = spliceWords f g i (fun c => (u c).rotate (r c)) fun c => (w c).rotate (r' c) := by
        unfold spliceWords
        congr 1
        · funext c
          rw [List.map_map]
          rfl
        · rw [List.map_map]
          rfl
      rw [eb, ea] at key
      exact key
    · intro s t _ _ h
      exact (hf.sumElim hg hfg) h
    · rintro s t ⟨c, hs⟩ ⟨c', ht⟩ h
      rcases mem_prependAt hs with hs | hs <;> rcases mem_prependAt ht with ht | ht
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
        obtain ⟨x', hx', rfl⟩ := List.mem_map.mp ht
        have h1 : φ x = φ x' := hf h
        rw [hφ x (mem_flat.mpr ⟨0, List.mem_rotate.mp hx⟩) x'
          (mem_flat.mpr ⟨0, List.mem_rotate.mp hx'⟩) h1]
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
        exact absurd h (hfg _ _)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
        exact absurd h.symm (hfg _ _)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs
        obtain ⟨y', hy', rfl⟩ := List.mem_map.mp ht
        have h1 : ψ y = ψ y' := hg h
        rw [hψ y (mem_flat.mpr ⟨c, List.mem_rotate.mp hy⟩) y'
          (mem_flat.mpr ⟨c', List.mem_rotate.mp hy'⟩) h1]
  have hg' : ∀ v : Fin k → List ℕ, ∀ a ∈ flat v, ∀ b ∈ flat v, g a = g b → a = b :=
    fun _ _ _ _ _ h => hg h
  have step2 : Space.ofWords R (spliceWords f g i (fun c => (u c).rotate (r c))
        fun c => (w c).rotate (r' c))
      = Space.ofWords R (spliceWords f g i u fun c => (w c).rotate (r' c)) := by
    unfold spliceWords
    rw [List.map_rotate]
    exact Space.ofWords_prependAt_rotate R (hw₁.map g (hg' _)) i (hu.closed_map hf)
      (not_mem_flat_map_of_ne hfg _ _) (r 0)
  have step3 : Space.ofWords R (spliceWords f g i u fun c => (w c).rotate (r' c))
      = Space.ofWords R (spliceWords f g i u w) := by
    unfold spliceWords
    exact Space.ofWords_prependAt_of_isRotated R (hw.map g (hg' _))
      (fun c => (hrot c).map g) i (hu.closed_map hf) (not_mem_flat_map_of_ne hfg _ _)
  rw [step1, step2, step3]


/-- Inserting a letter into the second block of a list. -/
theorem insertIdx_append_right {α : Type*} (l₁ l₂ : List α) (p : ℕ) (b : α) :
    (l₁ ++ l₂).insertIdx (l₁.length + p) b = l₁ ++ l₂.insertIdx p b := by
  induction l₁ with
  | nil => simp
  | cons x t ih =>
    rw [List.cons_append, List.length_cons, Nat.add_right_comm, List.insertIdx_succ_cons, ih,
      List.cons_append]

/-- Inserting a letter into the first block of a list. -/
theorem insertIdx_append_left {α : Type*} (l₁ l₂ : List α) {p : ℕ} (hp : p ≤ l₁.length) (b : α) :
    (l₁ ++ l₂).insertIdx p b = l₁.insertIdx p b ++ l₂ := by
  induction l₁ generalizing p with
  | nil =>
    obtain rfl : p = 0 := by simpa using hp
    simp
  | cons x t ih =>
    cases p with
    | zero => simp
    | succ p =>
      rw [List.cons_append, List.insertIdx_succ_cons, List.insertIdx_succ_cons,
        ih (by simpa using hp), List.cons_append]

/-- Splicing commutes with putting a letter into a word of the second family. -/
theorem spliceWords_insertAt_right (f g : ℕ → ℕ) (i : Fin k) (u : Fin 1 → List ℕ)
    (w : Fin k → List ℕ) (c : Fin k) (p b : ℕ) :
    spliceWords f g i u (insertAt w c p b)
      = insertAt (spliceWords f g i u w) c ((if c = i then (u 0).length else 0) + p) (g b) := by
  funext c'
  unfold spliceWords insertAt
  by_cases hci : c = i
  · subst hci
    rw [if_pos rfl]
    by_cases hc' : c' = c
    · subst hc'
      rw [prependAt_self, Function.update_self, Function.update_self, prependAt_self,
        List.map_insertIdx, ← insertIdx_append_right, List.length_map]
    · rw [prependAt_of_ne _ hc', Function.update_of_ne hc', Function.update_of_ne hc',
        prependAt_of_ne _ hc']
  · rw [if_neg hci, zero_add]
    by_cases hc' : c' = c
    · subst hc'
      rw [prependAt_of_ne _ hci, Function.update_self, Function.update_self,
        prependAt_of_ne _ hci, List.map_insertIdx]
    · rw [Function.update_of_ne hc']
      by_cases hc'i : c' = i
      · subst hc'i
        rw [prependAt_self, prependAt_self, Function.update_of_ne hc']
      · rw [prependAt_of_ne _ hc'i, prependAt_of_ne _ hc'i, Function.update_of_ne hc']

/-- Splicing commutes with putting a letter into the word that is spliced in. -/
theorem spliceWords_insertAt_left (f g : ℕ → ℕ) (i : Fin k) (u : Fin 1 → List ℕ)
    (w : Fin k → List ℕ) {p : ℕ} (hp : p ≤ (u 0).length) (b : ℕ) :
    spliceWords f g i (insertAt u 0 p b) w = insertAt (spliceWords f g i u w) i p (f b) := by
  funext c'
  unfold spliceWords insertAt
  by_cases hc' : c' = i
  · subst hc'
    rw [prependAt_self, Function.update_self, Function.update_self, prependAt_self,
      List.map_insertIdx, insertIdx_append_left _ _ (by rwa [List.length_map])]
  · rw [prependAt_of_ne _ hc', Function.update_of_ne hc', prependAt_of_ne _ hc']

/-- An injective renaming of a Gauss code with one foot of `b` missing is again such a family. -/
theorem IsCodeMissing.map {w : Fin k → List ℕ} {b : ℕ} (hw : IsCodeMissing w b) {g : ℕ → ℕ}
    (hg : Function.Injective g) : IsCodeMissing (fun c => (w c).map g) (g b) := by
  unfold IsCodeMissing at hw ⊢
  rw [flat_map, List.count_map_of_injective _ g hg]
  refine ⟨hw.1, fun a ha hab => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
  rw [List.count_map_of_injective _ g hg]
  exact hw.2 y hy fun h => hab (by rw [h])

/-- A Gauss code spliced into a Gauss code with one foot of `b` missing. -/
theorem IsCodeMissing.spliceWords_right {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ x y, f x ≠ g y) (i : Fin k) {u : Fin 1 → List ℕ}
    {w : Fin k → List ℕ} {b : ℕ} (hu : IsCode u) (hw : IsCodeMissing w b) :
    IsCodeMissing (spliceWords f g i u w) (g b) :=
  (hw.map hg).prependAt_right i (hu.closed_map hf) (not_mem_flat_map_of_ne hfg _ _)

/-- A Gauss code on one circle with one foot of `b` missing, spliced into a Gauss code. -/
theorem IsCodeMissing.spliceWords_left {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ x y, f x ≠ g y) (i : Fin k) {u : Fin 1 → List ℕ}
    {w : Fin k → List ℕ} {b : ℕ} (hu : IsCodeMissing u b) (hw : IsCode w) :
    IsCodeMissing (spliceWords f g i u w) (f b) := by
  unfold IsCodeMissing at hu
  rw [flat_fin_one] at hu
  refine IsCodeMissing.prependAt_left (hw.map g fun _ _ _ _ h => hg h) i ?_ ?_
    (not_mem_flat_map_of_ne hfg _ _)
  · rw [List.count_map_of_injective _ f hf]
    exact hu.1
  · intro x hx hxb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rw [List.count_map_of_injective _ f hf]
    exact hu.2 y hy fun h => hxb (by rw [h])

/-- The letter at a place of a word of the second family, after splicing. -/
theorem getElem?_spliceWords_right (f g : ℕ → ℕ) (i : Fin k) (u : Fin 1 → List ℕ)
    {w : Fin k → List ℕ} {c : Fin k} {p a : ℕ} (h : (w c)[p]? = some a) :
    (spliceWords f g i u w c)[(if c = i then (u 0).length else 0) + p]? = some (g a) := by
  unfold spliceWords
  by_cases hc : c = i
  · subst hc
    rw [if_pos rfl, prependAt_self, List.getElem?_append_right (by simp), List.length_map,
      Nat.add_sub_cancel_left, List.getElem?_map, h]
    rfl
  · rw [if_neg hc, zero_add, prependAt_of_ne _ hc, List.getElem?_map, h]
    rfl

/-- The letter at a place of the word that is spliced in, after splicing. -/
theorem getElem?_spliceWords_left (f g : ℕ → ℕ) (i : Fin k) {u : Fin 1 → List ℕ}
    (w : Fin k → List ℕ) {p a : ℕ} (h : (u 0)[p]? = some a) :
    (spliceWords f g i u w i)[p]? = some (f a) := by
  unfold spliceWords
  have hp : p < (u 0).length := (List.getElem?_eq_some_iff.mp h).1
  rw [prependAt_self, List.getElem?_append_left (by rwa [List.length_map]), List.getElem?_map, h]
  rfl

/-- Splicing a Gauss code into the four codes of a four-term relation gives a four-term
relation. -/
theorem Space.spliceWords_fourTerm_right {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ x y, f x ≠ g y) (i : Fin k) {u : Fin 1 → List ℕ}
    (hu : IsCode u) {w : Fin k → List ℕ} {a b : ℕ} {c₁ c₂ : Fin k} {i₁ i₂ : ℕ}
    (hmiss : IsCodeMissing w b) (h₁ : (w c₁)[i₁]? = some a) (h₂ : (w c₂)[i₂]? = some a)
    (hne : (c₁, i₁) ≠ (c₂, i₂)) :
    Space.ofWords R (spliceWords f g i u (insertAt w c₁ i₁ b))
      - Space.ofWords R (spliceWords f g i u (insertAt w c₁ (i₁ + 1) b))
      + Space.ofWords R (spliceWords f g i u (insertAt w c₂ i₂ b))
      - Space.ofWords R (spliceWords f g i u (insertAt w c₂ (i₂ + 1) b)) = 0 := by
  rw [spliceWords_insertAt_right, spliceWords_insertAt_right, spliceWords_insertAt_right,
    spliceWords_insertAt_right, ← add_assoc, ← add_assoc]
  refine Space.fourTerm_relation R (hmiss.spliceWords_right hf hg hfg i hu)
    (getElem?_spliceWords_right f g i u h₁) (getElem?_spliceWords_right f g i u h₂) ?_
  intro h
  rw [Prod.mk.injEq] at h
  obtain ⟨hc, hi⟩ := h
  subst hc
  exact hne (by rw [Nat.add_left_cancel hi])

/-- Splicing the four codes of a four-term relation on one circle into a Gauss code gives a
four-term relation. -/
theorem Space.spliceWords_fourTerm_left {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ x y, f x ≠ g y) (i : Fin k) {w : Fin k → List ℕ}
    (hw : IsCode w) {u : Fin 1 → List ℕ} {a b : ℕ} {i₁ i₂ : ℕ}
    (hmiss : IsCodeMissing u b) (h₁ : (u 0)[i₁]? = some a) (h₂ : (u 0)[i₂]? = some a)
    (hne : i₁ ≠ i₂) :
    Space.ofWords R (spliceWords f g i (insertAt u 0 i₁ b) w)
      - Space.ofWords R (spliceWords f g i (insertAt u 0 (i₁ + 1) b) w)
      + Space.ofWords R (spliceWords f g i (insertAt u 0 i₂ b) w)
      - Space.ofWords R (spliceWords f g i (insertAt u 0 (i₂ + 1) b) w) = 0 := by
  have hi₁ : i₁ < (u 0).length := (List.getElem?_eq_some_iff.mp h₁).1
  have hi₂ : i₂ < (u 0).length := (List.getElem?_eq_some_iff.mp h₂).1
  rw [spliceWords_insertAt_left f g i u w hi₁.le, spliceWords_insertAt_left f g i u w hi₁,
    spliceWords_insertAt_left f g i u w hi₂.le, spliceWords_insertAt_left f g i u w hi₂]
  refine Space.fourTerm_relation R (hmiss.spliceWords_left hf hg hfg i hw)
    (getElem?_spliceWords_left f g i w h₁) (getElem?_spliceWords_left f g i w h₂) ?_
  intro h
  rw [Prod.mk.injEq] at h
  exact hne h.2


/-- A bilinear map on the free modules on the chord diagrams that sends a pair of diagrams to the
image, under a fixed linear map `π`, of the class of their spliced Gauss codes vanishes on the
four-term relations in either argument. -/
theorem Space.fourTerm_le_ker_lift_splice {N : Type*} [AddCommGroup N] [Module R N]
    (π : Space R k →ₗ[R] N) {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ x y, f x ≠ g y) (i : Fin k)
    (Φ : OnCircles 1 → OnCircles k → N)
    (hΦ : ∀ (u : Fin 1 → List ℕ) (w : Fin k → List ℕ) (hu : IsCode u) (hw : IsCode w),
      Φ (OnCircles.mk u hu) (OnCircles.mk w hw) = π (Space.ofWords R (spliceWords f g i u w))) :
    fourTerm R 1 ≤ LinearMap.ker (Finsupp.lift ((OnCircles k →₀ R) →ₗ[R] N) R (OnCircles 1)
        fun A => Finsupp.lift N R (OnCircles k) (Φ A)) ∧
      fourTerm R k ≤ LinearMap.ker (Finsupp.lift ((OnCircles k →₀ R) →ₗ[R] N) R (OnCircles 1)
        fun A => Finsupp.lift N R (OnCircles k) (Φ A)).flip := by
  constructor
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨u, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
    obtain rfl : c₁ = 0 := Subsingleton.elim _ _
    obtain rfl : c₂ = 0 := Subsingleton.elim _ _
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine Finsupp.lhom_ext fun D r => ?_
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    have hi₁ : i₁ < (u 0).length := (List.getElem?_eq_some_iff.mp ha₁).1
    have hmiss : IsCodeMissing u b := IsCodeMissing.of_isCode_insertAt hi₁.le h₁
    have hne' : i₁ ≠ i₂ := fun h => hne (by rw [h])
    simp only [map_sub, map_add, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul,
      one_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.zero_apply]
    rw [hΦ _ _ h₁ hw, hΦ _ _ h₂ hw, hΦ _ _ h₃ hw, hΦ _ _ h₄ hw, ← smul_sub, ← smul_add,
      ← smul_sub, ← map_sub, ← map_add, ← map_sub,
      Space.spliceWords_fourTerm_left R hf hg hfg i hw hmiss ha₁ ha₂ hne', map_zero, smul_zero]
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine Finsupp.lhom_ext fun A r => ?_
    obtain ⟨u, hu, rfl⟩ := A.exists_mk
    have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.mp ha₁).1
    have hmiss : IsCodeMissing w b := IsCodeMissing.of_isCode_insertAt hi₁.le h₁
    simp only [LinearMap.flip_apply, map_sub, map_add, Finsupp.lift_apply,
      Finsupp.sum_single_index, zero_smul, one_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.zero_apply, LinearMap.smul_apply]
    rw [hΦ _ _ hu h₁, hΦ _ _ hu h₂, hΦ _ _ hu h₃, hΦ _ _ hu h₄, ← smul_sub, ← smul_add,
      ← smul_sub, ← map_sub, ← map_add, ← map_sub,
      Space.spliceWords_fourTerm_right R hf hg hfg i hu hmiss ha₁ ha₂ hne, map_zero, smul_zero]


/-- The projection of the space of chord diagrams onto the space of unframed chord diagrams. -/
def Space.toReduced (k : ℕ) : Space R k →ₗ[R] ReducedSpace R k :=
  (Submodule.factor (le_sup_left : fourTerm R k ≤ fourTerm R k ⊔ oneTerm R k) :
    ((OnCircles k →₀ R) ⧸ fourTerm R k) →ₗ[R] ((OnCircles k →₀ R) ⧸ (fourTerm R k ⊔ oneTerm R k)))

/-- The projection sends the class of a diagram to its class. -/
theorem Space.toReduced_of (D : OnCircles k) :
    Space.toReduced R k (Space.of R D) = ReducedSpace.of R D :=
  rfl

/-- Every element of the space of unframed chord diagrams comes from the space of chord
diagrams. -/
theorem Space.toReduced_surjective : Function.Surjective (Space.toReduced R k) :=
  Submodule.factor_surjective (le_sup_left : fourTerm R k ≤ fourTerm R k ⊔ oneTerm R k)

/-- The class in the space of unframed chord diagrams of a family of words: the class of its
diagram when the family is a Gauss code, and zero otherwise. -/
def ReducedSpace.ofWords (w : Fin k → List ℕ) : ReducedSpace R k :=
  if h : IsCode w then ReducedSpace.of R (OnCircles.mk w h) else 0

/-- The class of a Gauss code is the class of its diagram. -/
theorem ReducedSpace.ofWords_of_isCode {w : Fin k → List ℕ} (h : IsCode w) :
    ReducedSpace.ofWords R w = ReducedSpace.of R (OnCircles.mk w h) :=
  dif_pos h

/-- The projection sends the class of a family of words to its class. -/
theorem Space.toReduced_ofWords (w : Fin k → List ℕ) :
    Space.toReduced R k (Space.ofWords R w) = ReducedSpace.ofWords R w := by
  unfold Space.ofWords ReducedSpace.ofWords
  by_cases h : IsCode w
  · rw [dif_pos h, dif_pos h, Space.toReduced_of]
  · rw [dif_neg h, dif_neg h, map_zero]

/-- Each of the standard codes stored in a chord diagram is a Gauss code of that diagram. -/
theorem OnCircles.exists_mk_of_mem {D : OnCircles k} {S : Fin k → List ℕ} (hS : S ∈ D.1) :
    ∃ h : IsCode S, OnCircles.mk S h = D := by
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  obtain ⟨v, hv, rfl⟩ := mem_codes.mp hS
  have hvc : IsCode v := hw.of_isRotated hv
  have hinj : ∀ a ∈ flat v, ∀ b ∈ flat v, (flat v).idxOf a = (flat v).idxOf b → a = b :=
    fun a ha b _ h => (List.idxOf_inj ha).mp h
  exact ⟨hvc.map _ hinj, (OnCircles.mk_map hvc _ hinj).trans
    (OnCircles.mk_eq_of_isRotated hw hvc hv)⟩

/-- A chord diagram has an isolated chord exactly when, in one of its standard codes, a word reads
`a s a v` with `s` closed; the stretches need not be sought among beginnings and ends. -/
theorem OnCircles.hasIsolatedChord_iff_exists {D : OnCircles k} :
    D.HasIsolatedChord ↔ ∃ w ∈ D.1, ∃ (c : Fin k) (a : ℕ) (s v : List ℕ),
      w c = a :: (s ++ a :: v) ∧ ∀ x ∈ s, s.count x = 2 := by
  unfold OnCircles.HasIsolatedChord
  constructor
  · rintro ⟨w, hw, c, a, -, s, -, v, -, h, hs⟩
    exact ⟨w, hw, c, a, s, v, h, hs⟩
  · rintro ⟨w, hw, c, a, s, v, h, hs⟩
    refine ⟨w, hw, c, a, ?_, s, ?_, v, ?_, h, hs⟩
    · rw [h]
      exact List.mem_cons_self
    · rw [h, List.tail_cons, List.mem_inits]
      exact List.prefix_append _ _
    · rw [h, List.mem_tails]
      exact ⟨a :: (s ++ [a]), by simp⟩

/-- A Gauss code one of whose words reads `a s a v` with `s` closed has an isolated chord. -/
theorem OnCircles.hasIsolatedChord_mk {W : Fin k → List ℕ} (hW : IsCode W) {c : Fin k} {a : ℕ}
    {s v : List ℕ} (hc : W c = a :: (s ++ a :: v)) (hs : ∀ x ∈ s, s.count x = 2) :
    (OnCircles.mk W hW).HasIsolatedChord := by
  have hmem : ∀ x ∈ s, x ∈ flat W := fun x hx =>
    mem_flat.mpr ⟨c, by rw [hc]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)⟩
  refine OnCircles.hasIsolatedChord_iff_exists.mpr ⟨standardize W, standardize_mem_codes W, c,
    (flat W).idxOf a, s.map (fun x => (flat W).idxOf x), v.map (fun x => (flat W).idxOf x), ?_, ?_⟩
  · rw [standardize_apply, hc]
    simp
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rw [count_map_of_injOn fun b hb hba => (List.idxOf_inj (hmem b hb)).mp hba]
    exact hs x hx

/-- A family of words one of whose words reads, from a suitable starting point, `a s a v` with
`s` closed has class zero in the space of unframed chord diagrams. -/
theorem ReducedSpace.ofWords_eq_zero {W : Fin k → List ℕ} {c : Fin k} {a : ℕ} {s v : List ℕ}
    (hc : W c ~r a :: (s ++ a :: v)) (hs : ∀ x ∈ s, s.count x = 2) :
    ReducedSpace.ofWords R W = 0 := by
  by_cases hW : IsCode W
  · have hrot : ∀ c', W c' ~r Function.update W c (a :: (s ++ a :: v)) c' := fun c' => by
      by_cases hc' : c' = c
      · subst hc'
        rw [Function.update_self]
        exact hc
      · rw [Function.update_of_ne hc']
    have hW' := hW.of_isRotated hrot
    rw [ReducedSpace.ofWords_of_isCode R hW, ← OnCircles.mk_eq_of_isRotated hW hW' hrot]
    exact ReducedSpace.of_eq_zero_of_hasIsolatedChord R
      (OnCircles.hasIsolatedChord_mk hW' (Function.update_self ..) hs)
  · unfold ReducedSpace.ofWords
    rw [dif_neg hW]

/-- A bilinear map on the free modules on the chord diagrams that sends a pair of diagrams to the
class, in the space of unframed chord diagrams, of their spliced Gauss codes vanishes on the
diagrams with an isolated chord in either argument. -/
theorem ReducedSpace.oneTerm_le_ker_lift_splice {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (i : Fin k) (Φ : OnCircles 1 → OnCircles k → ReducedSpace R k)
    (hΦ : ∀ (u : Fin 1 → List ℕ) (w : Fin k → List ℕ) (hu : IsCode u) (hw : IsCode w),
      Φ (OnCircles.mk u hu) (OnCircles.mk w hw)
        = ReducedSpace.ofWords R (spliceWords f g i u w)) :
    oneTerm R 1 ≤ LinearMap.ker (Finsupp.lift ((OnCircles k →₀ R) →ₗ[R] ReducedSpace R k) R
        (OnCircles 1) fun A => Finsupp.lift (ReducedSpace R k) R (OnCircles k) (Φ A)) ∧
      oneTerm R k ≤ LinearMap.ker (Finsupp.lift ((OnCircles k →₀ R) →ₗ[R] ReducedSpace R k) R
        (OnCircles 1) fun A => Finsupp.lift (ReducedSpace R k) R (OnCircles k) (Φ A)).flip := by
  constructor
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨A, hA, rfl⟩
    obtain ⟨u, hu, c, a, s, v, hshape, hs⟩ := OnCircles.hasIsolatedChord_iff_exists.mp hA
    obtain rfl : c = 0 := Subsingleton.elim _ _
    obtain ⟨huc, rfl⟩ := OnCircles.exists_mk_of_mem hu
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine Finsupp.lhom_ext fun D r => ?_
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul,
      LinearMap.zero_apply]
    rw [hΦ _ _ huc hw, ReducedSpace.ofWords_eq_zero R (c := i) (a := f a) (s := s.map f)
      (v := v.map f ++ (w i).map g) ?_ ?_, smul_zero]
    · unfold spliceWords
      rw [prependAt_self, hshape]
      simp only [List.map_cons, List.map_append, List.cons_append, List.append_assoc]
      exact List.IsRotated.refl _
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      rw [List.count_map_of_injective _ f hf]
      exact hs x hx
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨D, hD, rfl⟩
    obtain ⟨w, hw, c, a, s, v, hshape, hs⟩ := OnCircles.hasIsolatedChord_iff_exists.mp hD
    obtain ⟨hwc, rfl⟩ := OnCircles.exists_mk_of_mem hw
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine Finsupp.lhom_ext fun A r => ?_
    obtain ⟨u, hu, rfl⟩ := A.exists_mk
    simp only [LinearMap.flip_apply, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul,
      one_smul, LinearMap.zero_apply, LinearMap.smul_apply]
    have hs' : ∀ y ∈ s.map g, (s.map g).count y = 2 := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      rw [List.count_map_of_injective _ g hg]
      exact hs x hx
    rw [hΦ _ _ hu hwc]
    by_cases hci : c = i
    · subst hci
      rw [ReducedSpace.ofWords_eq_zero R (c := c) (a := g a) (s := s.map g)
        (v := v.map g ++ (u 0).map f) ?_ hs', smul_zero]
      unfold spliceWords
      rw [prependAt_self, hshape]
      refine ⟨((u 0).map f).length, ?_⟩
      rw [List.rotate_append_length_eq]
      simp
    · rw [ReducedSpace.ofWords_eq_zero R (c := c) (a := g a) (s := s.map g) (v := v.map g) ?_ hs',
        smul_zero]
      unfold spliceWords
      rw [prependAt_of_ne _ hci, hshape]
      simp only [List.map_cons, List.map_append]
      exact List.IsRotated.refl _


/-- Splicing in the empty word, the code of the diagram without chords, does not change the
class. -/
theorem Space.ofWords_spliceWords_nil (f : ℕ → ℕ) {g : ℕ → ℕ} (hg : Function.Injective g)
    (i : Fin k) (w : Fin k → List ℕ) :
    Space.ofWords R (spliceWords f g i (fun _ => []) w) = Space.ofWords R w := by
  unfold spliceWords
  rw [List.map_nil, prependAt_nil]
  exact Space.ofWords_map R w g fun _ _ _ _ h => hg h

/-- Splicing is associative on classes: splicing `u` into `v` and the result into `w` gives the
same class as splicing `v` into `w` and then `u` into the result. -/
theorem Space.ofWords_spliceWords_assoc {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ x y, f x ≠ g y) (i : Fin k) (u v : Fin 1 → List ℕ)
    (w : Fin k → List ℕ) :
    Space.ofWords R (spliceWords f g i (spliceWords f g 0 u v) w)
      = Space.ofWords R (spliceWords f g i u (spliceWords f g i v w)) := by
  have ha : Function.Injective (Sum.elim (f ∘ f) (Sum.elim (f ∘ g) g) : ℕ ⊕ ℕ ⊕ ℕ → ℕ) := by
    refine (hf.comp hf).sumElim ((hf.comp hg).sumElim hg fun x y => hfg _ _) ?_
    rintro x (y | y)
    · exact fun h => hfg x y (hf h)
    · exact hfg _ _
  have hb : Function.Injective (Sum.elim f (Sum.elim (g ∘ f) (g ∘ g)) : ℕ ⊕ ℕ ⊕ ℕ → ℕ) := by
    refine hf.sumElim ((hg.comp hf).sumElim (hg.comp hg) fun x y h => hfg x y (hg h)) ?_
    rintro x (y | y)
    · exact hfg _ _
    · exact hfg _ _
  have key := Space.ofWords_map_congr R
    (prependAt (fun c => (w c).map (Sum.inr ∘ Sum.inr)) i
      ((u 0).map Sum.inl ++ (v 0).map (Sum.inr ∘ Sum.inl)) : Fin k → List (ℕ ⊕ ℕ ⊕ ℕ))
    _ _ (fun _ _ _ _ h => ha h) (fun _ _ _ _ h => hb h)
  rw [prependAt_map, prependAt_map] at key
  have e1 : spliceWords f g i (spliceWords f g 0 u v) w
      = prependAt (fun c => ((w c).map (Sum.inr ∘ Sum.inr)).map
          (Sum.elim (f ∘ f) (Sum.elim (f ∘ g) g))) i
        (((u 0).map Sum.inl ++ (v 0).map (Sum.inr ∘ Sum.inl)).map
          (Sum.elim (f ∘ f) (Sum.elim (f ∘ g) g))) := by
    unfold spliceWords
    rw [prependAt_self]
    simp only [List.map_append, List.map_map]
    rfl
  have e2 : spliceWords f g i u (spliceWords f g i v w)
      = prependAt (fun c => ((w c).map (Sum.inr ∘ Sum.inr)).map
          (Sum.elim f (Sum.elim (g ∘ f) (g ∘ g)))) i
        (((u 0).map Sum.inl ++ (v 0).map (Sum.inr ∘ Sum.inl)).map
          (Sum.elim f (Sum.elim (g ∘ f) (g ∘ g)))) := by
    unfold spliceWords
    rw [prependAt_map, prependAt_prependAt]
    simp only [List.map_append, List.map_map]
    rfl
  rw [e1, e2, key]

/-- Splicing is commutative on classes of diagrams on one circle. -/
theorem Space.ofWords_spliceWords_comm {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ x y, f x ≠ g y) (u v : Fin 1 → List ℕ) :
    Space.ofWords R (spliceWords f g 0 u v) = Space.ofWords R (spliceWords f g 0 v u) := by
  have ha : Function.Injective (Sum.elim f g : ℕ ⊕ ℕ → ℕ) := hf.sumElim hg hfg
  have hb : Function.Injective (Sum.elim g f : ℕ ⊕ ℕ → ℕ) :=
    hg.sumElim hf fun x y h => hfg y x h.symm
  have key := Space.ofWords_map_congr R
    (fun _ => (u 0).map Sum.inl ++ (v 0).map Sum.inr : Fin 1 → List (ℕ ⊕ ℕ))
    _ _ (fun _ _ _ _ h => ha h) (fun _ _ _ _ h => hb h)
  have e1 : spliceWords f g 0 u v
      = fun _ => ((u 0).map Sum.inl ++ (v 0).map Sum.inr).map (Sum.elim f g) := by
    funext c
    obtain rfl : c = 0 := Subsingleton.elim _ _
    unfold spliceWords
    rw [prependAt_self]
    simp only [List.map_append, List.map_map]
    rfl
  rw [e1, ← key]
  apply Space.ofWords_of_isRotated
  intro c
  obtain rfl : c = 0 := Subsingleton.elim _ _
  unfold spliceWords
  rw [prependAt_self]
  refine ⟨((v 0).map f).length, ?_⟩
  rw [List.rotate_append_length_eq]
  simp only [List.map_append, List.map_map]
  rfl

/-- Splicing words into two different circles can be done in either order. -/
theorem Space.ofWords_spliceWords_spliceWords_of_ne {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ x y, f x ≠ g y) {i j : Fin k} (hij : i ≠ j)
    (u v : Fin 1 → List ℕ) (w : Fin k → List ℕ) :
    Space.ofWords R (spliceWords f g i u (spliceWords f g j v w))
      = Space.ofWords R (spliceWords f g j v (spliceWords f g i u w)) := by
  have ha : Function.Injective (Sum.elim f (Sum.elim (g ∘ f) (g ∘ g)) : ℕ ⊕ ℕ ⊕ ℕ → ℕ) := by
    refine hf.sumElim ((hg.comp hf).sumElim (hg.comp hg) fun x y h => hfg x y (hg h)) ?_
    rintro x (y | y)
    · exact hfg _ _
    · exact hfg _ _
  have hb : Function.Injective (Sum.elim (g ∘ f) (Sum.elim f (g ∘ g)) : ℕ ⊕ ℕ ⊕ ℕ → ℕ) := by
    refine (hg.comp hf).sumElim (hf.sumElim (hg.comp hg) fun x y => hfg _ _) ?_
    rintro x (y | y)
    · exact fun h => hfg y (f x) h.symm
    · exact fun h => hfg x y (hg h)
  have key := Space.ofWords_map_congr R
    (prependAt (prependAt (fun c => (w c).map (Sum.inr ∘ Sum.inr)) j
      ((v 0).map (Sum.inr ∘ Sum.inl))) i ((u 0).map Sum.inl) : Fin k → List (ℕ ⊕ ℕ ⊕ ℕ))
    _ _ (fun _ _ _ _ h => ha h) (fun _ _ _ _ h => hb h)
  rw [prependAt_map, prependAt_map, prependAt_map, prependAt_map] at key
  have e1 : spliceWords f g i u (spliceWords f g j v w)
      = prependAt (prependAt (fun c => ((w c).map (Sum.inr ∘ Sum.inr)).map
          (Sum.elim f (Sum.elim (g ∘ f) (g ∘ g)))) j
          (((v 0).map (Sum.inr ∘ Sum.inl)).map (Sum.elim f (Sum.elim (g ∘ f) (g ∘ g))))) i
        (((u 0).map Sum.inl).map (Sum.elim f (Sum.elim (g ∘ f) (g ∘ g)))) := by
    unfold spliceWords
    rw [prependAt_map]
    simp only [List.map_map]
    rfl
  have e2 : spliceWords f g j v (spliceWords f g i u w)
      = prependAt (prependAt (fun c => ((w c).map (Sum.inr ∘ Sum.inr)).map
          (Sum.elim (g ∘ f) (Sum.elim f (g ∘ g)))) j
          (((v 0).map (Sum.inr ∘ Sum.inl)).map (Sum.elim (g ∘ f) (Sum.elim f (g ∘ g))))) i
        (((u 0).map Sum.inl).map (Sum.elim (g ∘ f) (Sum.elim f (g ∘ g)))) := by
    unfold spliceWords
    rw [prependAt_map, prependAt_comm _ hij.symm]
    simp only [List.map_map]
    rfl
  rw [e1, e2, key]

/-- The number of letters after putting a word in front of the `i`-th word. -/
theorem length_flat_prependAt (w : Fin k → List ℕ) (i : Fin k) (U : List ℕ) :
    (flat (prependAt w i U)).length = U.length + (flat w).length := by
  rw [length_flat, length_flat]
  have h : ∀ c, (prependAt w i U c).length = (w c).length + if c = i then U.length else 0 := by
    intro c
    by_cases hc : c = i
    · subst hc
      rw [prependAt_self, List.length_append, if_pos rfl, add_comm]
    · rw [prependAt_of_ne _ hc, if_neg hc, add_zero]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [add_comm]

/-- The order of the diagram of a spliced code is the sum of the orders of the two diagrams. -/
theorem OnCircles.order_mk_spliceWords {f g : ℕ → ℕ} (i : Fin k) {u : Fin 1 → List ℕ}
    {w : Fin k → List ℕ} (hu : IsCode u) (hw : IsCode w)
    (h : IsCode (spliceWords f g i u w)) :
    (OnCircles.mk (spliceWords f g i u w) h).order
      = (OnCircles.mk u hu).order + (OnCircles.mk w hw).order := by
  rw [OnCircles.order_mk, OnCircles.order_mk, OnCircles.order_mk, ← length_flat, ← length_flat,
    ← length_flat]
  unfold spliceWords
  rw [length_flat_prependAt, flat_map, List.length_map, List.length_map, hw.length_flat]
  have h1 := hu.length_flat
  rw [flat_fin_one] at h1
  rw [flat_fin_one, h1]
  omega

/-- The value of a function lifted from Gauss codes to chord diagrams is its value at some Gauss
code of the diagram. -/
theorem OnCircles.lift_eq_apply_code {β : Type*} (F : (Fin k → List ℕ) → β) (D : OnCircles k) :
    ∃ (w : Fin k → List ℕ) (hw : IsCode w), OnCircles.mk w hw = D ∧ OnCircles.lift F D = F w := by
  have hspec := Classical.choose_spec D.2
  exact ⟨Classical.choose D.2, hspec.1, Subtype.ext hspec.2, rfl⟩

/-- Doubling and adding one is injective: the names given to the chords of the diagram that is
spliced in. -/
theorem injective_two_mul_add_one : Function.Injective fun a : ℕ => 2 * a + 1 := by
  intro a b h
  simp only at h
  omega

/-- Doubling is injective: the names given to the chords of the diagram that is spliced into. -/
theorem injective_two_mul : Function.Injective fun a : ℕ => 2 * a := by
  intro a b h
  simp only at h
  omega

/-- Odd and even names are different. -/
theorem two_mul_add_one_ne_two_mul (x y : ℕ) : 2 * x + 1 ≠ 2 * y := by
  omega

/-- The family of empty words is a Gauss code: the code of the diagram without chords. -/
theorem isCode_empty : IsCode (fun _ : Fin k => ([] : List ℕ)) :=
  fun _ _ h => absurd h List.not_mem_nil

/-- The bilinear map induced on the spaces of chord diagrams by splicing Gauss codes takes, at
the classes of two diagrams, the class of the spliced codes, whichever Gauss codes of the
diagrams are used. -/
theorem Space.liftQ₂OrZero_splice_of_mk {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ x y, f x ≠ g y) (i : Fin k)
    (F : (Fin 1 → List ℕ) → (Fin k → List ℕ) → Space R k)
    (hF : ∀ u w, F u w = Space.ofWords R (spliceWords f g i u w))
    {u : Fin 1 → List ℕ} {w : Fin k → List ℕ} (hu : IsCode u) (hw : IsCode w) :
    LinearMap.liftQ₂OrZero (fourTerm R 1) (fourTerm R k)
        (Finsupp.lift ((OnCircles k →₀ R) →ₗ[R] Space R k) R (OnCircles 1) fun A =>
          Finsupp.lift (Space R k) R (OnCircles k) fun D =>
            A.lift fun u => D.lift fun w => F u w)
        (Space.of R (OnCircles.mk u hu)) (Space.of R (OnCircles.mk w hw))
      = Space.ofWords R (spliceWords f g i u w) := by
  have hΦ : ∀ (u : Fin 1 → List ℕ) (w : Fin k → List ℕ) (hu : IsCode u) (hw : IsCode w),
      (OnCircles.mk u hu).lift (fun u' => (OnCircles.mk w hw).lift fun w' => F u' w')
        = (LinearMap.id : Space R k →ₗ[R] Space R k)
          (Space.ofWords R (spliceWords f g i u w)) := by
    intro u w hu hw
    obtain ⟨u', hu', hA, h1⟩ := OnCircles.lift_eq_apply_code
      (fun u' => (OnCircles.mk w hw).lift fun w' => F u' w') (OnCircles.mk u hu)
    obtain ⟨w', hw', hD, h2⟩ := OnCircles.lift_eq_apply_code
      (fun w' => F u' w') (OnCircles.mk w hw)
    rw [h1, h2, hF]
    exact Space.ofWords_spliceWords_congr R hf hg hfg i hu hu' hw hw' hA hD
  have hker := Space.fourTerm_le_ker_lift_splice R LinearMap.id hf hg hfg i
    (fun A D => A.lift fun u' => D.lift fun w' => F u' w') hΦ
  have h := LinearMap.liftQ₂OrZero_mk hker.1 hker.2 (single (OnCircles.mk u hu) (1 : R))
    (single (OnCircles.mk w hw) (1 : R))
  simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul] at h
  rw [hΦ u w hu hw] at h
  exact h

/-- The bilinear map induced on the spaces of unframed chord diagrams by splicing Gauss codes
takes, at the classes of two diagrams, the class of the spliced codes, whichever Gauss codes of
the diagrams are used. -/
theorem ReducedSpace.liftQ₂OrZero_splice_of_mk {f g : ℕ → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hfg : ∀ x y, f x ≠ g y) (i : Fin k)
    (F : (Fin 1 → List ℕ) → (Fin k → List ℕ) → ReducedSpace R k)
    (hF : ∀ u w, F u w = ReducedSpace.ofWords R (spliceWords f g i u w))
    {u : Fin 1 → List ℕ} {w : Fin k → List ℕ} (hu : IsCode u) (hw : IsCode w) :
    LinearMap.liftQ₂OrZero (fourTerm R 1 ⊔ oneTerm R 1) (fourTerm R k ⊔ oneTerm R k)
        (Finsupp.lift ((OnCircles k →₀ R) →ₗ[R] ReducedSpace R k) R (OnCircles 1) fun A =>
          Finsupp.lift (ReducedSpace R k) R (OnCircles k) fun D =>
            A.lift fun u => D.lift fun w => F u w)
        (ReducedSpace.of R (OnCircles.mk u hu)) (ReducedSpace.of R (OnCircles.mk w hw))
      = ReducedSpace.ofWords R (spliceWords f g i u w) := by
  have hΦ : ∀ (u : Fin 1 → List ℕ) (w : Fin k → List ℕ) (hu : IsCode u) (hw : IsCode w),
      (OnCircles.mk u hu).lift (fun u' => (OnCircles.mk w hw).lift fun w' => F u' w')
        = ReducedSpace.ofWords R (spliceWords f g i u w) := by
    intro u w hu hw
    obtain ⟨u', hu', hA, h1⟩ := OnCircles.lift_eq_apply_code
      (fun u' => (OnCircles.mk w hw).lift fun w' => F u' w') (OnCircles.mk u hu)
    obtain ⟨w', hw', hD, h2⟩ := OnCircles.lift_eq_apply_code
      (fun w' => F u' w') (OnCircles.mk w hw)
    rw [h1, h2, hF, ← Space.toReduced_ofWords, ← Space.toReduced_ofWords,
      Space.ofWords_spliceWords_congr R hf hg hfg i hu hu' hw hw' hA hD]
  have hΦ' : ∀ (u : Fin 1 → List ℕ) (w : Fin k → List ℕ) (hu : IsCode u) (hw : IsCode w),
      (OnCircles.mk u hu).lift (fun u' => (OnCircles.mk w hw).lift fun w' => F u' w')
        = Space.toReduced R k (Space.ofWords R (spliceWords f g i u w)) := by
    intro u w hu hw
    rw [hΦ u w hu hw, Space.toReduced_ofWords]
  have hker4 := Space.fourTerm_le_ker_lift_splice R (Space.toReduced R k) hf hg hfg i
    (fun A D => A.lift fun u' => D.lift fun w' => F u' w') hΦ'
  have hker1 := ReducedSpace.oneTerm_le_ker_lift_splice R hf hg i
    (fun A D => A.lift fun u' => D.lift fun w' => F u' w') hΦ
  have h := LinearMap.liftQ₂OrZero_mk (sup_le hker4.1 hker1.1) (sup_le hker4.2 hker1.2)
    (single (OnCircles.mk u hu) (1 : R)) (single (OnCircles.mk w hw) (1 : R))
  simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul] at h
  rw [hΦ u w hu hw] at h
  exact h

end ChordDiagram

end
