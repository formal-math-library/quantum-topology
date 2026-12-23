/-
Threadings of unoriented sliced words by colours prescribed at their crossings.
-/
import Canon.Other.Proofs.Knot.Tangle.UnorientedSliced
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.List.Range

/-!
# Threadings of unoriented words

For colours at the four corners of every crossing, a word of slices carries a line of colours at
the bottom to the lines at the top that its strands allow, a minimum having either colour.  As
the crossings only enter through these colours, two words with the same threadings after a
renumbering of crossings of equal types draw the same picture.

## Main definitions

* `Canon.UnorientedWord.threads`: the top lines allowed by a word, with multiplicity.
* `Canon.UnorientedWord.SamePicture`: equal threadings under renumbered and turned crossings.

## Main results

* `Canon.UnorientedWord.threads_append`, `Canon.UnorientedWord.threads_whisker`
* `Canon.UnorientedWord.SamePicture.context`
-/

namespace Canon.UnorientedWord

open UnorientedSlicedTangle

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The types of the crossings of a word, from the bottom. -/
def flags : List UnorientedSlice → List Bool
  | [] => []
  | ⟨_, .crossing o, _⟩ :: w => o :: flags w
  | ⟨_, .cup, _⟩ :: w => flags w
  | ⟨_, .cap, _⟩ :: w => flags w

/-- The lines at the top to which a word carries the line `S`, the corners lower right, upper
right, upper left and lower left of the crossings having the colours `C`, from the bottom. -/
def threads : List UnorientedSlice → List (Fin 4 → K) → List K → Multiset (List K)
  | [], [], S => {S}
  | [], _ :: _, _ => 0
  | ⟨_, .crossing _, _⟩ :: _, [], _ => 0
  | ⟨l, .crossing _, r⟩ :: w, c :: C, S =>
    if S.length = l + (2 + r) ∧ (S.drop l).take 2 = [c 3, c 0] then
      threads w C (S.take l ++ ([c 2, c 1] ++ S.drop (l + 2))) else 0
  | ⟨l, .cup, r⟩ :: w, C, S =>
    if S.length = l + (0 + r) then
      (Finset.univ : Finset K).val.bind fun a => threads w C (S.take l ++ ([a, a] ++ S.drop l)) else 0
  | ⟨l, .cap, r⟩ :: w, C, S =>
    if S.length = l + (2 + r) ∧ ∃ a, (S.drop l).take 2 = [a, a] then
      threads w C (S.take l ++ S.drop (l + 2)) else 0

@[simp]
theorem flags_append : ∀ u v : List UnorientedSlice, flags (u ++ v) = flags u ++ flags v
  | [], v => rfl
  | ⟨l, .crossing o, r⟩ :: u, v => by simp [flags, flags_append u v]
  | ⟨l, .cup, r⟩ :: u, v => by simp [flags, flags_append u v]
  | ⟨l, .cap, r⟩ :: u, v => by simp [flags, flags_append u v]

@[simp]
theorem flags_whisker (a b : ℕ) :
    ∀ w : List UnorientedSlice, flags (w.map (·.whisker a b)) = flags w
  | [] => rfl
  | ⟨_, .crossing o, _⟩ :: w => congrArg (o :: ·) (flags_whisker a b w)
  | ⟨_, .cup, _⟩ :: w | ⟨_, .cap, _⟩ :: w => flags_whisker a b w

/-- A word put on top of another. -/
theorem threads_append : ∀ (u v : List UnorientedSlice) (C C' : List (Fin 4 → K)) (S : List K),
    C.length = (flags u).length → threads (u ++ v) (C ++ C') S = (threads u C S).bind (threads v C')
  | [], v, C, C', S, h => by
    obtain rfl : C = [] := by simpa [flags] using h
    simp [threads]
  | ⟨l, .crossing o, r⟩ :: u, v, [], C', S, h => by simp [flags] at h
  | ⟨l, .crossing o, r⟩ :: u, v, c :: C, C', S, h => by
    simp only [List.cons_append, threads]
    split_ifs
    · exact threads_append u v C C' _ (by simpa [flags] using h)
    · rfl
  | ⟨l, .cup, r⟩ :: u, v, C, C', S, h => by
    simp only [List.cons_append, threads]
    split_ifs
    · rw [Multiset.bind_assoc]
      exact Multiset.bind_congr fun a _ => threads_append u v C C' _ (by simpa [flags] using h)
    · rfl
  | ⟨l, .cap, r⟩ :: u, v, C, C', S, h => by
    simp only [List.cons_append, threads]
    split_ifs
    · exact threads_append u v C C' _ (by simpa [flags] using h)
    · rfl

omit [Fintype K] [DecidableEq K] in
private theorem take_add_append (P S Q : List K) {l : ℕ} (h : l ≤ S.length) :
    (P ++ (S ++ Q)).take (P.length + l) = P ++ S.take l := by
  rw [List.take_length_add_append, List.take_append_of_le_length h]

omit [Fintype K] [DecidableEq K] in
private theorem drop_add_append (P S Q : List K) {l : ℕ} (h : l ≤ S.length) :
    (P ++ (S ++ Q)).drop (P.length + l) = S.drop l ++ Q := by
  rw [List.drop_length_add_append, List.drop_append_of_le_length h]

/-- A word between vertical strands leaves their colours alone. -/
theorem threads_whisker : ∀ (w : List UnorientedSlice) (C : List (Fin 4 → K)) (P S Q : List K),
    threads (w.map (·.whisker P.length Q.length)) C (P ++ (S ++ Q)) =
      (threads w C S).map fun T => P ++ (T ++ Q)
  | [], [], P, S, Q => by simp [threads]
  | [], c :: C, P, S, Q => by simp [threads]
  | ⟨l, .crossing o, r⟩ :: w, [], P, S, Q => rfl
  | ⟨l, .crossing o, r⟩ :: w, c :: C, P, S, Q => by
    show threads (⟨P.length + l, .crossing o, r + Q.length⟩ :: w.map (·.whisker P.length Q.length)) _ _ = _
    simp only [threads]
    by_cases hl : S.length = l + (2 + r)
    · have e₂ : ((P ++ (S ++ Q)).drop (P.length + l)).take 2 = (S.drop l).take 2 := by
        rw [drop_add_append P S Q (by omega), List.take_append_of_le_length
          (by rw [List.length_drop]; omega)]
      by_cases hc : (S.drop l).take 2 = [c 3, c 0]
      · rw [if_pos ⟨by simp; omega, by rw [e₂, hc]⟩, if_pos ⟨hl, hc⟩,
          take_add_append P S Q (by omega), add_assoc, drop_add_append P S Q (by omega),
          ← threads_whisker w C P _ Q]
        simp [List.append_assoc]
      · rw [if_neg fun h => hc (by rw [← e₂, h.2]), if_neg fun h => hc h.2, Multiset.map_zero]
    · rw [if_neg fun h => hl (by have := h.1; simp at this; omega), if_neg fun h => hl h.1,
        Multiset.map_zero]
  | ⟨l, .cup, r⟩ :: w, C, P, S, Q => by
    show threads (⟨P.length + l, .cup, r + Q.length⟩ :: w.map (·.whisker P.length Q.length)) _ _ = _
    simp only [threads]
    by_cases hl : S.length = l + (0 + r)
    · rw [if_pos (by simp; omega), if_pos hl, Multiset.map_bind,
        take_add_append P S Q (by omega), drop_add_append P S Q (by omega)]
      refine Multiset.bind_congr fun a _ => ?_
      rw [← threads_whisker w C P _ Q]
      simp [List.append_assoc]
    · rw [if_neg fun h => hl (by simp at h; omega), if_neg hl, Multiset.map_zero]
  | ⟨l, .cap, r⟩ :: w, C, P, S, Q => by
    show threads (⟨P.length + l, .cap, r + Q.length⟩ :: w.map (·.whisker P.length Q.length)) _ _ = _
    simp only [threads]
    by_cases hl : S.length = l + (2 + r)
    · have e₂ : ((P ++ (S ++ Q)).drop (P.length + l)).take 2 = (S.drop l).take 2 := by
        rw [drop_add_append P S Q (by omega), List.take_append_of_le_length
          (by rw [List.length_drop]; omega)]
      by_cases hc : ∃ a, (S.drop l).take 2 = [a, a]
      · rw [if_pos ⟨by simp; omega, by rw [e₂]; exact hc⟩, if_pos ⟨hl, hc⟩,
          take_add_append P S Q (by omega), add_assoc, drop_add_append P S Q (by omega),
          ← threads_whisker w C P _ Q]
        simp [List.append_assoc]
      · rw [if_neg fun h => hc (by rw [← e₂]; exact h.2), if_neg fun h => hc h.2,
          Multiset.map_zero]
    · rw [if_neg fun h => hl (by have := h.1; simp at this; omega), if_neg fun h => hl h.1,
        Multiset.map_zero]

/-- Every line at the top has as many places as the word has ends there. -/
theorem length_of_mem_threads : ∀ {n m : ℕ} {w : List UnorientedSlice}, IsPath n w m →
    ∀ {C : List (Fin 4 → K)} {S T : List K}, T ∈ threads w C S → S.length = n → T.length = m
  | n, m, [], h, [], S, T, hT, hS => by
    obtain rfl : T = S := by simpa [threads] using hT
    exact hS.trans h
  | n, m, [], h, c :: C, S, T, hT, hS => by simp [threads] at hT
  | n, m, ⟨l, .crossing o, r⟩ :: w, h, [], S, T, hT, hS => by simp [threads] at hT
  | n, m, ⟨l, .crossing o, r⟩ :: w, h, c :: C, S, T, hT, hS => by
    simp only [threads] at hT
    split_ifs at hT with hg
    · refine length_of_mem_threads h.2 hT ?_
      simp [UnorientedSlice.tgt, UnorientedGenerator.tgt]
      omega
    · simp at hT
  | n, m, ⟨l, .cup, r⟩ :: w, h, C, S, T, hT, hS => by
    simp only [threads] at hT
    split_ifs at hT with hg
    · obtain ⟨a, -, ha⟩ := Multiset.mem_bind.1 hT
      refine length_of_mem_threads h.2 ha ?_
      simp [UnorientedSlice.tgt, UnorientedGenerator.tgt]
      omega
    · simp at hT
  | n, m, ⟨l, .cap, r⟩ :: w, h, C, S, T, hT, hS => by
    simp only [threads] at hT
    split_ifs at hT with hg
    · refine length_of_mem_threads h.2 hT ?_
      simp [UnorientedSlice.tgt, UnorientedGenerator.tgt]
      omega
    · simp at hT

/-- Renaming the colours. -/
theorem threads_map {K' : Type*} [Fintype K'] [DecidableEq K'] (g : K ≃ K') :
    ∀ (w : List UnorientedSlice) (C : List (Fin 4 → K)) (S : List K),
      threads w (C.map (g ∘ ·)) (S.map g) = (threads w C S).map (List.map g)
  | [], [], S => by simp [threads]
  | [], c :: C, S => by simp [threads]
  | ⟨l, .crossing o, r⟩ :: w, [], S => by simp [threads]
  | ⟨l, .crossing o, r⟩ :: w, c :: C, S => by
    simp only [List.map_cons, threads, List.length_map, ← List.map_drop, ← List.map_take,
      Function.comp_apply]
    by_cases hc : S.length = l + (2 + r) ∧ (S.drop l).take 2 = [c 3, c 0]
    · rw [if_pos ⟨hc.1, by rw [hc.2]; rfl⟩, if_pos hc, ← threads_map g w C]
      simp
    · rw [if_neg fun h => hc ⟨h.1, List.map_injective_iff.2 g.injective (h.2.trans (by rfl))⟩,
        if_neg hc, Multiset.map_zero]
  | ⟨l, .cup, r⟩ :: w, C, S => by
    simp only [threads, List.length_map, ← List.map_drop, ← List.map_take]
    split_ifs
    · rw [Multiset.map_bind, show (Finset.univ : Finset K').val = (Finset.univ : Finset K).val.map g
        by rw [← Finset.map_univ_equiv g]; rfl, Multiset.bind_map]
      refine Multiset.bind_congr fun a _ => ?_
      rw [← threads_map g w C]
      simp
    · simp
  | ⟨l, .cap, r⟩ :: w, C, S => by
    simp only [threads, List.length_map, ← List.map_drop, ← List.map_take]
    by_cases hc : S.length = l + (2 + r) ∧ ∃ a, (S.drop l).take 2 = [a, a]
    · obtain ⟨a, ha⟩ := hc.2
      rw [if_pos ⟨hc.1, g a, by rw [ha]; rfl⟩, if_pos hc, ← threads_map g w C]
      simp
    · rw [if_neg fun ⟨h, a, ha⟩ => hc ⟨h, g.symm a, List.map_injective_iff.2 g.injective
        (ha.trans (by simp))⟩, if_neg hc, Multiset.map_zero]

/-- The word `B` draws the picture of `A`: in order, each crossing of `B` is a crossing `i` of
`A` seen after `s` quarter turns, which changes its type when `s` is odd, and with colours given
at the corners of these crossings the two have equal threadings. -/
def SamePicture (A B : List UnorientedSlice) : Prop :=
  ∃ J : List (ℕ × Fin 4), (J.map Prod.fst).Perm (List.range (flags A).length) ∧
    flags B = J.map (fun x => xor ((flags A).getD x.1 false) (decide (x.2 = 1 ∨ x.2 = 3))) ∧
    ∀ (K : Type) [Fintype K] [DecidableEq K] (F : ℕ → Fin 4 → K),
      threads A ((List.range (flags A).length).map F) [] =
        threads B (J.map fun x q => F x.1 (q + x.2)) []

/-- The same picture between vertical strands, below and above other words. -/
theorem SamePicture.context {A B pre post : List UnorientedSlice} {l r : ℕ}
    (h : SamePicture A B) (hp : IsPath 0 pre (l + r)) :
    SamePicture (pre ++ (A.map (·.whisker l r) ++ post))
      (pre ++ (B.map (·.whisker l r) ++ post)) := by
  obtain ⟨J, hJ, hfl, hthreads⟩ := h
  set p := (flags pre).length with hp'
  set n := (flags A).length with hn
  set q := (flags post).length with hq
  have hJn : ∀ x ∈ J, x.1 < n := fun x hx =>
    List.mem_range.1 (hJ.subset (List.mem_map.2 ⟨x, hx, rfl⟩))
  have hlen : (flags B).length = J.length := by rw [hfl, List.length_map]
  have hr : List.range (p + (n + q)) =
      List.range p ++ ((List.range n).map (p + ·) ++ ((List.range q).map (n + ·)).map (p + ·)) := by
    rw [List.range_add, List.range_add (n := n) (m := q), List.map_append]
  refine ⟨(List.range p).map (·, 0) ++ (J.map (fun x => (p + x.1, x.2)) ++
    (((List.range q).map (n + ·)).map (p + ·)).map (·, 0)), ?_, ?_, fun K _ _ F => ?_⟩
  · simp only [flags_append, flags_whisker, List.length_append, ← hp', ← hn, ← hq, hr,
      List.map_append, List.map_map, Function.comp_def, List.map_id']
    refine List.Perm.append_left _ (List.Perm.append_right _ ?_)
    simpa [Function.comp_def] using hJ.map (p + ·)
  · simp only [flags_append, flags_whisker, List.map_append, List.map_map, hfl]
    congr 1
    · refine (List.ext_getElem (by simp [hp']) fun i h₁ h₂ => ?_).symm
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h₂, List.getElem?_eq_getElem h₂]
    congr 1
    · refine List.map_congr_left fun x hx => ?_
      have := hJn x hx
      simp only [Function.comp_apply, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
      simp [hp']
    · refine (List.ext_getElem (by simp [hq]) fun i h₁ h₂ => ?_).symm
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply,
        List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      simp [hp', hn, List.getElem?_eq_getElem h₂]
  · simp only [flags_append, flags_whisker, List.length_append, ← hp', ← hn, ← hq, hr,
      List.map_append, List.map_map, Function.comp_def, Fin.add_zero]
    rw [threads_append _ _ _ _ _ (by simp [hp']), threads_append _ _ _ _ _ (by simp [hp'])]
    refine Multiset.bind_congr fun M hM => ?_
    rw [threads_append _ _ _ _ _ (by simp [hn]), threads_append _ _ _ _ _ (by simp [hlen])]
    have hM' : M.length = l + r := length_of_mem_threads hp hM rfl
    obtain ⟨P, Q, rfl, hP, hQ⟩ : ∃ P Q, M = P ++ ([] ++ Q) ∧ P.length = l ∧ Q.length = r :=
      ⟨M.take l, M.drop l, by simp, by simp; omega, by simp; omega⟩
    subst hP hQ
    rw [threads_whisker, threads_whisker, hthreads K (fun i => F (p + i))]

end Canon.UnorientedWord
