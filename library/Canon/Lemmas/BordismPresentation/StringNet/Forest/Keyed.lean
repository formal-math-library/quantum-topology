import Canon.Lemmas.BordismPresentation.StringNet.Words.Glue
import Mathlib.Data.List.Rotate

/-!
# Values of planar pictures with one node

A picture in a cell with a node and non-crossing strands is recorded by its word of legs, each leg
with a key: the legs of the node have keys of their own, the two ends of a strand a common one.
The values of such pictures are generated from the value of the node by rotation and by the
insertion of parallel strands of one letter.

## Main definitions and results

* `LetterPairing.IsForest`: a word of keyed legs and its value.
* `LetterPairing.IsForest.exists_turn`: such a picture is a rotation of the node or of a picture
  with a strand in front.
* `LetterPairing.IsForest.pairAt`: a strand inserted anywhere.
* `LetterPairing.IsForest.mapKey`: the keys may be renamed.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w v u z

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}
  {flip : ι → ι} {κ : Type z}

namespace LetterPairing

variable (P : LetterPairing o flip)

/-- The value of a picture with keyed legs: generated from the node with its value by rotation
and by a strand with a new key at the front. -/
inductive IsForest (nl : List (ι × κ)) (f : listObj o [] ⟶ listObj o (nl.map Prod.fst)) :
    List (ι × κ) → (L : List ι) → (listObj o [] ⟶ listObj o L) → Prop
  /-- The node. -/
  | node : IsForest nl f nl (nl.map Prod.fst) f
  /-- A rotated picture. -/
  | turn {U V : List (ι × κ)} {L L' : List ι} {c : listObj o [] ⟶ listObj o L}
      (h : L = U.map Prod.fst ++ V.map Prod.fst) (h' : L' = V.map Prod.fst ++ U.map Prod.fst) :
      IsForest nl f (U ++ V) L c →
      IsForest nl f (V ++ U) L' (P.turn (U.map Prod.fst) (V.map Prod.fst) h h' c)
  /-- A strand in front. -/
  | pair {M : List (ι × κ)} {L L' : List ι} {c : listObj o [] ⟶ listObj o L} (a : ι) (k : κ)
      (h : L = [] ++ ([] ++ L)) (h' : L' = [] ++ ([flip a, a] ++ L)) :
      IsForest nl f M L c → k ∉ M.map Prod.snd →
      IsForest nl f ((flip a, k) :: (a, k) :: M) L' (c ≫ inWord [] L h h' (P.unit a))

namespace IsForest

variable {P} {nl : List (ι × κ)} {f : listObj o [] ⟶ listObj o (nl.map Prod.fst)}
  {l l' : List (ι × κ)} {L L' : List ι} {c : listObj o [] ⟶ listObj o L}

/-- The word of a picture is the word of its legs. -/
theorem letters_eq (hF : P.IsForest nl f l L c) : L = l.map Prod.fst := by
  induction hF with
  | node => rfl
  | turn h h' _ _ => rw [h', List.map_append]
  | pair a k h h' _ _ ih => subst ih; simpa using h'

/-- A picture spelled with other lists. -/
theorem congr (hF : P.IsForest nl f l L c) (e : l = l') (e' : L = L')
    {c' : listObj o [] ⟶ listObj o L'} (hc : c ≫ (castIso o e').hom = c') :
    P.IsForest nl f l' L' c' := by
  subst e e' hc
  simpa using hF

/-- The legs are those of the node and an even number more. -/
theorem length_le (hF : P.IsForest nl f l L c) : nl.length ≤ l.length := by
  induction hF with
  | node => exact le_rfl
  | turn h h' _ ih =>
    simp only [List.length_append] at ih ⊢
    omega
  | pair a k h h' _ _ ih => simp only [List.length_cons]; omega

/-- The keys of the node are among the keys. -/
theorem key_subset (hF : P.IsForest nl f l L c) : nl.map Prod.snd ⊆ l.map Prod.snd := by
  induction hF with
  | node => exact List.Subset.refl _
  | turn h h' _ ih =>
    intro x hx
    have := ih hx
    simp only [List.map_append, List.mem_append] at this ⊢
    tauto
  | pair a k h h' _ _ ih =>
    exact fun x hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hx))

/-- A key of the node occurs once, another key twice. -/
theorem count_key [DecidableEq κ] (hF : P.IsForest nl f l L c) (k : κ) :
    (l.map Prod.snd).count k = (nl.map Prod.snd).count k ∧ k ∈ nl.map Prod.snd ∨
      ((l.map Prod.snd).count k = 0 ∨ (l.map Prod.snd).count k = 2) ∧ k ∉ nl.map Prod.snd := by
  induction hF with
  | node =>
    by_cases hk : k ∈ nl.map Prod.snd
    · exact .inl ⟨rfl, hk⟩
    · exact .inr ⟨.inl (List.count_eq_zero.2 hk), hk⟩
  | @turn U V L L' c h h' _ ih =>
    rwa [((List.perm_append_comm (l₁ := V) (l₂ := U)).map Prod.snd).count_eq]
  | @pair M L L' c a k' h h' hM hk ih =>
    have h0 : (M.map Prod.snd).count k' = 0 := List.count_eq_zero.2 hk
    by_cases hkk : k' = k
    · subst hkk
      refine .inr ⟨.inr ?_, fun hn => hk (hM.key_subset hn)⟩
      simp [h0]
    · simpa [hkk] using ih

/-- A key which is not one of the node occurs at two legs. -/
theorem duplicate_key (hF : P.IsForest nl f l L c) {k : κ} (hk : k ∉ nl.map Prod.snd)
    (hm : k ∈ l.map Prod.snd) : List.Duplicate k (l.map Prod.snd) := by
  classical
  have h0 : 0 < (l.map Prod.snd).count k := List.count_pos_iff.2 hm
  rw [List.duplicate_iff_two_le_count]
  rcases hF.count_key k with ⟨-, h⟩ | ⟨h | h, -⟩
  · exact absurd h hk
  · omega
  · omega

/-- Successive rotations of a word of keyed legs are one rotation. -/
theorem exists_turn_turn (hP : P.IsCyclic) {A B U V : List (ι × κ)} {L₀ L₁ L₂ : List ι}
    (h : L₀ = A.map Prod.fst ++ B.map Prod.fst) (h' : L₁ = B.map Prod.fst ++ A.map Prod.fst)
    (e : B ++ A = U ++ V) (k : L₁ = U.map Prod.fst ++ V.map Prod.fst)
    (k' : L₂ = V.map Prod.fst ++ U.map Prod.fst) (a : listObj o [] ⟶ listObj o L₀) :
    ∃ U' V', A ++ B = U' ++ V' ∧ V ++ U = V' ++ U' ∧
      ∃ (g : L₀ = U'.map Prod.fst ++ V'.map Prod.fst)
        (g' : L₂ = V'.map Prod.fst ++ U'.map Prod.fst),
        P.turn (U.map Prod.fst) (V.map Prod.fst) k k'
            (P.turn (A.map Prod.fst) (B.map Prod.fst) h h' a) =
          P.turn (U'.map Prod.fst) (V'.map Prod.fst) g g' a := by
  rcases List.append_eq_append_iff.1 e with ⟨R, hU, hA⟩ | ⟨R, hB, hV⟩
  · subst hU hA
    refine ⟨R, V ++ B, by simp, by simp, ?_⟩
    simp only [List.map_append] at h h' k k' ⊢
    subst h h' k'
    refine ⟨by simp, by simp, ?_⟩
    have key := P.turn_append (U := B.map Prod.fst) (V := R.map Prod.fst) (W := V.map Prod.fst)
      (L := B.map Prod.fst ++ (R.map Prod.fst ++ V.map Prod.fst))
      (L' := (R.map Prod.fst ++ V.map Prod.fst) ++ B.map Prod.fst)
      (L'' := V.map Prod.fst ++ (B.map Prod.fst ++ R.map Prod.fst)) rfl rfl
      (by simp) (by simp) k rfl
      (P.turn (R.map Prod.fst ++ V.map Prod.fst) (B.map Prod.fst) rfl rfl a)
    rw [hP] at key
    exact key.symm
  · subst hB hV
    refine ⟨A ++ U, R, by simp, by simp, ?_⟩
    simp only [List.map_append] at h h' k k' ⊢
    refine ⟨by simp [h], by simp [k'], ?_⟩
    exact P.turn_append h h' k k' _ _ a

/-- A picture is a rotation of the node or of a picture with a strand in front. -/
theorem exists_turn (hP : P.IsCyclic) (hF : P.IsForest nl f l L c) :
    (∃ U V, nl = U ++ V ∧ l = V ++ U ∧
      ∃ (g : nl.map Prod.fst = U.map Prod.fst ++ V.map Prod.fst)
        (g' : L = V.map Prod.fst ++ U.map Prod.fst),
        c = P.turn (U.map Prod.fst) (V.map Prod.fst) g g' f) ∨
    ∃ (a : ι) (k : κ) (M : List (ι × κ)) (L₀ L₁ : List ι) (c₀ : listObj o [] ⟶ listObj o L₀)
      (U V : List (ι × κ)),
      P.IsForest nl f M L₀ c₀ ∧ k ∉ M.map Prod.snd ∧
      (flip a, k) :: (a, k) :: M = U ++ V ∧ l = V ++ U ∧
      ∃ (e : L₀ = [] ++ ([] ++ L₀)) (e' : L₁ = [] ++ ([flip a, a] ++ L₀))
        (g : L₁ = U.map Prod.fst ++ V.map Prod.fst)
        (g' : L = V.map Prod.fst ++ U.map Prod.fst),
        c = P.turn (U.map Prod.fst) (V.map Prod.fst) g g'
          (c₀ ≫ inWord [] L₀ e e' (P.unit a)) := by
  induction hF with
  | node => exact .inl ⟨[], nl, rfl, by simp, by simp, by simp, by simp [P.turn_nil]⟩
  | @turn A B L L' c h h' _ ih =>
    rcases ih with ⟨U, V, hnl, hl, g, g', rfl⟩ |
      ⟨a, k, M, L₀, L₁, c₀, U, V, hc₀, hk, hM, hl, e, e', g, g', rfl⟩
    · obtain ⟨U', V', h1, h2, q, q', e1⟩ := exists_turn_turn hP g g' hl.symm h h' f
      exact .inl ⟨U', V', hnl.trans h1, h2, q, q', e1⟩
    · obtain ⟨U', V', h1, h2, q, q', e1⟩ := exists_turn_turn hP g g' hl.symm h h'
        (c₀ ≫ inWord [] L₀ e e' (P.unit a))
      exact .inr ⟨a, k, M, L₀, L₁, c₀, U', V', hc₀, hk, hM.trans h1, h2, e, e', q, q', e1⟩
  | @pair M L L' c a k h h' hM hk ih =>
    have hL := (pair a k h h' hM hk).letters_eq
    exact .inr ⟨a, k, M, L, L', c, [], _, hM, hk, rfl, (List.append_nil _).symm, h, h',
      by simpa using hL, by simpa using hL, by simp [P.turn_nil]⟩

/-- A strand in front of the legs that are carried round is carried round. -/
theorem turn_unit_front (hP : P.IsCyclic) (a : ι) {U V L₀ L₁ L L₂ : List ι}
    (e : L₀ = [] ++ ([] ++ L₀)) (e' : L₁ = [] ++ ([flip a, a] ++ L₀)) (h : L₀ = U ++ V)
    (g : L₁ = ([flip a, a] ++ U) ++ V) (g' : L₂ = V ++ ([flip a, a] ++ U)) (h' : L = V ++ U)
    (k : L = V ++ ([] ++ U)) (k' : L₂ = V ++ ([flip a, a] ++ U))
    (c₀ : listObj o [] ⟶ listObj o L₀) :
    P.turn ([flip a, a] ++ U) V g g' (c₀ ≫ inWord [] L₀ e e' (P.unit a)) =
      P.turn U V h h' c₀ ≫ inWord V U k k' (P.unit a) :=
  turn_comp_left hP (A := []) (B := V) (W := L₀) (S := U) h h' g g' e e' h k k'
    (List.append_nil V).symm (by simp) rfl c₀ (P.unit a)

/-- A strand inserted anywhere. -/
theorem pairAt (hP : P.IsCyclic) {A B : List (ι × κ)} (hF : P.IsForest nl f (A ++ B) L c) (a : ι)
    {k : κ} (hk : k ∉ (A ++ B).map Prod.snd) (h : L = A.map Prod.fst ++ ([] ++ B.map Prod.fst))
    (h' : L' = A.map Prod.fst ++ ([flip a, a] ++ B.map Prod.fst)) :
    P.IsForest nl f (A ++ (flip a, k) :: (a, k) :: B) L'
      (c ≫ inWord (A.map Prod.fst) (B.map Prod.fst) h h' (P.unit a)) := by
  have h1 : P.IsForest nl f (B ++ A) (B.map Prod.fst ++ A.map Prod.fst) _ :=
    hF.turn (U := A) (V := B) (by simpa using h) rfl
  have hk' : k ∉ (B ++ A).map Prod.snd := by
    simp only [List.map_append, List.mem_append] at hk ⊢
    tauto
  have h2 := h1.pair a k (by simp) rfl hk'
  have h3 : P.IsForest nl f (A ++ (flip a, k) :: (a, k) :: B) L' _ :=
    IsForest.turn (U := (flip a, k) :: (a, k) :: B) (V := A) (by simp) (by simp [h']) h2
  refine h3.congr rfl rfl ?_
  simp only [castIso_refl, Iso.refl_hom, Category.comp_id]
  refine (turn_unit_front hP a (U := B.map Prod.fst) (V := A.map Prod.fst)
    (L := L) (h := rfl) (h' := by simpa using h) (k := h) (k' := h') (g := by simp)
    (g' := by simpa using h') (e := by simp) (e' := rfl) _).trans ?_
  rw [hP]

/-- The keys may be renamed, those of the node kept, without two keys becoming one. -/
theorem mapKey (hF : P.IsForest nl f l L c) (σ : κ → κ)
    (hnl : ∀ x ∈ nl, σ x.2 = x.2)
    (hσ : Set.InjOn σ {k | k ∈ l.map Prod.snd}) :
    P.IsForest nl f (l.map fun x => (x.1, σ x.2)) L c := by
  induction hF with
  | node =>
    have e : nl.map (fun x => (x.1, σ x.2)) = nl :=
      (List.map_congr_left fun x hx => show (x.1, σ x.2) = id x from Prod.ext rfl (hnl x hx)).trans
        (List.map_id nl)
    exact node.congr e.symm rfl (by simp)
  | @turn U V L L' c h h' _ ih =>
    have hh := ih (by simpa [or_comm] using hσ)
    rw [List.map_append] at hh ⊢
    have := IsForest.turn (U := U.map fun x => (x.1, σ x.2)) (V := V.map fun x => (x.1, σ x.2))
      (L' := L') (by simpa [Function.comp_def] using h) (by simpa [Function.comp_def] using h') hh
    simpa [Function.comp_def] using this
  | @pair M L L' c a k h h' hM hk ih =>
    refine pair a (σ k) h h' (ih (hσ.mono fun x hx => ?_)) ?_
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    · intro hmem
      simp only [List.map_map, List.mem_map, Function.comp] at hmem
      obtain ⟨x, hx, e⟩ := hmem
      refine hk (List.mem_map.2 ⟨x, hx, ?_⟩)
      exact hσ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx)))
        List.mem_cons_self e

end IsForest

end LetterPairing

end BordismPresentation.StringNets
