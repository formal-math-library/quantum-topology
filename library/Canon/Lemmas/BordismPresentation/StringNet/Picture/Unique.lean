/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BordismPresentation.StringNet.Picture.Read

/-!
# A planar picture has one value

When every collection of nodes of a planar picture has an edge that leaves it, the picture is built
from its nodes, its keys and its legs in one way only.

## Main definitions and results

* `IsAnchored`: every collection of nodes has an edge that leaves it.
* `LetterPairing.IsPicture.exists_node`: a node with an end at a leg is taken out.
* `LetterPairing.IsPicture.unique`: the value of a picture is unique.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w v u z t

variable {ι : Type w} {κ : Type z} {ν : Type t}

/-- Every collection of nodes has an edge that leaves it. -/
def IsAnchored (N : ν → List (ι × κ)) (s : Multiset ν) : Prop :=
  ∀ t ≤ s, t ≠ 0 → ∃ (v : ν) (t' : Multiset ν) (Y Z : List (ι × κ)) (x : ι × κ),
    t = v ::ₘ t' ∧ N v = Y ++ x :: Z ∧ x.2 ∉ pictureKeys N t' (Y ++ Z)

theorem IsAnchored.mono {N : ν → List (ι × κ)} {s t : Multiset ν} (h : IsAnchored N s)
    (hst : t ≤ s) : IsAnchored N t :=
  fun t' ht => h t' (ht.trans hst)

theorem mem_pictureKeys {N : ν → List (ι × κ)} {s : Multiset ν} {l : List (ι × κ)} {k : κ} :
    k ∈ pictureKeys N s l ↔ (∃ v ∈ s, k ∈ (N v).map Prod.snd) ∨ k ∈ l.map Prod.snd := by
  simp only [pictureKeys, Multiset.mem_add, Multiset.mem_bind, Multiset.mem_coe]

/-- A letter that occurs once in a word splits it in one way. -/
theorem append_cons_unique {α β : Type*} {g : α → β} {A B C D : List α} {x y : α}
    (h : A ++ x :: B = C ++ y :: D) (e : g x = g y) (hx : g x ∉ (A ++ B).map g) :
    A = C ∧ x = y ∧ B = D := by
  rcases append_eq_append_cons h with ⟨R, rfl, -⟩ | ⟨R, h', rfl⟩
  · simp [e] at hx
  · rcases R with _ | ⟨z, R⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h'
      simp
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h'
      simp [e] at hx

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C} {flip : ι → ι}

namespace LetterPairing

variable {P : LetterPairing o flip} {N : ν → List (ι × κ)}
  {f : ∀ v, listObj o [] ⟶ listObj o ((N v).map Prod.fst)}

variable (P N f) in
/-- The value of a picture with one end of a node at a leg and the other ends joined to a value. -/
def withNode {v : ν} {Y Z : List (ι × κ)} {x : ι × κ} (e : N v = Y ++ x :: Z)
    (U V : List (ι × κ)) {L L₀ : List ι}
    (h₀ : L₀ = revFlip flip ((Z ++ Y).map Prod.fst) ++ (V ++ U).map Prod.fst)
    (h : L = U.map Prod.fst ++ (x :: V).map Prod.fst) (c : listObj o [] ⟶ listObj o L₀) :
    listObj o [] ⟶ listObj o L :=
  P.turn ((x :: V).map Prod.fst) (U.map Prod.fst)
    (L := (x :: (V ++ U)).map Prod.fst) (by simp) h
    (P.turnNode N f e ≫ inWord [x.1] [] (by simp) (by simp)
      (P.bend ((Z ++ Y).map Prod.fst) h₀ c))

namespace IsPicture

variable {s : Multiset ν} {l : List (ι × κ)} {L : List ι} {c : listObj o [] ⟶ listObj o L}

/-- **A node with an end at a leg is taken out of a picture.** -/
theorem exists_node (hP : P.IsCyclic) {v : ν} {Y Z : List (ι × κ)} {x : ι × κ}
    (hF : P.IsPicture N f (v ::ₘ s) l L c) (e : N v = Y ++ x :: Z)
    (hx : x.2 ∉ pictureKeys N s (Y ++ Z)) :
    ∃ (U V : List (ι × κ)) (L₀ : List ι) (c₀ : listObj o [] ⟶ listObj o L₀)
      (h₀ : L₀ = revFlip flip ((Z ++ Y).map Prod.fst) ++ (V ++ U).map Prod.fst)
      (h : L = U.map Prod.fst ++ (x :: V).map Prod.fst),
      l = U ++ x :: V ∧ x.2 ∉ (U ++ V).map Prod.snd ∧
        P.IsPicture N f s (revKeyed flip (Z ++ Y) ++ (V ++ U)) L₀ c₀ ∧
        c = P.withNode N f e U V h₀ h c₀ := by
  classical
  have hk := hF.count_keys x.2
  have hs : (pictureKeys N s (Y ++ Z)).count x.2 = 0 := Multiset.count_eq_zero.2 hx
  have hc : (pictureKeys N (v ::ₘ s) l).count x.2 = 1 + (l.map Prod.snd).count x.2 := by
    simp only [pictureKeys, Multiset.count_add, Multiset.coe_count, List.map_append,
      List.count_append, Multiset.cons_bind, e, List.map_cons, List.count_cons_self] at hs ⊢
    omega
  have h1 : (l.map Prod.snd).count x.2 = 1 := by omega
  obtain ⟨y, hy, hyx⟩ := List.mem_map.1 (List.count_pos_iff.1 (h1 ▸ one_pos))
  obtain ⟨U, V, rfl⟩ := List.append_of_mem hy
  have hUV : x.2 ∉ (U ++ V).map Prod.snd := by
    rw [List.map_append, List.map_cons, hyx, List.count_append, List.count_cons_self] at h1
    rw [List.map_append, ← List.count_eq_zero, List.count_append]
    omega
  have hL : L = U.map Prod.fst ++ (y :: V).map Prod.fst := by simpa using hF.letters_eq
  have h2 := (hF.turn (U := U) (V := y :: V) (L' := (y :: (V ++ U)).map Prod.fst) hL
    (by simp)).isRead hP (by simp)
  have h3 := hP (U.map Prod.fst) ((y :: V).map Prod.fst) (L' := (y :: (V ++ U)).map Prod.fst) hL
    (by simp) c
  generalize P.turn (U.map Prod.fst) ((y :: V).map Prod.fst) hL _ c = c' at h2 h3
  generalize hs' : v ::ₘ s = s', hl' : y :: V ++ U = l' at h2
  cases h2 with
  | strand hL' h₁ h₂ =>
    obtain ⟨rfl, e'⟩ := List.cons.inj hl'
    refine absurd ?_ hUV
    have : x.2 ∈ (V ++ U).map Prod.snd := by
      rw [show V ++ U = _ from e', ← hyx]
      simp
    simpa [or_comm] using this
  | @node s₁ w Y' Z' B z L' L₀ c₀ e' h₀ g g' hc₀ =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hl'
    rcases Multiset.cons_eq_cons.1 hs' with ⟨rfl, rfl⟩ | ⟨-, t, rfl, -⟩
    · obtain ⟨rfl, rfl, rfl⟩ := append_cons_unique (g := Prod.snd) (e.symm.trans e') hyx.symm
        fun h => hx (mem_pictureKeys.2 (.inr h))
      refine ⟨U, V, L₀, c₀, h₀, hL, rfl, hUV, hc₀, h3.symm⟩
    · exact absurd (mem_pictureKeys.2 (.inl ⟨w, Multiset.mem_cons_self _ _, by simp [e', hyx]⟩)) hx

/-- A picture without nodes and legs has the trivial value. -/
theorem eq_castIso (hF : P.IsPicture N f s l L c) (hs : s = 0) (hl : l = []) (e : [] = L) :
    c = (castIso o e).hom := by
  induction hF with
  | nil => simp
  | arc => simp at hl
  | @append s t l m L M K c d h h' hc hd hdis ih₁ ih₂ =>
    obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 0 := by
      simpa [← Multiset.card_eq_zero] using congrArg Multiset.card hs
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hl
    obtain rfl := hc.letters_eq
    obtain rfl := hd.letters_eq
    rw [ih₁ rfl rfl rfl, ih₂ rfl rfl rfl, castIso_refl, Iso.refl_hom, Category.id_comp]
    exact inWord_id [] [] h h'
  | @turn s U V L L' c h h' _ ih =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hl
    obtain rfl : L = [] := by simpa using h
    rw [ih hs rfl rfl]
    simp [turn_nil]
  | join => simp at hs

/-- A picture without nodes has one value. -/
theorem unique_zero (hP : P.IsCyclic) {c c' : listObj o [] ⟶ listObj o L}
    (hF : P.IsPicture N f 0 l L c) (hF' : P.IsPicture N f 0 l L c') : c = c' := by
  classical
  induction hn : l.length using Nat.strong_induction_on generalizing l L with
  | h n ih =>
    subst hn
    by_cases hl' : l = []
    · subst hl'
      obtain rfl := hF.letters_eq
      rw [hF.eq_castIso rfl rfl rfl, hF'.eq_castIso rfl rfl rfl]
    have hk := hF.count_keys
    have h := hF.isRead hP hl'
    have h' := hF'.isRead hP hl'
    generalize hs : (0 : Multiset ν) = s at h h'
    cases h with
    | @strand s₁ s₂ B D a k L c₁ c₂ hL h₁ h₂ =>
      generalize hm : (flip a, k) :: (B ++ (a, k) :: D) = m at h'
      generalize hs' : s₁ + s₂ = s' at h' hs
      cases h' with
      | @strand t₁ t₂ B' D' a' k' L c₁' c₂' hL' h₁' h₂' =>
        obtain ⟨e₁, e₂⟩ := List.cons.inj hm
        obtain ⟨e₃, rfl⟩ := Prod.mk.inj e₁
        obtain rfl : a = a' := by rw [← P.flip_flip a, e₃, P.flip_flip]
        obtain ⟨rfl, rfl⟩ : t₁ = 0 ∧ t₂ = 0 := by
          simpa [← Multiset.card_eq_zero] using congrArg Multiset.card hs.symm
        obtain ⟨rfl, rfl⟩ : s₁ = 0 ∧ s₂ = 0 := by
          simpa [← Multiset.card_eq_zero] using congrArg Multiset.card hs'
        obtain ⟨rfl, -, rfl⟩ := append_cons_unique (g := Prod.snd) e₂ rfl (by
          have := hk k
          rw [← add_zero (0 : Multiset ν), pictureKeys_arc] at this
          simp only [pictureKeys, Multiset.zero_bind, zero_add, Multiset.count_add,
            Multiset.coe_count, Multiset.insert_eq_cons, Multiset.count_cons_self,
            Multiset.count_singleton_self] at this
          rw [List.map_append, ← List.count_eq_zero, List.count_append]
          dsimp only
          omega)
        rw [ih _ (by simp; omega) h₁ h₁' rfl, ih _ (by simp; omega) h₂ h₂' rfl]
      | node => simp at hs
    | node => simp at hs

/-- **The value of an anchored picture is unique.** -/
theorem unique (hP : P.IsCyclic) (hA : IsAnchored N s) {c c' : listObj o [] ⟶ listObj o L}
    (hF : P.IsPicture N f s l L c) (hF' : P.IsPicture N f s l L c') : c = c' := by
  induction hn : s.card generalizing s l L with
  | zero =>
    obtain rfl := Multiset.card_eq_zero.1 hn
    exact unique_zero hP hF hF'
  | succ n ih =>
    obtain ⟨v, s, Y, Z, x, rfl, e, hx⟩ := hA s le_rfl (by rintro rfl; simp at hn)
    obtain ⟨U, V, L₀, c₀, h₀, h, rfl, hk, hc₀, rfl⟩ := hF.exists_node hP e hx
    obtain ⟨U', V', L₀', c₀', h₀', h', e', -, hc₀', rfl⟩ := hF'.exists_node hP e hx
    obtain ⟨rfl, -, rfl⟩ := append_cons_unique (g := Prod.snd) e' rfl hk
    obtain rfl := h₀.trans h₀'.symm
    rw [ih (hA.mono (Multiset.le_cons_self _ _)) hc₀ hc₀' (by simpa using hn)]

end IsPicture

end LetterPairing

end BordismPresentation.StringNets
