/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Farey.WordTrace
import Canon.Lemmas.MarkedSurface.SnakeGraph.StripWords

/-!
# The traces of deck transformations

In a cusp model a deck transformation has words that return to the base dart.  Up to a sign and a
monomial their traces depend only on the conjugacy class of the transformation or its inverse,
and a chain of corners that closes up after the translation has the trace of its turns.

## Main definitions

* `Cluster.Farey.CuspModel.IsDeckWord`: a word of a deck transformation.

## Main results

* `Cluster.Farey.CuspModel.IsDeckWord.exists_wordTrace_eq`: conjugates and inverses.
* `Cluster.Farey.CuspModel.IsDeckWord.exists_wordTrace_chain`: closed chains.
-/

open FareySet FareySet.IdealTriangulation

namespace Cluster.Farey.CuspModel

variable {D L : Type*} [Field L] {H : Chart D L} {G C ι : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {label : Sym2 C → Option ι} {π : C × C × C → D} (M : CuspModel H G label π)

/-- The word returns to the base dart and translates the cusps by `g`. -/
def IsDeckWord (g : G) (γ : List Move) : Prop :=
  H.dest M.base γ = M.base ∧ ∀ c,
    det₂ (actInt (γ ++ M.word c) (0, 1)) (actInt (M.word (g • c)) (0, 1)) = 0

variable {M}

/-- A deck word translates the cusps of a word at a side. -/
theorem IsDeckWord.isSideWord {g : G} {γ W : List Move} {a b : C} (hγ : M.IsDeckWord g γ)
    (h : M.IsSideWord W a b) : M.IsSideWord (γ ++ W) (g • a) (g • b) := by
  have key : ∀ {u : ℤ × ℤ} {c : C}, det₂ (actInt W u) (actInt (M.word c) (0, 1)) = 0 →
      det₂ (actInt (γ ++ W) u) (actInt (M.word (g • c)) (0, 1)) = 0 := fun {u c} huc =>
    det₂_eq_zero_trans (u := actInt (γ ++ M.word c) (0, 1))
      (by rw [actInt_append, actInt_append, det₂_actInt, det₂_swap, huc, neg_zero]) (hγ.2 c)
      (actInt_ne_zero _ (by simp))
  exact ⟨key h.1, key h.2⟩

/-- Two words at one side lead to one lifted dart. -/
theorem IsSideWord.sim {W W' : List Move} {a b : C} (h : M.IsSideWord W a b)
    (h' : M.IsSideWord W' a b) : H.Sim M.base W' W :=
  H.sim_of_det₂ M.base
    (det₂_eq_zero_trans (u := actInt (M.word a) (0, 1)) (by rw [det₂_swap, h.1, neg_zero])
      (by rw [det₂_swap, h'.1, neg_zero]) (actInt_ne_zero _ (by simp)))
    (det₂_eq_zero_trans (u := actInt (M.word b) (0, 1)) (by rw [det₂_swap, h.2, neg_zero])
      (by rw [det₂_swap, h'.2, neg_zero]) (actInt_ne_zero _ (by simp)))

/-- Two closed words that agree at a corner are similar. -/
theorem sim_of_isSideWord {V V' γ₁ : List Move} {a b : C} (h : M.IsSideWord (V ++ γ₁) a b)
    (h' : M.IsSideWord (V' ++ γ₁) a b) : H.Sim M.base V' V := by
  have hsim := (h.sim h').append_right (wordInv γ₁)
  rw [List.append_assoc, List.append_assoc] at hsim
  have cancel : ∀ U, H.Sim M.base (U ++ (γ₁ ++ wordInv γ₁)) U := fun U => by
    simpa using Chart.Sim.append_left U (H.sim_append_wordInv (H.dest M.base U) γ₁)
  exact ((cancel V').symm.trans hsim).trans (cancel V)

/-- **Conjugate and inverse deck transformations have one trace** up to a sign and a monomial. -/
theorem IsDeckWord.exists_wordTrace_eq {g g' h : G} {γ γ' : List Move} {v x y : C}
    (hc : IsCorner label v x y) (hγ : M.IsDeckWord g γ) (hγ' : M.IsDeckWord g' γ')
    (hg : g' = h * g * h⁻¹ ∨ g' = h * g⁻¹ * h⁻¹) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ m ∈ H.mono,
      H.wordTrace M.base γ' = (ε : L) * m * H.wordTrace M.base γ := by
  obtain ⟨γ₁, -, h0, h1, -⟩ := M.exists_corner_word v x y hc
  have h₁ : M.IsSideWord γ₁ v x := ⟨h0, h1⟩
  -- conjugation
  have conj : ∀ {g g' h : G} {γ γ' : List Move}, M.IsDeckWord g γ → M.IsDeckWord g' γ' →
      g' = h * g * h⁻¹ → ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ m ∈ H.mono,
        H.wordTrace M.base γ' = (ε : L) * m * H.wordTrace M.base γ := by
    intro g g' h γ γ' hγ hγ' hg
    obtain ⟨η, hη⟩ := M.exists_deck_word h
    have hη' : M.IsDeckWord h η := hη
    have hsim := sim_of_isSideWord (V := η ++ γ) (V' := γ' ++ η) (γ₁ := γ₁)
      (a := h • g • v) (b := h • g • x)
      (by simpa only [List.append_assoc] using hη'.isSideWord (hγ.isSideWord h₁))
      (by simpa only [List.append_assoc, hg, ← mul_smul, inv_mul_cancel_right] using
        hγ'.isSideWord (hη'.isSideWord h₁))
    obtain ⟨ε, hε, m, hm, e⟩ := H.exists_wordTrace_eq_of_sim hγ'.1 hsim
    exact ⟨ε, hε, m, hm, by rw [e, hη'.1]⟩
  rcases hg with hg | hg
  · exact conj hγ hγ' hg
  obtain ⟨γ'', hγ''⟩ := M.exists_deck_word g⁻¹
  have hi : M.IsDeckWord g⁻¹ γ'' := hγ''
  obtain ⟨ε, hε, m, hm, e⟩ := conj hi hγ' hg
  have hsim := sim_of_isSideWord (V := ([] : List Move)) (V' := γ ++ γ'') (γ₁ := γ₁)
    (a := v) (b := x) (by simpa using h₁)
    (by simpa only [List.append_assoc, smul_inv_smul] using hγ.isSideWord (hi.isSideWord h₁))
  obtain ⟨ε', hε', m', hm', e'⟩ := H.exists_wordTrace_wordInv hγ.1 hsim
  refine ⟨ε * ε', ?_, m * m', H.mono.mul_mem hm hm', ?_⟩
  · rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> simp
  · rw [e, e']
    push_cast
    ring

/-- **The trace of a closed chain of corners.**  The corners `(u j, v j, w j)` have their first two
cusps on the entered side, the entered side of each being the one left in the triangle before,
given by the turns `l`, and after the last turn the side is the translate by `g` of the first. -/
theorem IsDeckWord.exists_wordTrace_chain {g : G} {γ : List Move} (hγ : M.IsDeckWord g γ)
    (l : List Bool) {u v w : ℕ → C} (hcor : ∀ j ≤ l.length, IsCorner label (u j) (v j) (w j))
    (hnext : ∀ (j : ℕ) (hj : j < l.length), if l[j] = true then u (j + 1) = u j ∧ v (j + 1) = w j
      else u (j + 1) = w j ∧ v (j + 1) = v j)
    (hclose : u l.length = g • u 0 ∧ v l.length = g • v 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ m ∈ H.mono,
      H.wordTrace M.base γ = (ε : L) * m * H.wordTrace (π (u 0, v 0, w 0)) (turns l) := by
  obtain ⟨γ₁, hd, h0, h1, -⟩ := M.exists_corner_word _ _ _ (hcor 0 (Nat.zero_le _))
  have h₁ : M.IsSideWord γ₁ (u 0) (v 0) := ⟨h0, h1⟩
  have key : ∀ j ≤ l.length, M.IsSideWord (γ₁ ++ turns (l.take j)) (u j) (v j) := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa [turns] using h₁
    | succ j ih =>
      intro hj
      have hW := ((ih (by omega)).corner (hcor j (by omega))).2
      have happ : ∀ l₁ b, turns (l₁ ++ [b]) = turns l₁ ++ turn b := fun l₁ b => by
        induction l₁ with
        | nil => simp [turns]
        | cons c l₁ ih => simp [turns, ih, List.append_assoc]
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, happ]
      have hn := hnext j (by omega)
      cases hb : l[j] with
      | false =>
        simp only [hb, Bool.false_eq_true, if_false] at hn
        rw [hn.1, hn.2]
        simpa [turn, List.append_assoc] using hW.glue
      | true =>
        simp only [hb, if_true] at hn
        rw [hn.1, hn.2]
        simpa [turn, List.append_assoc] using
          (hW.corner (IsCorner.rotate (hcor j (by omega)))).2.glue
  have hlast := key l.length le_rfl
  rw [List.take_length, hclose.1, hclose.2] at hlast
  obtain ⟨ε, hε, m, hm, e⟩ := H.exists_wordTrace_eq_of_sim hγ.1 (hlast.sim (hγ.isSideWord h₁))
  exact ⟨ε, hε, m, hm, by rw [e, hd]⟩

end Cluster.Farey.CuspModel
