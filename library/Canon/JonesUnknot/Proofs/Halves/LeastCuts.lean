/-
Cuts of the diagrams of a knot into two discs, the first of which has the least word.
-/
import Canon.JonesUnknot.Proofs.Halves.LeastWords
import Canon.JonesUnknot.Proofs.Halves.Masks

/-!
# Least cuts

The diagrams of a knot with the least number of crossings can be cut into two discs in many ways.
Among all cuts for which the first disc has a given number of crossings and is made by a word of
letters, take one with the first word in some order.  If a crossing on the rim of the second disc is
added to the first disc, no disc of an earlier word may arise with a crossing more.  So the second
disc does not give up crossings for which the letter need not follow the word of the first disc.

## Main definition

* `RefinedNotions.JonesUnknot.IsLeastCut`: the first disc of the cut has the first word.

## Main results

* `RefinedNotions.JonesUnknot.exists_isLeastCut`: there is such a cut.
* `RefinedNotions.JonesUnknot.IsLeastCut.not_rel_of_gives`: what the second disc does not give up.
* `RefinedNotions.JonesUnknot.IsLeastCut.not_isStruck`: the same for the order of the words.
* `RefinedNotions.JonesUnknot.IsLeastCut.isLeast`: the first word is the first one for its disc.
* `RefinedNotions.JonesUnknot.IsLeastCut.not_rel_right`: the word of the second disc.
-/

namespace RefinedNotions.JonesUnknot

open Disc
open scoped Manifold

/-- A diagram of the knot `K` with the least number of crossings is made up of the disc of the word
`w` and the disc `B`, and no word before it, in the order `r`, makes a disc with as many crossings
of such a diagram of `K` or of its mirror image. -/
structure IsLeastCut (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (m : ℕ → ℕ) (S : Disc) (r : List ℕ → List ℕ → Prop) (w : List ℕ) (B : Disc) : Prop where
  /-- The letters of the word can be read. -/
  isWord : IsWord m S w
  /-- The two discs make up a diagram. -/
  draws : Draws K (made S w) B
  /-- No word before it makes a disc of the same size. -/
  not_rel : ∀ K' v C, K' = K ∨ K' = K.sphereMirror → IsWord m S v →
    (made S v).size = (made S w).size → Draws K' (made S v) C → ¬ r v w

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {m : ℕ → ℕ} {A B S : Disc} {r : List ℕ → List ℕ → Prop} {v w : List ℕ} {i k s : ℕ}

/-- If a picture of a disc is part of a diagram of a knot, then the disc is part of a diagram of the
knot or of its mirror image. -/
theorem Draws.exists_of_turn (h : Draws K (A.turn s) B) :
    ∃ K', (K' = K ∨ K' = K.sphereMirror) ∧ ∃ t, Draws K' A (B.turn t) :=
  ⟨_, by cases s % 2 == 1 <;> simp, _, (draws_turn_iff.1 h.symm).symm⟩

/-- The disc of a word has at least one crossing for each letter, and no more if there are no
clasps. -/
theorem size_made (w : List ℕ) : S.size + w.length ≤ (made S w).size ∧
    ((∀ i ∈ w, i < 48) → (made S w).size = S.size + w.length) := by
  induction w with
  | nil => exact ⟨le_rfl, fun _ => rfl⟩
  | cons i w ih =>
    rw [made, size_step, List.length_cons]
    refine ⟨by split_ifs <;> omega, fun h => ?_⟩
    rw [if_pos (h i List.mem_cons_self), ih.2 fun j hj => h j (List.mem_cons_of_mem _ hj)]
    ring

/-- The order of the words that make discs of the same size has no infinite descent. -/
theorem wellFounded_isBefore (S : Disc) :
    WellFounded fun v w => (made S v).size = (made S w).size ∧ IsBefore v w :=
  Subrelation.wf (fun {v w} h => by
    have h2 := (size_made (S := S) v).1
    rcases h with ⟨h, h' | ⟨h', h3⟩⟩
    · exact Prod.Lex.left _ _
        (show (made S v).size - v.length < (made S w).size - w.length by omega)
    · rw [InvImage, h, h']
      exact Prod.Lex.right _ h3) (InvImage.wf
    (fun w : List ℕ => ((made S w).size - w.length, wordRank w))
      (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf))

/-- **There is a cut whose first disc has the first word**, for the knot or its mirror image. -/
theorem exists_isLeastCut (hm : ∀ n, m n ≤ 8) (hS : S.IsGrown 10 ∧ S.rim.length ∈ [4, 6, 8])
    (h1 : S.rim.length ≤ m S.size) (hr : WellFounded r) (hA : S.GrowsTo m A) (h : Draws K A B) :
    ∃ K', (K' = K ∨ K' = K.sphereMirror) ∧ ∃ w C, (made S w).size = A.size ∧
      IsLeastCut K' m S r w C := by
  have hmm := LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq K
  have h' : ¬ A.Shrinks := fun h' => h' K B h
  obtain ⟨w, ⟨hw, hn, K', hK', C, hC⟩, hmin⟩ := hr.has_min {w | IsWord m S w ∧
    (made S w).size = A.size ∧ ∃ K', (K' = K ∨ K' = K.sphereMirror) ∧ ∃ C, Draws K' (made S w) C}
    (by
      obtain ⟨w, s, hw, hs⟩ := exists_isWord hm hS h1 hA h'
      obtain ⟨K', hK', t, ht⟩ := (h.congr hs (Setoid.refl B)).exists_of_turn
      exact ⟨w, hw, (size_eq_of_equiv_turn hs h').symm, K', hK', _, ht⟩)
  refine ⟨K', hK', w, C, hn, hw, hC, fun K'' v C' hK'' hv hvn hC' => hmin v ⟨hv, hvn.trans hn,
    K'', ?_, C', hC'⟩⟩
  rcases hK' with rfl | rfl
  · exact hK''
  · exact hK''.symm.imp_left fun h => h.trans hmm

/-- **The second disc gives up no crossing that makes an earlier word possible.** -/
theorem IsLeastCut.not_rel_of_gives (hm : ∀ n, m n ≤ 8)
    (hS : S.IsGrown 10 ∧ S.rim.length ∈ [4, 6, 8]) (h : IsLeastCut K m S r w B) (hi : i < 48)
    (hB : B.Gives i) (hk : k < 48) (hv : IsWord m S (k :: v))
    (hs : made S (i :: w) ≈ (made S (k :: v)).turn s) : ¬ r v w := by
  obtain ⟨C, hC⟩ := hB K _ h.draws
  rw [← step_of_lt _ hi] at hC
  have h2 := size_eq_of_equiv_turn hs fun h' => h' K C hC
  rw [made, made, size_step, size_step, if_pos hi, if_pos hk] at h2
  obtain ⟨K', hK', t, ht⟩ := (hC.congr hs (Setoid.refl C)).exists_of_turn
  cases hv with
  | cons hv hkl _ _ =>
    obtain ⟨hg, hl⟩ := hv.isGrown hm hS
    rw [made, step_of_lt _ hk] at ht
    exact h.not_rel K' v _ hK' hv (by omega) ((draws_act_iff hg.isWellFormed
      ht.symm.isWellFormed (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        omega) ht.length_rim).1 ht)

/-- **The second disc gives up no crossing whose letter need not follow the first word**, if this
word has no clasps. -/
theorem IsLeastCut.not_isStruck (hm : ∀ n, m n ≤ 8)
    (hS : S.IsGrown 10 ∧ S.rim.length ∈ [4, 6, 8])
    (h : IsLeastCut K m S (fun v w => (made S v).size = (made S w).size ∧ IsBefore v w) w B)
    (hw : ∀ j ∈ w, j < 48) (hi : i < 48) (hB : B.Gives i) : ¬ IsStruck m S w i := by
  obtain ⟨C, hC⟩ := hB K _ h.draws
  rw [← step_of_lt _ hi] at hC
  rintro (h' | ⟨v, k, s, hb, hv, hs⟩)
  · exact h' K C hC
  have h2 := size_eq_of_equiv_turn hs fun h' => h' K C hC
  have h3 := (size_made (S := S) w).2 hw
  have h4 := (size_made (S := S) v).1
  have h5 : w.length ≤ v.length := hb.elim le_of_lt fun h => h.1.ge
  rw [made, made, size_step, size_step, if_pos hi] at h2
  have hk : k < 48 := by
    by_contra hk
    rw [if_neg hk] at h2
    omega
  rw [if_pos hk] at h2
  exact h.not_rel_of_gives hm hS hi hB hk hv hs ⟨by omega, hb⟩

/-- The word of the first disc is the first one that makes this disc. -/
theorem IsLeastCut.isLeast
    (h : IsLeastCut K m S (fun v w => (made S v).size = (made S w).size ∧ IsBefore v w) w B) :
    IsLeast m S w where
  isWord := h.isWord
  not_shrinks h' := h' K B h.draws
  not_isBefore v s hv hs hb := by
    have hn := (size_eq_of_equiv_turn hs fun h' => h' K B h.draws).symm
    obtain ⟨K', hK', t, ht⟩ := (h.draws.congr hs (Setoid.refl B)).exists_of_turn
    exact h.not_rel K' v _ hK' hv hn ht ⟨hn, hb⟩

/-- **The word of the second disc does not come before that of the first one**, if the two discs
have equally many crossings. -/
theorem IsLeastCut.not_rel_right (h : IsLeastCut K m S r w B) (hv : IsWord m S v)
    (hs : B ≈ (made S v).turn s) (hn : B.size = (made S w).size) : ¬ r v w := by
  obtain ⟨K', hK', t, ht⟩ := (h.draws.symm.congr hs (Setoid.refl _)).exists_of_turn
  exact h.not_rel K' v _ hK' hv
    ((size_eq_of_equiv_turn hs fun h' => h' K _ h.draws.symm).symm.trans hn) ht

end RefinedNotions.JonesUnknot
