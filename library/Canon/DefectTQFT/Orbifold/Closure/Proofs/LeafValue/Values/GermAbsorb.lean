/-
Germs whose spectators count as branches.
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.GermPatterns

/-!
# Spectators as branches

On a band inside that of a germ the spectators are branches that cross every height.  Counted so,
the germ has no spectators, and its rows and events stay with their words.  A slab at the end of
a piece can only be read from such a germ.

## Main definitions

* `FurtherProofs.Orbifold.absorbGerm`, `absorbRow`: the germ and its rows.

## Main results

* `FurtherProofs.Orbifold.absorbRow_isRow`, `absorb_crossOnce`, `absorb_joins`: what stays.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram

universe z v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : Boundary V} {D : Diagram A B} {lo up p q : ℝ} {ι : Type z} (G : Germ D lo up ι)

/-- A germ on a narrower band, its spectators counted as branches. -/
def absorbGerm (hp : lo ≤ p) (hq : q ≤ up) :
    Germ D p q (ι ⊕ Fin G.left.length ⊕ Fin G.right.length) where
  branch := Sum.elim G.branch (Sum.elim G.left.get G.right.get)
  left := []
  right := []
  covered r s hs hm := by
    obtain ⟨β, hβ, hr⟩ := G.covered r s hs ⟨hp.trans hm.1, hm.2.trans hq⟩
    refine ⟨β, Or.inr ?_, hr⟩
    rcases hβ with hβ | ⟨i, rfl⟩
    · rcases List.mem_append.1 hβ with h | h
      · obtain ⟨n, rfl⟩ := List.mem_iff_get.1 h
        exact ⟨.inr (.inl n), rfl⟩
      · obtain ⟨n, rfl⟩ := List.mem_iff_get.1 h
        exact ⟨.inr (.inr n), rfl⟩
    · exact ⟨.inl i, rfl⟩
  through β hβ := by simp at hβ
  ordered := by simp
  left_lt β hβ := by simp at hβ
  lt_right β hβ := by simp at hβ

/-- The spectators on the left among the branches. -/
def absorbLeft : List (ι ⊕ Fin G.left.length ⊕ Fin G.right.length) :=
  (List.finRange G.left.length).map (Sum.inr ∘ Sum.inl)

/-- The spectators on the right among the branches. -/
def absorbRight : List (ι ⊕ Fin G.left.length ⊕ Fin G.right.length) :=
  (List.finRange G.right.length).map (Sum.inr ∘ Sum.inr)

/-- A row with the spectators. -/
def absorbRow (es : List ι) : List (ι ⊕ Fin G.left.length ⊕ Fin G.right.length) :=
  absorbLeft G ++ (es.map Sum.inl ++ absorbRight G)

variable {G} {es l r : List ι} {i j : ι}

/-- The branches of a row with the spectators are those of the row. -/
theorem map_branch_absorbRow (hp : lo ≤ p) (hq : q ≤ up) (es : List ι) :
    (absorbRow G es).map (absorbGerm G hp hq).branch = G.rowList es := by
  simp [absorbRow, absorbLeft, absorbRight, absorbGerm, Germ.rowList, List.map_map,
    Function.comp_def]

/-- The letters of a row with the spectators. -/
theorem map_letter_absorbRow (hp : lo ≤ p) (hq : q ≤ up) (l r : List ι) :
    (absorbLeft G ++ l.map Sum.inl).map (absorbGerm G hp hq).letter = G.leftWord ++ l.map G.letter ∧
      (r.map Sum.inl ++ absorbRight G).map (absorbGerm G hp hq).letter =
        r.map G.letter ++ G.rightWord := by
  have key : ∀ L : List (Branch D),
      (List.finRange L.length).map (fun n => (L.get n).letter) = L.map Branch.letter := fun L => by
    exact List.ext_getElem (by simp) (by simp)
  simp only [absorbLeft, absorbRight, List.map_append, List.map_map, Germ.leftWord,
    Germ.rightWord, ← key]
  exact ⟨rfl, rfl⟩

/-- A relation that the order in the band implies holds on a row with the spectators. -/
theorem pairwise_absorbRow (hp : lo ≤ p) (hq : q ≤ up) {R : Branch D → Branch D → Prop}
    (hR : ∀ β β', β.LeftOn (Icc lo up) β' → R β β')
    (ho : es.Pairwise fun i j => R (G.branch i) (G.branch j)) :
    (absorbRow G es).Pairwise fun i j =>
      R ((absorbGerm G hp hq).branch i) ((absorbGerm G hp hq).branch j) := by
  rw [← List.pairwise_map, map_branch_absorbRow]
  exact Germ.pairwise_rowList hR ho

/-- A spectator crosses the heights of the band. -/
theorem spectator_crosses {β : Branch D} (hβ : β ∈ G.left ++ G.right) {x : ℝ}
    (hx : x ∈ Icc lo up) : β.Crosses x :=
  β.crosses_of_mem ⟨(G.through β hβ).1.trans_le hx.1, hx.2.trans_lt (G.through β hβ).2⟩

/-- The end of a spectator is outside the band. -/
theorem absorb_end_notMem (hp : lo ≤ p) (hq : q ≤ up) {k : Fin G.left.length ⊕ Fin G.right.length}
    {s : ℝ} (hs : s = ((absorbGerm G hp hq).branch (.inr k)).start ∨
      s = ((absorbGerm G hp hq).branch (.inr k)).stop) :
    ((absorbGerm G hp hq).branch (.inr k)).height s ∉ Icc p q := fun hm => by
  have hmem : (absorbGerm G hp hq).branch (.inr k) ∈ G.left ++ G.right := by
    rcases k with n | n
    · exact List.mem_append_left _ (List.get_mem _ _)
    · exact List.mem_append_right _ (List.get_mem _ _)
  exact Germ.height_end_notMem hmem hs ⟨hp.trans hm.1, hm.2.trans hq⟩

/-- Branches that meet the open band still do, and so do the spectators. -/
theorem absorb_meet (hp : lo ≤ p) (hpq : p < q) (hq : q ≤ up) {a b : ℝ} (ha : a ≤ p) (hb : q ≤ b)
    (hmeet : ∀ k, (G.branch k).bottom < b ∧ a < (G.branch k).top)
    (k : ι ⊕ Fin G.left.length ⊕ Fin G.right.length) :
    ((absorbGerm G hp hq).branch k).bottom < b ∧ a < ((absorbGerm G hp hq).branch k).top := by
  rcases k with k | k
  · exact hmeet k
  · have hmem : (absorbGerm G hp hq).branch (.inr k) ∈ G.left ++ G.right := by
      rcases k with n | n
      · exact List.mem_append_left _ (List.get_mem _ _)
      · exact List.mem_append_right _ (List.get_mem _ _)
    obtain ⟨h₀, h₁⟩ := G.through _ hmem
    exact ⟨h₀.trans_le (hp.trans (hpq.le.trans hb)),
      (ha.trans (hpq.le.trans hq)).trans_lt h₁⟩

/-- **A row stays a row.** -/
theorem absorbRow_isRow (hp : lo ≤ p) (hq : q ≤ up) {x : ℝ} (hx : x ∈ Icc p q)
    (h : G.IsRow x es) : (absorbGerm G hp hq).IsRow x (absorbRow G es) where
  mem := hx
  crosses k hk := by
    have hm : (absorbGerm G hp hq).branch k ∈ G.rowList es := by
      rw [← map_branch_absorbRow (G := G) hp hq es]
      exact List.mem_map_of_mem hk
    simp only [Germ.rowList, List.mem_append, List.mem_map] at hm
    rcases hm with hm | ⟨i, hi, e⟩ | hm
    · exact spectator_crosses (List.mem_append_left _ hm) h.mem
    · exact e ▸ h.crosses i hi
    · exact spectator_crosses (List.mem_append_right _ hm) h.mem
  off k hk := by
    rcases k with i | n | n
    · exact h.off i fun hi => hk (by simp [absorbRow, hi])
    · exact absurd (by simp [absorbRow, absorbLeft]) hk
    · exact absurd (by simp [absorbRow, absorbRight]) hk
  ordered := pairwise_absorbRow hp hq (R := Branch.LeftOn {x})
    (fun _ _ hl => hl.mono (singleton_subset_iff.2 h.mem)) h.ordered

/-- **One crossing stays one crossing.** -/
theorem absorb_crossOnce {f : Bool} (h : G.CrossOnce lo up l i j r f) :
    (absorbGerm G le_rfl le_rfl).CrossOnce lo up (absorbLeft G ++ l.map Sum.inl) (.inl i) (.inl j)
      (r.map Sum.inl ++ absorbRight G) f where
  plaques := h.plaques
  ends k s hs hm := by
    rcases k with k | k
    · exact h.ends k s hs hm
    · exact absurd hm (absorb_end_notMem le_rfl le_rfl hs)
  ordered_left := by
    have := pairwise_absorbRow (G := G) (p := lo) (q := up) le_rfl le_rfl (fun _ _ hl => hl)
      (es := l ++ i :: r) h.ordered_left
    simpa [absorbRow] using this
  ordered_right := by
    have := pairwise_absorbRow (G := G) (p := lo) (q := up) le_rfl le_rfl (fun _ _ hl => hl)
      (es := l ++ j :: r) h.ordered_right
    simpa [absorbRow] using this
  front := h.front

/-- **A turn stays a turn.** -/
theorem absorb_joins {c : ℝ} (h : G.Joins lo up i j c) :
    (absorbGerm G le_rfl le_rfl).Joins lo up (.inl i) (.inl j) c where
  ribbon := h.ribbon
  mem_left := h.mem_left
  mem_right := h.mem_right
  height := h.height
  nondegenerate := h.nondegenerate
  only k s hs hm h0 := by
    rcases k with k | k
    · exact h.only k s hs hm h0
    · exact absurd hm (absorb_end_notMem le_rfl le_rfl hs)

end FurtherProofs.Orbifold

end
