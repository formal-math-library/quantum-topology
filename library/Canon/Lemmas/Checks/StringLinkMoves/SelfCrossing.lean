/-
Self-crossing changes of string links.
-/
import Canon.Lemmas.Checks.StringLink.VerticalPosition

/-!
# Self-crossing changes of string links

A smooth family of strings is a string link at all times but one, when one string crosses itself.
The string links before and after this time differ by a self-crossing change.  It is a link
homotopy, as is every isotopy.

## Main definitions and results

* `Checks.StringLinkMoves.IsSelfCrossing`, `Checks.StringLinkMoves.IsSelfCrossingChange`
* `Checks.StringLinkMoves.AreRelated`: a chain of isotopies and self-crossing changes.
* `Checks.StringLinkMoves.AreRelated.linkHomotopic`
-/

open Set DiscStringLink Checks.VerticalPosition
open scoped ContDiff

namespace Checks.StringLinkMoves

variable {n : ℕ} {q : Fin n → ℂ} {L L' L'' : Fin n → ℝ → ℂ × ℝ}

/-- The strings `F j (t, ·)` form a smooth family of immersed strings over the points `q`.  They are
disjoint and without double points at all times `t` from `-1` to `1` except `0`.  At the time `0`
their only double point is one at which the string `i` crosses itself, at the parameters `a` and
`b`.  The velocities of the two strands there and the velocity at which they pass each other are
linearly independent. -/
structure IsSelfCrossing (q : Fin n → ℂ) (F : Fin n → ℝ × ℝ → ℂ × ℝ) (i : Fin n) (a b : ℝ) :
    Prop where
  contDiffOn : ∀ j, ContDiffOn ℝ ∞ (F j) (Icc (-1) 1 ×ˢ Icc 0 1)
  immersed : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
    derivWithin (fun s => F j (t, s)) (Icc 0 1) s ≠ 0
  ends : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, F j (t, 0) = (q j, 0) ∧ F j (t, 1) = (q j, 1)
  inner : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1,
    F j (t, s) ∈ Metric.ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1
  mem : a ∈ Ioo (0 : ℝ) 1 ∧ b ∈ Ioo (0 : ℝ) 1
  eq_iff : ∀ j j', ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    F j (t, s) = F j' (t, s') ↔ (j = j' ∧ s = s') ∨
      (t = 0 ∧ j = i ∧ j' = i ∧ (s = a ∧ s' = b ∨ s = b ∧ s' = a))
  linearIndependent : LinearIndependent ℝ ![deriv (fun s => F i (0, s)) a,
    deriv (fun s => F i (0, s)) b, deriv (fun t => F i (t, a)) 0 - deriv (fun t => F i (t, b)) 0]

/-- The string link `L'` arises from the string link `L` by a *self-crossing change*: one strand of
a string passes through another strand of the same string. -/
def IsSelfCrossingChange (q : Fin n → ℂ) (L L' : Fin n → ℝ → ℂ × ℝ) : Prop :=
  ∃ F i a b, IsSelfCrossing q F i a b ∧
    ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, F j (-1, s) = L j s ∧ F j (1, s) = L' j s

/-- The smooth string links over the points `q`. -/
abbrev SmoothStringLink (q : Fin n → ℂ) : Type :=
  {L : Fin n → ℝ → ℂ × ℝ // IsSmoothStringLink q L}

/-- A chain of isotopies and self-crossing changes leads from the string link `L` to `L'`. -/
def AreRelated (q : Fin n → ℂ) (L L' : Fin n → ℝ → ℂ × ℝ) : Prop :=
  ∃ (h : IsSmoothStringLink q L) (h' : IsSmoothStringLink q L'), Relation.EqvGen
    (fun δ δ' : SmoothStringLink q => SmoothlyIsotopic q δ.1 δ'.1 ∨ IsSelfCrossingChange q δ.1 δ'.1)
    ⟨L, h⟩ ⟨L', h'⟩

/-- A self-crossing change is a link homotopy. -/
theorem IsSelfCrossingChange.linkHomotopic (hq : ∀ i, q i ∈ openDisc)
    (h : IsSelfCrossingChange q L L') : LinkHomotopic q L L' := by
  obtain ⟨F, i, a, b, hF, hL⟩ := h
  have ht : ∀ t ∈ Icc (0 : ℝ) 1, 2 * t - 1 ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun j z => F j (2 * z.1 - 1, z.2), fun j => ?_, fun j t ht' s hs => ?_, fun j t ht' =>
    hF.ends j _ (ht t ht'), fun j s hs => ?_, fun t ht' j j' hj s hs s' hs' he => ?_⟩
  · exact (hF.contDiffOn j).continuousOn.comp (by fun_prop) fun z hz => ⟨ht _ hz.1, hz.2⟩
  · dsimp only
    rcases hs.1.eq_or_lt with rfl | h0
    · rw [(hF.ends j _ (ht t ht')).1]
      exact ⟨Metric.ball_subset_closedBall (hq j), by simp⟩
    rcases hs.2.eq_or_lt with rfl | h1
    · rw [(hF.ends j _ (ht t ht')).2]
      exact ⟨Metric.ball_subset_closedBall (hq j), by simp⟩
    · exact prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self
        (hF.inner j _ (ht t ht') s ⟨h0, h1⟩)
  · have := hL j s hs
    norm_num
    exact this
  · rcases (hF.eq_iff j j' _ (ht t ht') s hs s' hs').1 he with h | ⟨-, h, h', -⟩
    · exact hj h.1
    · exact hj (h.trans h'.symm)

namespace AreRelated

/-- The relation is symmetric. -/
theorem symm (h : AreRelated q L L') : AreRelated q L' L := by
  obtain ⟨h1, h2, h⟩ := h
  exact ⟨h2, h1, h.symm⟩

/-- The relation is transitive. -/
theorem trans (h : AreRelated q L L') (h' : AreRelated q L' L'') : AreRelated q L L'' := by
  obtain ⟨h1, h2, h⟩ := h
  obtain ⟨h3, h4, h'⟩ := h'
  exact ⟨h1, h4, h.trans _ _ _ h'⟩

/-- Isotopic string links are related. -/
theorem of_smoothlyIsotopic (h : SmoothlyIsotopic q L L') (hL : IsSmoothStringLink q L)
    (hL' : IsSmoothStringLink q L') : AreRelated q L L' :=
  ⟨hL, hL', Relation.EqvGen.rel _ _ (Or.inl h)⟩

/-- String links that differ by a self-crossing change are related. -/
theorem of_isSelfCrossingChange (h : IsSelfCrossingChange q L L') (hL : IsSmoothStringLink q L)
    (hL' : IsSmoothStringLink q L') : AreRelated q L L' :=
  ⟨hL, hL', Relation.EqvGen.rel _ _ (Or.inr h)⟩

/-- **Moves are link homotopies.**  Related string links are link-homotopic. -/
theorem linkHomotopic (hq : ∀ i, q i ∈ openDisc) (h : AreRelated q L L') :
    LinkHomotopic q L L' := by
  obtain ⟨h1, h2, h⟩ := h
  have key : ∀ {δ δ' : SmoothStringLink q}, Relation.EqvGen (fun δ δ' : SmoothStringLink q =>
      SmoothlyIsotopic q δ.1 δ'.1 ∨ IsSelfCrossingChange q δ.1 δ'.1) δ δ' →
        LinkHomotopic q δ.1 δ'.1 := by
    intro δ δ' h
    induction h with
    | rel δ δ' h => exact h.elim (linkHomotopic_of_smoothlyIsotopic hq) fun h => h.linkHomotopic hq
    | refl δ =>
      exact linkHomotopic_of_smoothlyIsotopic hq ⟨fun i z => δ.1 i z.2, fun i =>
        (δ.2.1 i).comp contDiffOn_snd fun z hz => hz.2, fun _ _ => δ.2, fun _ _ _ => ⟨rfl, rfl⟩⟩
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact key h

end AreRelated

end Checks.StringLinkMoves
