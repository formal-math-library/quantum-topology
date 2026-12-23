/-
A closed page cut along arcs into a disc.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# Page cuts

A page cut is a map of the closed disc onto a closed page that identifies pairs of closed arcs of
the circle, one pair over each arc of a basis, and nothing else, and that sends exactly the rest
of the circle and the ends of the arcs to the binding.

## Main definitions

* `FarFloer.Contact.IsPageCut B π Q a α`: the map `Q` cuts the page of angle `π` with binding `B`
  along the arcs `α`, with sides `a`.

## Main results

* `FarFloer.Contact.IsPageCut.exists_eq_side`: a point over an arc is on a side of it.
-/

open Set Metric

noncomputable section

namespace FarFloer.Contact

variable {M : Type*} [TopologicalSpace M] {κ : Type*}

/-- The map `Q` of the closed disc cuts the closed page `B ∪ {π = -1}` along the arcs `α i`: it
is onto, the two sides `a (i, b)` in the circle go to the arc `α i`, only they are identified, and
the points over `B` are those of the circle off the open sides. -/
structure IsPageCut (B : Set M) (π : M → ℂ) (Q : ℂ → M) (a : κ × Bool → ℝ → ℂ) (α : κ → ℝ → M) :
    Prop where
  /-- The map is continuous. -/
  continuousOn : ContinuousOn Q (closedBall 0 1)
  /-- It is onto the closed page. -/
  image_eq : Q '' closedBall 0 1 = B ∪ {q | π q = -1}
  /-- The sides are continuous. -/
  continuousOn_side : ∀ p, ContinuousOn (a p) (Icc (-1) 1)
  /-- They are embedded. -/
  injOn_side : ∀ p, InjOn (a p) (Icc (-1) 1)
  /-- They lie in the circle. -/
  norm_side : ∀ p, ∀ s ∈ Icc (-1 : ℝ) 1, ‖a p s‖ = 1
  /-- They are disjoint. -/
  disjoint_side : Pairwise fun p q => Disjoint (a p '' Icc (-1) 1) (a q '' Icc (-1) 1)
  /-- Both sides of a pair go to the arc. -/
  apply_side : ∀ i b, ∀ s ∈ Icc (-1 : ℝ) 1, Q (a (i, b) s) = α i s
  /-- Nothing else is identified. -/
  eq_or_of_apply_eq : ∀ {x y}, x ∈ closedBall (0 : ℂ) 1 → y ∈ closedBall (0 : ℂ) 1 → Q x = Q y →
    x = y ∨ ∃ i b, ∃ s ∈ Icc (-1 : ℝ) 1, x = a (i, b) s ∧ y = a (i, !b) s
  /-- Exactly the circle off the open sides is over the binding. -/
  mem_iff : ∀ {x}, x ∈ closedBall (0 : ℂ) 1 →
    (Q x ∈ B ↔ ‖x‖ = 1 ∧ ∀ p, x ∉ a p '' Ioo (-1) 1)

namespace IsPageCut

variable {B : Set M} {π : M → ℂ} {Q : ℂ → M} {a : κ × Bool → ℝ → ℂ} {α : κ → ℝ → M}
  (h : IsPageCut B π Q a α)

include h

/-- The sides lie in the closed disc. -/
theorem side_mem_closedBall (p : κ × Bool) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    a p s ∈ closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (h.norm_side p s hs).le

/-- A point over an arc is on a side of it. -/
theorem exists_eq_side {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) 1) {i : κ} {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) (he : Q x = α i s) : ∃ b, x = a (i, b) s := by
  rw [← h.apply_side i true s hs] at he
  rcases h.eq_or_of_apply_eq hx (h.side_mem_closedBall _ hs) he with rfl | ⟨j, b, t, ht, rfl, e⟩
  · exact ⟨true, rfl⟩
  · have hp : ((i, true) : κ × Bool) = (j, !b) := by
      by_contra hne
      exact Set.disjoint_left.1 (h.disjoint_side hne) ⟨s, hs, rfl⟩ ⟨t, ht, e.symm⟩
    rw [← hp] at e
    obtain ⟨rfl, -⟩ := Prod.mk.inj hp
    exact ⟨b, by rw [h.injOn_side _ hs ht e]⟩

end IsPageCut

end FarFloer.Contact
