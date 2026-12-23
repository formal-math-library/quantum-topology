/-
The place of the basepoint of a stage, and the moves which keep it.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Stages

/-!
# Stages at a point

A stage has one basepoint, so there is one point of the manifold at which it puts it.  The moves
which keep a set carry stages at points of the set to stages at points of the set, those which
keep a point keep the stages at this point, and moves of circles and bends keep the point.

## Main definitions

* `FloerAnalysis.MOV.Stage.IsAtPoint w A`: the basepoint of `A` lies at `w`.

## Main results

* `FloerAnalysis.MOV.Stage.exists_isAtPoint`: every stage is at a point.
* `FloerAnalysis.MOV.Stage.IsStepKeeping.exists_isAtPoint`: steps keeping a set keep the stages at
  its points.
-/

noncomputable section

open Set Function Canon
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV.Stage

variable {M : ClosedOrientedManifold 3} {A B : Stage M} {L : Set M.carrier} {p q w : M.carrier}

/-- The basepoint of the stage lies at the point. -/
def IsAtPoint (w : M.carrier) (A : Stage M) : Prop :=
  A.map '' range A.diagram.w = {w}

/-- A stage is at some point. -/
theorem exists_isAtPoint (A : Stage M) : ∃ p, A.IsAtPoint p := by
  obtain ⟨i⟩ : Nonempty (Fin A.diagram.k) := ⟨⟨0, A.k_eq_one ▸ one_pos⟩⟩
  have hall : ∀ j, j = i := fun j => by
    have h₁ := i.isLt
    have h₂ := j.isLt
    have := A.k_eq_one
    exact Fin.ext (by omega)
  exact ⟨A.map (A.diagram.w i), (range_comp A.map A.diagram.w).symm.trans
    ((congrArg range (funext fun j => by rw [comp_apply, hall j])).trans
      (have : Nonempty (Fin A.diagram.k) := ⟨i⟩; range_const))⟩

/-- A stage is at one point only. -/
theorem IsAtPoint.eq (h : A.IsAtPoint p) (h' : A.IsAtPoint q) : p = q :=
  singleton_eq_singleton_iff.1 (h.symm.trans h')

/-- Carrying along takes the point along. -/
theorem isAtPoint_of_carried {F : M.carrier → M.carrier}
    {φ : A.diagram.Surface → B.diagram.Surface} (hφ : φ '' range A.diagram.w = range B.diagram.w)
    (he : B.map ∘ φ = F ∘ A.map) (h : A.IsAtPoint p) : B.IsAtPoint (F p) := by
  rw [IsAtPoint, ← hφ, ← image_comp, he, image_comp, h, image_singleton]

/-- Carrying along keeping a set takes a stage at a point of the set to one at such a point. -/
theorem IsCarriedKeeping.exists_isAtPoint (h : IsCarriedKeeping L A B) (hA : A.IsAtPoint p)
    (hp : p ∈ L) : ∃ q ∈ L, B.IsAtPoint q := by
  obtain ⟨Ψ, φ, -, -, hL, hφ, -, he⟩ := h
  exact ⟨Ψ 1 p, hL 1 ▸ mem_image_of_mem _ hp, isAtPoint_of_carried hφ.2.2.2 he hA⟩

/-- Carrying along keeping a set comes from a stage at a point of the set if it leads to one. -/
theorem IsCarriedKeeping.exists_isAtPoint_of_carried (h : IsCarriedKeeping L A B)
    (hB : B.IsAtPoint q) (hq : q ∈ L) : ∃ p ∈ L, A.IsAtPoint p := by
  obtain ⟨p, hp⟩ := A.exists_isAtPoint
  obtain ⟨Ψ, φ, -, -, hL, hφ, -, he⟩ := h
  rw [hB.eq (isAtPoint_of_carried hφ.2.2.2 he hp), ← hL 1] at hq
  exact ⟨p, (Ψ 1).injective.mem_set_image.1 hq, hp⟩

/-- Carrying along keeping a point keeps the stages at the point. -/
theorem IsCarriedKeeping.isAtPoint (h : IsCarriedKeeping {w} A B) (hA : A.IsAtPoint w) :
    B.IsAtPoint w := by
  obtain ⟨q, rfl, hq⟩ := h.exists_isAtPoint hA rfl
  exact hq

/-- The moves of circles keep the point. -/
theorem IsCircleStep.isAtPoint_iff (h : IsCircleStep A B) : B.IsAtPoint p ↔ A.IsAtPoint p := by
  obtain ⟨-, e, he, hw, -⟩ := h
  rw [IsAtPoint, IsAtPoint, ← hw, ← image_comp, he]

/-- Bends keep the point. -/
theorem IsBendStep.isAtPoint_iff (h : IsBendStep A B) : B.IsAtPoint p ↔ A.IsAtPoint p := by
  obtain ⟨ψ, q, f, -, -, -, -, hd, -, -, -, hw, hfix, -⟩ := h
  rw [IsAtPoint, IsAtPoint, hw, ← image_comp]
  refine (iff_of_eq (congrArg (· = _) (image_congr fun x hx => ?_)))
  exact (hfix x fun hx' => (disjoint_left.1 hd hx'
    (range_comp A.map A.diagram.w ▸ mem_image_of_mem _ hx)).elim).2

/-- A step keeping a set takes a stage at a point of the set to one at such a point. -/
theorem IsStepKeeping.exists_isAtPoint (h : IsStepKeeping L A B) (hA : A.IsAtPoint p)
    (hp : p ∈ L) : ∃ q ∈ L, B.IsAtPoint q := by
  rcases h with (hc | hc | hb) | hc | hc | hb
  · exact hc.exists_isAtPoint hA hp
  · exact ⟨p, hp, hc.isAtPoint_iff.2 hA⟩
  · exact ⟨p, hp, hb.isAtPoint_iff.2 hA⟩
  · exact hc.exists_isAtPoint_of_carried hA hp
  · exact ⟨p, hp, hc.isAtPoint_iff.1 hA⟩
  · exact ⟨p, hp, hb.isAtPoint_iff.1 hA⟩

end FloerAnalysis.MOV.Stage

end
