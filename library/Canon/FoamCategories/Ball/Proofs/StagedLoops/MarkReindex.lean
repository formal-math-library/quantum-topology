/-
Carried steps with some of the marks, named by any index.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Chain

/-!
# Marks named anew

A step that carries a family of marks carries each family chosen from it, with repetitions or
without some of them: the conditions are on each mark for itself, and the fewer marks the more
passages.

## Main results

* `FloerLinks.Sweep.IsCarriedBetween.reindex`: **steps carry chosen marks.**
-/

noncomputable section

open GlFoam FoamCat FoamCat.DrawingCode Knot
open FloerLinks.LocalMaps FloerLinks.TraceMatching
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ} {α β P : Type*}

/-- A carried map carries the chosen marks. -/
theorem IsCarried.reindex {D D' : DrawnDiagram} {d : ℤ} {f : GradedChainMap N D D' d}
    {m : β → Fin D.numCrossings} {m' : β → Fin D'.numCrossings} {π : P → D.Piece}
    {π' : P → D'.Piece} (h : IsCarried f m m' π π') (g : α → β) :
    IsCarried f (m ∘ g) (m' ∘ g) π π' := by
  obtain ⟨F, hF, hmark, hslide⟩ := h
  refine ⟨F, hF, ⟨hmark.comm, hmark.degree, fun x y hne a => hmark.mark x y hne (g a)⟩,
    fun p => ?_⟩
  obtain ⟨H, hH, e⟩ := hslide p
  exact ⟨H, ⟨hH.degree, fun x y hne a => hH.mark x y hne (g a)⟩, e⟩

/-- What is placed is placed with the chosen marks. -/
theorem IsPlacedAt.reindex {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {a : SameLink.Drawing L} {m : β → Fin a.diagram.numCrossings} {π : P → a.diagram.Piece}
    {M : β → Fin n × ℝ} {τ : P → Fin n × ℝ} (h : IsPlacedAt a m π M τ) (g : α → β) :
    IsPlacedAt a (m ∘ g) π (M ∘ g) τ := by
  refine ⟨fun x => h.1 (g x), fun p => ?_⟩
  obtain ⟨e, he, hpe, hz⟩ := h.2 p
  refine ⟨e, he, hpe.mono (fun _ _ hab => ?_), hz⟩
  cases hab with
  | meet hp hq h₁ h₂ => exact .meet hp hq h₁ h₂
  | left hc => exact .left fun a => hc (g a)
  | right hc => exact .right fun a => hc (g a)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Q : V → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {x y : V}

/-- **Steps carry chosen marks.** -/
theorem IsCarriedBetween.reindex (hN : 2 ≤ N) {hQ : Link.IsLinkFamily Q}
    {M M' : β → Fin n × ℝ} {τ τ' : P → Fin n × ℝ}
    (h : IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y))
      M M' τ τ')
    (hx : ∃ (a : SameLink.Drawing (Q x)) (m : β → Fin a.diagram.numCrossings)
      (π : P → a.diagram.Piece), IsPlacedAt a m π M τ)
    (hy : ∃ (b : SameLink.Drawing (Q y)) (m : β → Fin b.diagram.numCrossings)
      (π : P → b.diagram.Piece), IsPlacedAt b m π M' τ') (g : α → β) :
    IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y))
      (M ∘ g) (M' ∘ g) τ τ' := by
  obtain ⟨a, m, π, ha⟩ := hx
  obtain ⟨b, m', π', hb⟩ := hy
  obtain ⟨F, hF, hp, hS⟩ := h ha hb
  exact .of_drawings hN hQ (ha.reindex g) (hb.reindex g) ⟨F, hF.reindex g, hp, hS⟩

end FloerLinks.Sweep

end
