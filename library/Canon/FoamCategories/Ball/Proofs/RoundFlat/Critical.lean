/-
A stage with one critical point of the time: drawings of both ends, a flat map, a Morse event and
the shape.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Critical.Extremum
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Critical.Saddle

/-!
# Critical stages

A stage with one critical point is the step of a birth, a death or a saddle.

## Main results

* `FloerLinks.EventValues.IsOneCritical.isColumn`: the disc of such a stage is a column.
* `FloerLinks.EventValues.IsOneCritical.kind`: the kind is that of an extremum or of a saddle.
* `FloerLinks.EventValues.exists_criticalStep`: **a critical stage is a Morse event of its
  shape**, from a drawing of its first end redrawn in the small disc.
-/

noncomputable section

open GlFoam FoamCat Set Canon.LinkCobordism
open scoped Manifold

namespace FloerLinks.EventValues

open FlatMap MorseFlat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {X : DrawnLink} {n : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {S : Knot.LinkCobordism X.link L} {V : Set (ℝ × ℝ)} {z₀ : ℝ} {d : ℤ} {o c : ℝ × ℝ} {ρ r : ℝ}

/-- The disc of a stage with one critical point is a column of the whole stage. -/
theorem IsOneCritical.isColumn (hone : IsOneCritical V d c r S)
    (hP : ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf L) : S.toSlab.IsColumn c r 0 1 := by
  obtain ⟨hr, -, ⟨s, hs0, hsr, hrest⟩, hclean, -⟩ := hone
  have hgen := X.draws.2.1.choose_spec.isGeneric_toPeriodOne
  refine isColumn_of_resting hr zero_lt_one subset_rfl
    (isClosed_le (by fun_prop) continuous_const : IsClosed (Canon.roundDisc c s))
    (fun x hx => lt_of_le_of_lt (show _ ≤ s ^ 2 from hx)
      (pow_lt_pow_left₀ hsr hs0 two_ne_zero))
    (fun t ht x hx => ?_) hgen (IsSliceAt.isGenericOver_univ S.toSlab.slice_zero hgen)
    (IsSliceAt.isGenericOver_univ S.toSlab.slice_one hP.choose_spec.isGeneric_toPeriodOne) hclean
  rw [Knot.Link.image_toPeriodOne]
  exact ⟨fun h => (hrest t ht x hx).1 h.1, fun h => ⟨(hrest t ht x hx).2 h, ht⟩⟩

/-- The kind of a stage with one critical point is that of an extremum or of a saddle. -/
theorem IsOneCritical.kind (hone : IsOneCritical V d c r S)
    (hP : ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf L) : d = 1 ∨ d = -1 := by
  obtain ⟨hwin, -, hpoint⟩ := hone.2.2.2.2 S.toSlab S.toSlab.isPart_self (hone.isColumn hP)
  obtain ⟨p, hp, hnd, -, -⟩ := hwin.exists_critical
  exact (hpoint p hp hnd.1).imp And.left And.left

/-- **A critical stage is a Morse event of its shape**: for a drawing fitted to the small disc,
similar on its rim and, at a saddle in normal form, with the quadrilaterals of the crossings clear
of it, a flat map from the drawing redrawn in the disc. -/
theorem exists_criticalStep (hN : 2 ≤ N) (hρ : 0 < ρ)
    (hfit : FitsDisc X.diagram (Canon.roundDisc o ρ) X.diagram.numCrossings)
    (hrim : TouchesRimAtEnds X.diagram (Canon.roundDisc o ρ))
    (hquad : ∀ x, Disjoint (convexHull ℝ (corners X.diagram x)) (Canon.roundDisc o ρ))
    (himg : X.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hfix : ∀ p ∈ frontier (Canon.roundDisc o ρ), X.chart p = c + (r / ρ) • (p - o))
    (hP : ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf L) (hS : IsFlatOver S V z₀)
    (hone : IsOneCritical V d c r S)
    (hslab : d = -1 → ∃ (t ε : ℝ) (w θ : ℝ → ℝ),
      IsSaddleSlab (translated S (centring c z₀)).toSlab t ε r w θ) :
    ∃ (D₀ : GlFoam.DrawnDiagram) (hu₀ : D₀.IsUncoloured) (ha₀ : CrossingsApart D₀)
      (h₀ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hd₀ : Draws D₀ X.link h₀)
      (D : GlFoam.DrawnDiagram) (hu : D.IsUncoloured) (ha : CrossingsApart D)
      (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hd : Draws D L h) (T : LocalTerm N)
      (F : GradedChainMap N D₀ D ((1 - (N : ℤ)) * d)),
      AgreeOutside X.diagram D₀ (Canon.roundDisc o ρ) X.diagram.numCrossings ∧
      D₀.numCrossings = X.diagram.numCrossings ∧
      EqOn h₀ X.chart (interior (Canon.roundDisc o ρ))ᶜ ∧
      IsFlatMap (Canon.roundDisc o ρ) T F ∧
      IsMorseEvent (N := N) ⟨D₀, hu₀, ha₀, X.numComponents, X.link, h₀, hd₀⟩
        ⟨D, hu, ha, n, L, h, hd⟩ S o ρ d F c r ∧
      IsShaped h₀ h (rimPoints D₀ (Canon.roundDisc o ρ)) T
        (flatShadow (X := ⟨D₀, hu₀, ha₀, X.numComponents, X.link, h₀, hd₀⟩)
          (Y := ⟨D, hu, ha, n, L, h, hd⟩) S (Canon.roundDisc c r)) := by
  obtain rfl | rfl := hone.kind hP
  · exact exists_extremumStep hN hρ hfit hrim himg hP hS hone
  · obtain ⟨t, ε, w, θ, h⟩ := hslab rfl
    exact exists_saddleStep hN hρ hfit hquad himg hfix hone h

end FloerLinks.EventValues

end
