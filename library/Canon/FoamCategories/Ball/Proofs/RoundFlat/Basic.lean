/-
Flat events over round discs and the stages into which they are cut.
-/
import Canon.FoamCategories.Ball.Proofs.ShapedSteps
import Canon.Lemmas.FloerLinks.MorseFlat.Proofs.PlacedSurgery
import Canon.Lemmas.FloerLinks.MorseFlat.Proofs.SaddleWindow

/-!
# Round flat events

A flat event is round when the placements take a round disc of the diagrams onto a round disc of
the plane, whose rim the picture crosses cleanly, and it lies at one height over a compact set
inside, outside which nothing changes.  A flat cobordism in Morse position is cut into stages:
stills, without critical points of the time, and single critical points in small round discs
outside which nothing changes, saddles in normal form.

## Main definitions

* `FloerLinks.EventValues.IsFlatOver`, `FloerLinks.EventValues.IsFlatMorse`: flat
  cobordisms over a set, and those in Morse position.
* `FloerLinks.EventValues.IsRoundFlat`: round flat events.
* `FloerLinks.EventValues.IsOneCritical`: a stage with one critical point.
* `FloerLinks.EventValues.IsStaged`: stacks of stages.

This file contains helper definitions only.
-/

noncomputable section

open FoamCat Set GlFoam
open scoped Manifold

namespace FloerLinks.EventValues

open FlatMap MorseFlat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N n m : ℕ}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- The cobordism does not change outside the cylinder over `V` and lies at the height `z₀` over
it. -/
structure IsFlatOver (S : Knot.LinkCobordism K L) (V : Set (ℝ × ℝ)) (z₀ : ℝ) : Prop where
  rest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ V → ((x, t) ∈ S.carrier ↔ x ∈ K.carrier)
  height : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ V → (x, t) ∈ S.carrier → x 2 = z₀

/-- A flat cobordism whose critical points of the time are non-degenerate, finitely many, one at a
time and over the interior. -/
structure IsFlatMorse (S : Knot.LinkCobordism K L) (V : Set (ℝ × ℝ)) (z₀ : ℝ) : Prop
    extends IsFlatOver S V z₀ where
  finite_critical : {p | S.toSlab.IsCriticalPoint p}.Finite
  critical : ∀ p, S.toSlab.IsCriticalPoint p →
    planeProj p.1 ∈ interior V ∧ S.toSlab.IsNondegenerateCriticalPoint p
  eq_of_time : ∀ p q, S.toSlab.IsCriticalPoint p → S.toSlab.IsCriticalPoint q → p.2 = q.2 → p = q

/-- A flat event over the disc at `o` of radius `ρ`, which the placements take onto that at `c` of
radius `r`, at the height `z₀` over a compact set inside, outside which nothing changes; its
picture over the disc has the shape of the piece. -/
structure IsRoundFlat (X Y : DrawnLink) (E : Knot.LinkCobordism X.link Y.link) (o : ℝ × ℝ) (ρ : ℝ)
    (c : ℝ × ℝ) (r : ℝ) (V : Set (ℝ × ℝ)) (z₀ : ℝ) (T : LocalTerm N) {d : ℤ}
    (F : GradedChainMap N X.diagram Y.diagram d) : Prop where
  radius_pos : 0 < ρ
  flat : IsFlatMap (Canon.roundDisc o ρ) T F
  rim : TouchesRimAtEnds X.diagram (Canon.roundDisc o ρ)
  rim' : TouchesRimAtEnds Y.diagram (Canon.roundDisc o ρ)
  chart_disc : X.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r
  chart_eq : EqOn X.chart Y.chart (interior (Canon.roundDisc o ρ))ᶜ
  clean : X.link.toPeriodOne.HasCleanRim c r
  compact : IsCompact V
  subset : V ⊆ Canon.openRoundDisc c r
  flatOver : IsFlatOver E V z₀
  shape : IsShaped X.chart Y.chart (rimPoints X.diagram (Canon.roundDisc o ρ)) T
    (flatShadow E (Canon.roundDisc c r))

open Canon Canon.LinkCobordism in
/-- A stage with one critical point of the kind `d` in the small disc at `c'` of radius `r'`
inside `V`, outside a smaller one of which nothing changes. -/
def IsOneCritical (V : Set (ℝ × ℝ)) (d : ℤ) (c' : ℝ × ℝ) (r' : ℝ)
    (S : Knot.LinkCobordism K L) : Prop :=
  0 < r' ∧ Canon.roundDisc c' r' ⊆ interior V ∧
  (∃ s, 0 ≤ s ∧ s < r' ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ Canon.roundDisc c' s →
    ((x, t) ∈ S.carrier ↔ x ∈ K.carrier)) ∧
  K.toPeriodOne.HasCleanRim c' r' ∧
  ∀ {L₀ L₁ : Canon.Link} (G : Canon.LinkCobordism L₀ L₁) {a b : ℝ},
    S.toSlab.IsPart G a b → G.IsColumn c' r' a b →
    G.IsMorseWindow c' r' a b ∧ G.HasMorseTangles c' r' a b d ∧
      ∀ p ∈ G.columnPiece c' r' a b, G.IsCriticalPoint p →
      d = 1 ∧ (IsLocalMinOn (fun q : SpaceTime => q.2) G.carrier p ∨
          IsLocalMaxOn (fun q : SpaceTime => q.2) G.carrier p) ∨
        d = -1 ∧ ¬ IsLocalMinOn (fun q : SpaceTime => q.2) G.carrier p ∧
          ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) G.carrier p

/-- Stacks of stages, the links between which have regular projections; a saddle stage, moved
to the origin, is in normal form. -/
inductive IsStaged (V : Set (ℝ × ℝ)) (z₀ : ℝ) : ∀ {n m : ℕ}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m},
    Knot.LinkCobordism K L → Prop
  | still {n m : ℕ}
      {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
      {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
      {S : Knot.LinkCobordism K L} :
      IsFlatOver S V z₀ → (∀ p, ¬ S.toSlab.IsCriticalPoint p) → IsStaged V z₀ S
  | critical {n m : ℕ}
      {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
      {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
      {S : Knot.LinkCobordism K L} {d : ℤ} {c' : ℝ × ℝ} {r' : ℝ} :
      IsFlatOver S V z₀ → IsOneCritical V d c' r' S →
      (d = -1 → ∃ (t ε : ℝ) (w θ : ℝ → ℝ),
        IsSaddleSlab (translated S (centring c' z₀)).toSlab t ε r' w θ) →
      IsStaged V z₀ S
  | stack {n l m : ℕ}
      {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
      {J : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
      {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
      {S₁ : Knot.LinkCobordism K J} {S₂ : Knot.LinkCobordism J L} :
      (∃ P : Diagram.PlaneDiagram l, P.IsProjectionOf J) →
      IsStaged V z₀ S₁ → IsStaged V z₀ S₂ → IsStaged V z₀ (S₁.stack S₂)

end FloerLinks.EventValues

end
