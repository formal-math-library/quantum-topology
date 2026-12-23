/-
Families of links between two drawn links that rest outside the cylinder over a disc.
-/
import Canon.FoamCategories.Lasagna.MovieMap
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.PairInvariance
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.SegmentLift

/-!
# Families over a disc

A cobordism traced by links that rest outside the cylinder over a disc gives a family of links
between the two drawn links.  An extended arc of the first diagram and one of the second may be
the start and the end of one track of this family with ends that stay alone over their points.

## Main definitions

* `FloerLinks.OnePigment.MoveWrithe.IsDiscFamily`: the family.
* `FloerLinks.OnePigment.MoveWrithe.IsArcTrack`: a track from one extended arc to another.

## Main results

* `FloerLinks.OnePigment.MoveWrithe.isDiscFamily_of_isTracedBy`: traced cobordisms give families.
-/

noncomputable section

open Set GlFoam FoamCat
open scoped Manifold ContDiff
open FloerLinks.MovePlacement (EdgeChain)

namespace FloerLinks.OnePigment.MoveWrithe

variable {X Y : DrawnLink} {U : Set (ℝ × ℝ)} {n : ℕ}
  {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- The links lead from that of `X` to that of `Y` and rest outside the cylinder over the image of
the disc, outside of whose interior the placements agree. -/
structure IsDiscFamily (X Y : DrawnLink) (U : Set (ℝ × ℝ))
    (Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop where
  continuous : ∀ i, Continuous fun p : ℝ × ℝ => Φ p.1 i p.2
  start : (Φ 0).carrier = X.link.carrier
  stop : (Φ 1).carrier = Y.link.carrier
  rest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ X.chart '' U →
    (x ∈ (Φ t).carrier ↔ x ∈ X.link.carrier)
  chart_eq : EqOn X.chart Y.chart (interior U)ᶜ

/-- A traced cobordism that rests outside the cylinder gives a family. -/
theorem isDiscFamily_of_isTracedBy {E : Knot.LinkCobordism X.link Y.link}
    {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.numComponents}
    (htr : IsTracedBy X Y E Φ) (hchart : EqOn X.chart Y.chart (interior U)ᶜ)
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ X.chart '' U →
      ((x, t) ∈ E.carrier ↔ x ∈ X.link.carrier)) :
    IsDiscFamily X Y U Φ where
  continuous i := (htr.1 i).continuous
  start := by
    obtain ⟨ε, hε, h⟩ := E.bottom'
    exact ext fun x => (htr.2 0 (left_mem_Icc.2 zero_le_one) x).symm.trans ((h 0 hε).1 x)
  stop := by
    obtain ⟨ε, hε, h⟩ := E.top'
    exact ext fun x =>
      (htr.2 1 (right_mem_Icc.2 zero_le_one) x).symm.trans ((h 1 (by linarith)).1 x)
  rest t ht x hx := (htr.2 t ht x).symm.trans (hrest t ht x hx)
  chart_eq := hchart

/-- The lifted extended arcs `C` and `C'` are the start and the end of one track, whose ends are
alone over their points at all times. -/
def IsArcTrack (Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {D D' : DrawnDiagram} (γ : Fin D.numEdges → ℝ → EuclideanSpace ℝ (Fin 3))
    (γ' : Fin D'.numEdges → ℝ → EuclideanSpace ℝ (Fin 3)) (C : EdgeChain D) (C' : EdgeChain D') :
    Prop :=
  ∃ k α β, IsTrack Φ k α β (chainLift γ C 0) (chainLift γ C 1) ∧
    RunsTrack Φ k α β 0 (chainLift γ C) ∧ RunsTrack Φ k α β 1 (chainLift γ' C') ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ (Φ t).carrier, ∀ u ∈ ({0, 1} : Set ℝ),
      planeProj x = planeProj (chainLift γ C u) → x = chainLift γ C u

end FloerLinks.OnePigment.MoveWrithe
