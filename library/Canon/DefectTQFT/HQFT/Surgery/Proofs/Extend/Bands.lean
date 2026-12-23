/-
Bands along the surgery link of a lifted graph.
-/
import Canon.Knot.LinkingNumber
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Present.Drawing

/-!
# Bands along a lifted link

To draw a graph together with a given framed link, each component of the link is made a loop of
the graph through one coupon of size one.  Its thickening is a band along the component: a box of
a coupon and a box of an arc that continue each other at both ends, with the middle line along the
component and the tube's framing, apart from the graph and from the other bands.

## Main definitions

* `ShortProofs.SurgeryHQFT.LoopBands`: bands along the link of a lift.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

/-- Bands along the link of a lift: for each component the box of a coupon and the box of an arc,
which runs from the coupon back to it against the direction of the component, as arcs are run
downwards.  A point `(1 / 2, τ, ε)` of a band is the push-off of the point `(1 / 2, τ, 0)` of the
component along the framing. -/
structure LoopBands (L : GraphLift P) where
  /-- The coupon of a band. -/
  coupon : Fin L.components → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The arc of a band. -/
  arc : Fin L.components → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)
  isSpaceBox_coupon : ∀ c, IsSpaceBox (coupon c)
  isSpaceBox_arc : ∀ c, IsSpaceBox (arc c)
  arc_start : ∀ c, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
    arc c (s, 1 + t, z) = coupon c (portPlace 1 0 s, 3 * t, z)
  arc_end : ∀ c, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
    arc c (s, t, z) = coupon c (portPlace 1 0 s, 1 + 3 * t, z)
  arc_coupon : ∀ c, ∀ p ∈ box, ∀ q ∈ box, arc c p = coupon c q → p.2.1 = 1 ∨ p.2.1 = 0
  disjoint : ∀ c c', c ≠ c' →
    Disjoint (coupon c '' box ∪ arc c '' box) (coupon c' '' box ∪ arc c' '' box)
  disjoint_coupon : ∀ c d, Disjoint (coupon c '' box ∪ arc c '' box) (L.coupon d '' box)
  disjoint_arc : ∀ c a, Disjoint (coupon c '' box ∪ arc c '' box) (L.arc a '' box)
  link_subset : ∀ c t, ∃ τ ∈ Icc (0 : ℝ) 1,
    L.link c t = coupon c (1 / 2, τ, 0) ∨ L.link c t = arc c (1 / 2, τ, 0)
  middle_subset : ∀ c, ∀ τ ∈ Icc (0 : ℝ) 1,
    coupon c (1 / 2, τ, 0) ∈ range (L.link c) ∧ arc c (1 / 2, τ, 0) ∈ range (L.link c)
  forward : ∀ c, ∃ (t : ℝ), ∃ τ ∈ Ioo (0 : ℝ) 1, L.link c t = arc c (1 / 2, τ, 0) ∧
    ∃ l : ℝ, 0 < l ∧ deriv (L.link c) t = -l • deriv (fun u => arc c (1 / 2, u, 0)) τ
  framing : ∀ c, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2, (∀ t, K 0 t = L.link c t) ∧
      (∀ t, ∃ τ ∈ Icc (0 : ℝ) 1,
        (K 0 t = coupon c (1 / 2, τ, 0) ∧ K 1 t = coupon c (1 / 2, τ, ε)) ∨
          (K 0 t = arc c (1 / 2, τ, 0) ∧ K 1 t = arc c (1 / 2, τ, ε))) ∧
      (L.tube.corePair c).sphereLinkingNumber 0 1 = K.linkingNumber 0 1

end ShortProofs.SurgeryHQFT

end
