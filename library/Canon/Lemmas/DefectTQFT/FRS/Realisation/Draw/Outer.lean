/-
The outer parts of drawn networks.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Drawn
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Basic

/-!
# Outer parts of drawn networks

To draw a net, the part of a given drawn network inside the zones and in the outer half of the
collar is kept and the rest is drawn anew.  The two are spliced along thin fringes: rings around
the zones, met by one ribbon of the fragment at most, and a band above depth `1 / 2`, met only by
the ribbons of boundary insertions.

## Main definitions

* `DefectTQFT.FRS.Model.inside P ε`, `DefectTQFT.FRS.Model.fringe P ε`: the kept part, slightly
  enlarged, and the open fringe around its frontier.
* `DefectTQFT.FRS.IsFringe P K ε`: the network is simple in the fringe.
* `DefectTQFT.FRS.IsOuterPart P G V E disc t ε K₁ K`: the new part outside, fitting to `K₁`.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

namespace Model

variable (P : Model D)

/-- The points of the chart of a zone at a distance from its centre in a set. -/
def ring (b : X.Bulk) (S : Set ℝ) : Set X.carrier :=
  (P.zone b).chart.source ∩ (fun x => dist ((P.zone b).coord x) (P.zone b).centre) ⁻¹' S

/-- The zones and the outer half of the collar, enlarged by `ε`. -/
def inside (ε : ℝ) : Set X.carrier :=
  {x | P.depth x < 1 / 2 + ε} ∪ ⋃ b, P.ring b (Iio ((P.zone b).radius + ε))

/-- The open fringe of width `2ε` around the fixed part. -/
def fringe (ε : ℝ) : Set X.carrier :=
  {x | 1 / 2 < P.depth x ∧ P.depth x < 1 / 2 + 2 * ε} ∪
    ⋃ b, P.ring b (Ioo (P.zone b).radius ((P.zone b).radius + 2 * ε))

end Model

/-- In the fringe of width `2ε` the network `K` is simple.

* The closed rings lie in the interior of the surface beyond the collar, are in the charts and
  are apart.
* The coupons are inside the zones or away from the enlarged fixed part.
* The ring of a zone is met by nothing or by one graph over the radius, of colour `A`, run
  through in one direction.
* The band is met only over boundary insertions, over each by the whole line, of the colour of
  the insertion, run through upwards. -/
structure IsFringe (P : Model D) (K : Network X) (ε : ℝ) : Prop where
  pos : 0 < ε
  small : 1 / 2 + 2 * ε < 1
  target : ∀ b, closedBall (P.zone b).centre ((P.zone b).radius + 2 * ε) ⊆
    ((P.zone b).coord).target
  deep : ∀ b, P.ring b (Iic ((P.zone b).radius + 2 * ε)) ⊆
    {x | 1 < P.depth x} ∩ (𝓡∂ 2).interior X.carrier
  apart : ∀ b b', b ≠ b' → Disjoint (P.ring b (Iic ((P.zone b).radius + 2 * ε)))
    (P.ring b' (Iic ((P.zone b').radius + 2 * ε)))
  coupon : ∀ c, K.plaque c '' RibbonGraphB.unitSquare ⊆ ⋃ b, (P.zone b).openPart ∨
    Disjoint (K.plaque c '' RibbonGraphB.unitSquare) (closure (P.inside ε))
  spliceable : K.IsSpliceable (P.inside ε) (P.fringe ε)
  exit : ∀ b, Disjoint K.trace
      (P.ring b (Icc (P.zone b).radius ((P.zone b).radius + 2 * ε))) ∨
    ∃ (φ : ℝ → ℝ) (dir : ℝ), (dir = 1 ∨ dir = -1) ∧
      ContDiffOn ℝ ∞ φ (Icc (P.zone b).radius ((P.zone b).radius + 2 * ε)) ∧
      K.trace ∩ P.ring b (Icc (P.zone b).radius ((P.zone b).radius + 2 * ε)) =
        (fun ρ => (P.zone b).coord.symm (Net.polar (P.zone b).centre ρ (φ ρ))) ''
          Icc (P.zone b).radius ((P.zone b).radius + 2 * ε) ∧
      ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
        (K.strand r s).1 ∈ P.ring b (Icc (P.zone b).radius ((P.zone b).radius + 2 * ε)) →
          (K.strand r s).2 = 0 ∧ K.framing r s = (0, 1) ∧ K.colouring.ribbon r = A ∧
          0 < dir * derivWithin
            (fun s => dist ((P.zone b).coord (K.strand r s).1) (P.zone b).centre) (Icc 0 1) s
  band : ∀ x ∈ K.trace, 1 / 2 ≤ P.depth x → P.depth x ≤ 1 / 2 + 2 * ε →
    ∃ b, P.proj x = X.bdryPt b
  leg : ∀ b, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ P.depth (K.strand r s).1 →
    P.depth (K.strand r s).1 ≤ 1 / 2 + 2 * ε → P.proj (K.strand r s).1 = X.bdryPt b →
      (K.strand r s).2 = 0 ∧ K.framing r s = (0, 1) ∧
      K.colouring.ribbon r = X.bdryColour b ∧
      0 < derivWithin (fun s => P.depth (K.strand r s).1) (Icc 0 1) s
  line : ∀ b, ∀ x ∈ collarLine P.depth P.proj (X.bdryPt b),
    1 / 2 ≤ P.depth x → P.depth x ≤ 1 / 2 + 2 * ε → x ∈ K.trace

/-- The network `K` is the part of a drawing of the divided net outside the kept part of `K₁`.

* It fits to `K₁` in the fringe and has there no coupon; its coupons are those of the vertices
  and edges of the net.
* It has the properties of drawn networks outside the fixed part; its free ends lie in the
  enlarged fixed part.
* The line of depth `1` is covered, at each insertion by the only coupon of its field.  The
  ribbons at the band stay over their insertion below that line, and each insertion has one. -/
structure IsOuterPart (P : Model D) (G V E : Set X.carrier)
    (disc : X.carrier → Net.Disc X.carrier) (t : X.Bulk → ℝ → ℝ) (ε : ℝ) (K₁ K : Network X) :
    Prop where
  spliceable : K.IsSpliceable (P.inside ε) (P.fringe ε)
  agree : Network.AgreeOn D.height K K₁ (P.fringe ε)
  trace_agree : ∀ x ∈ P.inside ε, 1 / 2 ≤ P.depth x → x ∉ ⋃ b, (P.zone b).openPart →
    (x ∈ K.trace ↔ x ∈ K₁.trace)
  kind : ∀ c b, K.kind c ≠ .pair b ∧ K.kind c ≠ .bulkField b
  coupon : ∀ c, Disjoint (K.plaque c '' RibbonGraphB.unitSquare) (closure (P.inside ε)) ∧
    ∃ q ∈ V ∪ E, K.plaque c '' RibbonGraphB.unitSquare ⊆ P.reach (disc q).openPart
  planar : K.IsPlanarNearBoundary P (⋃ b, (P.zone b).openPart)ᶜ
  centre : ∀ q ∈ V ∪ E, (disc q).centrePt = q
  star : ∀ q ∈ V ∪ E, ∃ (n : ℕ) (θ : Fin n → ℝ → ℝ), Net.IsStar G (disc q) θ
  apart : ∀ q ∈ V ∪ E, ∀ q' ∈ V ∪ E, q ≠ q' → Disjoint (disc q).carrier (disc q').carrier
  cuts : ∀ q ∈ V ∪ E, Net.CutsCleanly ∅ G (disc q)
  marks_centre : ∀ q ∈ V ∪ E, markSet X ∩ (disc q).carrier ⊆ {q}
  inner : ∀ q ∈ V ∪ E, q ∈ (𝓡∂ 2).interior X.carrier →
    (disc q).carrier ⊆ (𝓡∂ 2).interior X.carrier
  zone_subset : ∀ b, (P.zone b).carrier ⊆ (disc (X.bulkPt b)).openPart
  zone_chart : ∀ b, (disc (X.bulkPt b)).chart = (P.zone b).chart ∧
    (disc (X.bulkPt b)).centre = (P.zone b).centre
  ring_subset : ∀ b, P.ring b (Iic ((P.zone b).radius + ε)) ⊆
    P.push '' (disc (X.bulkPt b)).openPart
  zone_cut : ∀ b, ∀ ρ ∈ Icc (P.zone b).radius (disc (X.bulkPt b)).radius,
    P.push ((P.zone b).coord.symm (Net.polar (P.zone b).centre ρ (t b ρ))) ∉ K.trace
  trace_eq : ∀ x, x ∉ ⋃ q ∈ V ∪ E, (disc q).openPart → (P.push x ∈ K.trace ↔ x ∈ G)
  trace_near : ∀ q ∈ V ∪ E, ∀ x ∈ (disc q).rim, ∀ᶠ y in 𝓝 x, P.push y ∈ K.trace ↔ y ∈ G
  outer : ∀ x, 1 / 2 ≤ P.depth x → P.depth x < 1 → x ∈ K.trace →
    (∃ b, P.proj x = X.bdryPt b) ∨ ∃ q ∈ V ∪ E, x ∈ P.reach (disc q).openPart
  connected : ∀ q ∈ V ∪ E,
    IsPreconnected (K.trace ∩ P.push '' ((disc q).carrier \ ⋃ b, (P.zone b).openPart))
  starts : ∀ q ∈ V, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, K.colouring.ribbon r = A →
    (K.strand r s).1 ∈ P.push '' ((disc q).carrier \ ⋃ b, (P.zone b).openPart) →
      1 < P.depth (K.strand r s).1 →
      ∀ s' ∈ Icc (0 : ℝ) 1, s' ≤ s → (K.strand r s').1 ∈ P.reach (disc q).carrier
  ends : ∀ q ∈ E, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (K.strand r s).1 ∈ P.push '' (disc q).carrier →
    ∀ s' ∈ Icc (0 : ℝ) 1, s ≤ s' → (K.strand r s').1 ∈ P.push '' (disc q).carrier
  interval : ∀ q ∈ V ∪ E, ∀ r,
    OrdConnected {s ∈ Icc (0 : ℝ) 1 | (K.strand r s).1 ∉ P.reach (disc q).openPart}
  module_line : ∀ r, K.EndsAsModule r → ∀ s ∈ Icc (0 : ℝ) 1, P.depth (K.strand r s).1 = 1
  free_end : ∀ b, K.graph.IsFree b →
    (K.strand b.1 (RibbonGraphB.level b.2)).1 ∈ P.inside ε
  module_forward : ∀ r, K.EndsAsModule r → ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ n : TangentSpace (𝓡∂ 2) (K.strand r s).1,
      (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (K.strand r s).1 n) < 0 →
      IsPositivePair X.orientation (K.strand r s).1 n (curveVelocity (K.strand r) s).1
  leg_line : ∀ b r, K.IsBoundaryLeg b r →
    StrictMonoOn (fun s => P.depth (K.strand r s).1) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, P.proj (K.strand r s).1 = X.bdryPt b
  covered : ∀ x, P.depth x = 1 → x ∈ K.trace
  leg_depth : ∀ b r, K.IsBoundaryLeg b r → ∀ s ∈ Icc (0 : ℝ) 1, P.depth (K.strand r s).1 < 1
  leg : ∀ b, ∃ r, K.IsBoundaryLeg b r ∧ P.depth (K.strand r 0).1 = 1 / 2
  field : ∀ b, ∃ c, P.push (X.bdryPt b) ∈ K.plaque c '' RibbonGraphB.unitSquare ∧
    ∀ c', K.kind c' = .boundaryField b ↔ c' = c
  leg_below : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, P.depth (K.strand r s).1 < 1 / 2 + ε →
    ∃ b, ∀ s' ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ P.depth (K.strand r s').1 ∧
      P.depth (K.strand r s').1 < 1 ∧ P.proj (K.strand r s').1 = X.bdryPt b

end DefectTQFT.FRS

end
