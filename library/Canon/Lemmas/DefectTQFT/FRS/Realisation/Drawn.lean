/-
Divisions of nets and the networks drawn along them.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Model

/-!
# Networks drawn along divided nets

A division of a net marks finitely many of its points as vertices, all branch points and corners
among them, and, between each two neighbours, one point as an edge.  Along a division a network is drawn: outside small discs at these points its
points are those of the pushed net, the ribbons leave the vertices and run into the edges.

## Main definitions

* `DefectTQFT.FRS.IsDivision G V E`: divisions.
* `DefectTQFT.FRS.IsDrawnAlong P G V E disc K`: the drawn networks.
* `DefectTQFT.FRS.Model.HasStraightCuts P G disc K`: radii across the discs around the zones miss
  the net and, outside the zones, the network.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The points `V` and `E` divide the net: the marks are among `V`, at all other points the net is
a straight line of some chart, those of `E` are inner, every circle of the boundary has a point of
`V`, and every part of the net between them runs from a point of `V` to a point of `E`. -/
structure IsDivision (M G V E : Set X) : Prop where
  marks : M ⊆ V
  finite : V.Finite
  finite' : E.Finite
  subset : V ⊆ G
  subset' : E ⊆ G
  disjoint : Disjoint V E
  edge_interior : ∀ e ∈ E, e ∈ (𝓡∂ 2).interior X
  straight : ∀ x ∈ G \ V, ∃ (W : Net.Disc X) (t : ℝ), W.centrePt = x ∧
    Net.IsStar G W ![fun _ => t, fun _ => t + Real.pi]
  circle : ∀ x ∈ (𝓡∂ 2).boundary X, (connectedComponentIn ((𝓡∂ 2).boundary X) x ∩ V).Nonempty
  segment : ∀ x ∈ G \ (V ∪ E), x ∈ (𝓡∂ 2).interior X →
    ∃ a ∈ V, ∃ e ∈ E, closure (connectedComponentIn (G \ (V ∪ E)) x) =
      insert a (insert e (connectedComponentIn (G \ (V ∪ E)) x))

end

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- The network `K` is drawn along the divided net `G` in the model, with the small discs `disc`.

* The discs are apart, cut the net in stars and cleanly, and contain the marks as centres only;
  those of the bulk insertions are concentric with the zones, contain them and are fixed by the
  embedding, those inside avoid the boundary.
* Each zone holds its fragment and meets the rest in one point of its circle; from there a curve
  across the disc around it misses `K` and the net.
* `K` has the fixed parts of the model; outside the fixed parts it is planar, its coupons lie in
  the discs and its points are those of the pushed net, apart from the discs, where they are
  connected.
* The ribbons of `A` start in the discs of vertices and end in those of edges; every ribbon is
  outside one disc during one interval at most; free ends lie in the fixed parts.
* The line of depth `1` is covered, at each insertion by the only coupon of its field; module
  ribbons run on it positively along the boundary, the ribbons of boundary fields up their collar
  lines from the insertions, below that line. -/
structure IsDrawnAlong (P : Model D) (G V E : Set X.carrier)
    (disc : X.carrier → Net.Disc X.carrier) (K : Network X) : Prop where
  division : IsDivision (markSet X) G V E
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
  zone_rest : ∀ b, ∀ x ∈ (disc (X.bulkPt b)).carrier, P.push x = x
  zone_exit : ∀ b, (K.trace ∩ (P.zone b).rim).Subsingleton ∧ Net.CutsCleanly ∅ K.trace (P.zone b)
  zone_cut : ∀ b, ∃ t : ℝ → ℝ,
    ContDiffOn ℝ ∞ t (Icc (P.zone b).radius (disc (X.bulkPt b)).radius) ∧
      ∀ ρ ∈ Icc (P.zone b).radius (disc (X.bulkPt b)).radius,
        P.push ((P.zone b).coord.symm (Net.polar (P.zone b).centre ρ (t ρ))) ∉ K.trace ∧
          (P.zone b).coord.symm (Net.polar (P.zone b).centre ρ (t ρ)) ∉ G
  fragment : ∀ b, (∃! c, K.kind c = .bulkField b) ∧ (∃! c, K.kind c = .pair b) ∧
    ∀ c, (K.kind c = .pair b ∨ K.kind c = .bulkField b) →
      K.HasShape c ∧ K.plaque c '' RibbonGraphB.unitSquare ⊆ (P.zone b).openPart
  column : ∀ b r above, K.IsVertical b above r → ∀ s ∈ Icc (0 : ℝ) 1,
    (K.strand r s).1 ∈ (P.zone b).openPart
  agree : Network.AgreeOn D.height K P.ref P.fixedPart
  planar : K.IsPlanarNearBoundary P (⋃ b, (P.zone b).openPart)ᶜ
  coupon_in_disc : ∀ c, ¬ K.plaque c '' RibbonGraphB.unitSquare ⊆ ⋃ b, (P.zone b).openPart →
    ∃ q ∈ V ∪ E, K.plaque c '' RibbonGraphB.unitSquare ⊆ P.reach (disc q).openPart
  trace_eq : ∀ x, x ∉ ⋃ q ∈ V ∪ E, (disc q).openPart → (P.push x ∈ K.trace ↔ x ∈ G)
  trace_near : ∀ q ∈ V ∪ E, ∀ x ∈ (disc q).rim, ∀ᶠ y in 𝓝 x, P.push y ∈ K.trace ↔ y ∈ G
  outer : ∀ x, 1 / 2 ≤ P.depth x → P.depth x < 1 → x ∈ K.trace →
    (∃ b, P.proj x = X.bdryPt b) ∨ ∃ q ∈ V ∪ E, x ∈ P.reach (disc q).openPart
  covered : ∀ x, P.depth x = 1 → x ∈ K.trace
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
  free_end : ∀ b, K.graph.IsFree b →
    (K.strand b.1 (RibbonGraphB.level b.2)).1 ∈ P.fixedPart
  module_forward : ∀ r, K.EndsAsModule r → ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ n : TangentSpace (𝓡∂ 2) (K.strand r s).1,
      (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (K.strand r s).1 n) < 0 →
      IsPositivePair X.orientation (K.strand r s).1 n (curveVelocity (K.strand r) s).1
  leg_line : ∀ b r, K.IsBoundaryLeg b r →
    StrictMonoOn (fun s => P.depth (K.strand r s).1) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, P.proj (K.strand r s).1 = X.bdryPt b
  leg_depth : ∀ b r, K.IsBoundaryLeg b r → ∀ s ∈ Icc (0 : ℝ) 1, P.depth (K.strand r s).1 < 1
  leg : ∀ b, ∃ r, K.IsBoundaryLeg b r ∧ K.strand r 0 = (X.bdryPt b, 0)
  field : ∀ b, ∃ c, P.push (X.bdryPt b) ∈ K.plaque c '' RibbonGraphB.unitSquare ∧
    ∀ c', K.kind c' = .boundaryField b ↔ c' = c
  module_line : ∀ r, K.EndsAsModule r → ∀ s ∈ Icc (0 : ℝ) 1, P.depth (K.strand r s).1 = 1

/-- Around each zone a radius of the disc misses the net and, outside the zone, the network. -/
def Model.HasStraightCuts (P : Model D) (G : Set X.carrier)
    (disc : X.carrier → Net.Disc X.carrier) (K : Network X) : Prop :=
  ∀ b, ∃ t : ℝ, (∀ ρ ∈ Ioc 0 (disc (X.bulkPt b)).radius,
      (P.zone b).coord.symm (Net.polar (P.zone b).centre ρ t) ∉ G) ∧
    ∀ ρ ∈ Icc (P.zone b).radius (disc (X.bulkPt b)).radius,
      P.push ((P.zone b).coord.symm (Net.polar (P.zone b).centre ρ t)) ∉ K.trace

end DefectTQFT.FRS

end
