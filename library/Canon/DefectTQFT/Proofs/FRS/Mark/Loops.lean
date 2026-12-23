/-
Loops around the fragments at bulk insertions.
-/
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.DefectTQFT.FRS.Realisation.InRegion
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Arc
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Level
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Straight

/-!
# Loops around fragments

Next to the circle of a zone the fragment is a straight ribbon.  Loops can be added to it when a
network with this fragment, in the slice off the zones, has the vectors of one in which, in any
thinner ring and across any other radius, a loop around the insertion in either sense is joined to
the ribbon.

## Main definitions

* `DefectTQFT.FRS.HasStraightExit P b r β`: the fragment in the ring is the radius of angle `β`.
* `DefectTQFT.FRS.IsLooped N K Z α σ r R`: `K` is `N` with a loop of sense `σ` in the ring.
* `DefectTQFT.FRS.HasLoops Z P`: loops can be added around all fragments.
-/

open CategoryTheory Set Metric
open RibbonGraphB (unitSquare)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- Between the radius `r` and that of the zone the fragment is one ribbon along the radius of
angle `β`. -/
structure HasStraightExit (P : Model D) (b : X.Bulk) (r β : ℝ) : Prop where
  pos : 0 < r
  lt : r < (P.zone b).radius
  trace_iff : ∀ ρ ∈ Ioo r (P.zone b).radius, ∀ a,
    (P.zone b).coord.symm (Net.polar (P.zone b).centre ρ a) ∈ P.ref.trace ↔ Net.dir a = Net.dir β
  coupon : ∀ c,
    Disjoint (P.ref.plaque c '' unitSquare) ((P.zone b).openRing r (P.zone b).radius)
  level : P.ref.IsLevelIn ((P.zone b).openRing r (P.zone b).radius)

/-- The network `K` differs from `N` inside the ring `r < ρ < R` of the disc only, where it meets
the radius of angle `α` once, on a circle running in the sense `σ`, and is connected without that
point; over open sets which are wider rings in the disc it is planar if `N` is. -/
structure IsLooped (D : Double X) (N K : Network X) (Z : Net.Disc X.carrier) (α σ r R : ℝ) :
    Prop where
  region : K.IsInRegion D
  agree : ∃ a b, r < a ∧ a < b ∧ b < R ∧
    Network.AgreeOn D.height K N (Z.coord.symm '' (closedBall Z.centre b \ ball Z.centre a))ᶜ
  planar : ∀ U, IsOpen U → ∀ ρ ≤ r, (∀ x ∈ Z.chart.source, dist (Z.coord x) Z.centre < R →
    (x ∈ U ↔ ρ < dist (Z.coord x) Z.centre)) → N.IsPlanarIn U → K.IsPlanarIn U
  crossing : ∃ d ∈ Ioo r R, (∀ ρ ∈ Ioo r R,
      Z.coord.symm (Net.polar Z.centre ρ α) ∈ K.trace ↔ ρ = d) ∧
    K.IsArcAt Z (Z.coord.symm (Net.polar Z.centre d α)) ∧
    K.Heads Z (Z.coord.symm (Net.polar Z.centre d α)) σ
  connected : IsPreconnected (K.trace ∩ Z.slitRegion α r R)

end

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k}
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- Around every fragment of the model a loop can be added: next to the circle of its zone the
fragment is a radius, and a network with this fragment, planar in a thinner ring and in the slice
off the zones, has the vectors of a looped one, across every other radius and in either sense. -/
def HasLoops (Z : RTTheory k θ d) (P : Model D) : Prop :=
  ∀ b, ∃ r β, HasStraightExit P b r β ∧ ∀ r' ∈ Ioo r (P.zone b).radius,
    ∀ N : Network X, N.IsInRegion D → Network.AgreeOn D.height N P.ref (P.zone b).openPart →
      N.IsPlanarIn ((P.zone b).openRing r' (P.zone b).radius) →
      (∀ z ∈ N.strandFigure D.height, 1 < P.depth z.1.1 → z.1.1 ∉ P.zones → z.1.2 = 0) →
      ∀ α, Net.dir α ≠ Net.dir β → ∀ σ ∈ ({1, -1} : Set ℝ),
        ∃ K, HaveEqualVectors Z.map Z.unit D N K ∧
          IsLooped D N K (P.zone b) α σ r' (P.zone b).radius

end DefectTQFT.FRS

end
