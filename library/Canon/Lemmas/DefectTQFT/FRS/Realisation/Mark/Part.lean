/-
Networks in an annulus around a bulk insertion and cuts across it.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.InteriorContent

/-!
# Parts in annuli

Around a bulk insertion a network is changed in an annulus of a disc.  A cut is a curve from the
inner to the outer circle which is a graph over the radii.

## Main definitions

* `DefectTQFT.Net.Disc.cut`: cuts.
* `DefectTQFT.FRS.IsAnnulusPart`: networks that are planar and connected in the annulus and enter
  it in one point.
* `DefectTQFT.FRS.CrossesOnceAtMost`: networks crossing a cut once at most.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT

namespace Net

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The curve `ρ ↦ polar ρ (t ρ)` of the disc between the circles of radius `r` and `W.radius`. -/
def Disc.cut (W : Disc X) (r : ℝ) (t : ℝ → ℝ) : Set X :=
  (fun ρ => W.coord.symm (polar W.centre ρ (t ρ))) '' Icc r W.radius

end Net

namespace FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The network is planar and connected in the annulus `r₀ ≤ ρ ≤ r₁` of the disc and enters it
in one point. -/
structure IsAnnulusPart (N : Network X) (W : Net.Disc X.carrier) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr : r₀ ≤ W.radius) : Prop where
  ends : ∀ b, (N.strand b.1 (RibbonGraphB.level b.2)).1 ∈
    W.carrier \ (W.shrink r₀ hr₀ hr).openPart → ∃ c top, b ∈ N.graph.legs c top
  planar : N.IsPlanarIn (W.carrier \ (W.shrink r₀ hr₀ hr).openPart)
  coupon : ∀ c, N.plaque c '' RibbonGraphB.unitSquare ⊆ W.openPart \ (W.shrink r₀ hr₀ hr).carrier ∨
    Disjoint (N.plaque c '' RibbonGraphB.unitSquare)
      (W.carrier \ (W.shrink r₀ hr₀ hr).openPart)
  cuts : Net.CutsCleanly ∅ N.trace W
  cuts_inner : Net.CutsCleanly ∅ N.trace (W.shrink r₀ hr₀ hr)
  exit : (N.trace ∩ (W.shrink r₀ hr₀ hr).rim).Subsingleton
  connected : IsPreconnected (N.trace ∩ (W.carrier \ (W.shrink r₀ hr₀ hr).openPart))

/-- In the annulus the network meets the cut once at most, in an arc of a concentric circle, and
stays connected when cut open there. -/
structure CrossesOnceAtMost (N : Network X) (W : Net.Disc X.carrier) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr : r₀ ≤ W.radius) (t : ℝ → ℝ) : Prop where
  subsingleton : (N.trace ∩ W.cut r₀ t).Subsingleton
  coupon : ∀ c, Disjoint (N.plaque c '' RibbonGraphB.unitSquare) (W.cut r₀ t)
  arc : ∀ x ∈ N.trace ∩ W.cut r₀ t, ∀ᶠ y in 𝓝 x, y ∈ N.trace ↔
    dist (W.coord y) W.centre = dist (W.coord x) W.centre
  connected : IsPreconnected
    ((N.trace ∩ (W.carrier \ (W.shrink r₀ hr₀ hr).openPart)) \ W.cut r₀ t)

end FRS

end DefectTQFT

end
