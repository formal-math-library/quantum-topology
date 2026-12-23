import Canon.Bridge.Proofs.Skein.Ribbon.Labels
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Skein.RibbonDrawing
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph.Isotopy
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.Det3

/-!
# A ribbon graph as the picture of a graph given by curves and squares

The other part of the library gives a closed ribbon graph by framed curves and squares, the framing lying in
the band. A ribbon graph `RibbonGraphB.InManifold` records a normal of the band. The second is a
picture of the first when it has the same points, directions, colours and coupons and its normals
`n` are those for which direction, band vector and `n` are a positive frame.

## Main definitions

* `RibbonSkein.OtherBridge.frame3`: three tangent vectors as a family.
* `RibbonSkein.OtherBridge.IsPictureOf`.
-/

universe v u

open CategoryTheory MonoidalCategory Set Module
open scoped Manifold ContDiff

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour IsPositiveFrame)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- Three tangent vectors as a family over the index type of orientations. -/
def frame3 {x : M} (a b c : TangentSpace (𝓡 3) x) :
    Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) → TangentSpace (𝓡 3) x :=
  fun i => ![a, b, c] (Fin.cast finrank_euclideanSpace_fin i)

/-- The ribbon graph `T'` is a picture of the closed graph `T`: the same points, strands with
the same directions and colours and with normals that complete direction and band vector to
positive frames, and the same coupons with the same colours up to parametrisation. -/
structure IsPictureOf (T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M)
    (T' : RibbonGraphB.InManifold V o) : Prop where
  carrier_eq : T'.carrier = T.1.image
  coupons_eq : T'.coupons = {w | ∃ c, w.2 = labelArrow (T.1.label c) ∧
    RibbonGraphB.IsSameCoupon (fun q : RibbonGraphB.unitSquare => T.1.coupon c q) w.1}
  exists_strand : ∀ z ∈ T'.strands, ∃ e, ∃ t ∈ T.1.domain e, ∃ r : ℝ, 0 < r ∧
    z.1 = T.1.curve e t ∧ (z.2.1 : EuclideanSpace ℝ (Fin 3)) = r • T.1.velocity e t ∧
      z.2.2.2 = T.1.strandColour e ∧
      IsPositiveFrame (o.toFun z.1) (frame3 (x := z.1) z.2.1 (T.1.band e t).2 z.2.2.1)
  strand_mem : ∀ e, ∀ t ∈ T.1.domain e, ∀ r : ℝ, 0 < r → ∃ n : EuclideanSpace ℝ (Fin 3),
    (⟨T.1.curve e t, r • T.1.velocity e t, n, T.1.strandColour e⟩ :
      Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ T'.strands

end RibbonSkein.OtherBridge
