import Canon.Export.CGP.IsotopyOff
import Canon.Export.CGP.TwistWall
import Canon.QuantumGroup.UnrolledTensor

/-!
# A straight bundle near the twist wall

Statement that a ribbon graph off the twist wall is moved off the wall to a straight framed bundle
inside it, compatibly with full twists and with loops on the horizontal unit circle.
-/

open Set
open scoped Manifold ContDiff
open QuantumGroup UnrolledSl2

namespace Export

/-- **Unit bundle.** Let `R` be a ribbon graph in `ℝ³` coloured by weight modules and disjoint
from the twist wall, and `R'` its image under the `k`-fold full twist.  There are ends `s` and
graphs `T`, `T'` such that `T` is in the cylinder of radius 2 and heights `|z| ≤ 2` a straight
bundle with ends `s` framed by `e₁`, so `± e₁`, `T'` is the twist image of `T` and `R'` is isotopic to
`T'`, `T` is the image of `R` under a map isotopic to the identity in the complement of the
wall, and for every coloured framed link on the horizontal unit circle the
unions with `R` and with `T` exist and are isotopic.

Catalogue: qt-thm-w-export-exists-unit-bundle
Convention: framing `± e₁` is one normal `e₁` for all strands, the flat bundle in lanes on the second axis; the cylinder has heights `|z| ≤ 2`; isotopic to the identity in the complement of the wall is with compact support there; disjointness of link and graphs follows, the circle lying in the wall. -/
theorem exists_unit_bundle {r : ℕ} [NeZero r]
    (R R' : RibbonGraphB.InManifold (WeightModuleB r) (Manifold.Orientation.euclidean 3))
    (hR : Disjoint R.support twistWall) (k : ℤ) (hR' : IsImageUnder (wallTwist k) R R') :
    ∃ (s : List (WeightModuleB r × Bool))
      (T T' : RibbonGraphB.InManifold (WeightModuleB r) (Manifold.Orientation.euclidean 3)),
      IsStraightBundle T s {p | p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 2} 1 (-2) 2 ∧
      IsImageUnder (wallTwist k) T T' ∧
      RibbonSkein.EmbeddedRibbonGraph.Isotopic R' T' ∧
      (∃ h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        IsIsotopicToIdOff (𝓡 3) twistWall h ∧ IsImageUnder h R T) ∧
      ∀ (m : ℕ) (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m),
        (∀ i t, L.toFun i t 0 ^ 2 + L.toFun i t 1 ^ 2 = 1 ∧ L.toFun i t 2 = 0) →
        ∀ c : Fin m → WeightModuleB r,
          (∃ A, IsUnionWithLink R L c A) ∧ (∃ B, IsUnionWithLink T L c B) ∧
            ∀ A B, IsUnionWithLink R L c A → IsUnionWithLink T L c B →
              RibbonSkein.EmbeddedRibbonGraph.Isotopic A B := sorry

end Export
