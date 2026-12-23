/-
Statement: a tame knot in the 3-sphere is determined by its group and peripheral system.
-/
import Canon.Knot.Peripheral
import Canon.Knot.SolidTorusOrientation
import Canon.Knot.OrientedAmbient
import Canon.Knot.Tame

/-!
# Knots are determined by their group and peripheral system

The statement of Waldhausen's theorem for knots in the oriented `3`-sphere, in the form with a
meridian and a longitude taken up to one simultaneous conjugation.
-/

namespace Knot

/-- **Waldhausen's theorem for knots.**  Let `K` and `K'` be tame knots in the `3`-sphere, with
orientation-preserving tubes `ν` and `ν'` and base points on the boundary tori of the tubes, and
let `μ, λ` and `μ', λ'` be the meridians and longitudes that the tubes define in the knot groups.
Then the oriented knots `K` and `K'` (oriented through the circle factor of their tubes) are
ambient isotopic if and only if some isomorphism of the knot groups carries `(μ, λ)` to a
simultaneous conjugate of `(μ', λ')`.  In particular an isomorphism carrying `μ` to `μ'` and `λ`
to `λ'` forces the oriented knots to be ambient isotopic.

Catalogue: qt-thm-knots-are-determined-by-group-and-peripheral-system
First proved or stated (we believe): Waldhausen (1968), On irreducible 3-manifolds which are sufficiently large; Papakyriakopoulos (1957), On Dehn's lemma and the asphericity of knots. -/
theorem orientedAmbientIsotopic_iff_exists_mulEquiv_peripheral
    (K K' : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hK : IsTame K)
    (hK' : IsTame K')
    (ν ν' : Circle × Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hν : IsTube K ν) (hν' : IsTube K' ν') (hor : PreservesOrientation ν)
    (hor' : PreservesOrientation ν') (p p' : Circle × Circle) :
    (OrientedAmbientIsotopic (fun z => ν (z, 0)) (fun z => ν' (z, 0)) ↔
      ∃ (φ : FundamentalGroup ↥Kᶜ (hν.boundaryTorus p) ≃*
          FundamentalGroup ↥K'ᶜ (hν'.boundaryTorus p'))
        (g : FundamentalGroup ↥K'ᶜ (hν'.boundaryTorus p')),
        φ (hν.meridian p) = g * hν'.meridian p' * g⁻¹ ∧
          φ (hν.longitude p) = g * hν'.longitude p' * g⁻¹) ∧
    ∀ φ : FundamentalGroup ↥Kᶜ (hν.boundaryTorus p) ≃*
        FundamentalGroup ↥K'ᶜ (hν'.boundaryTorus p'),
      φ (hν.meridian p) = hν'.meridian p' →
        φ (hν.longitude p) = hν'.longitude p' →
          OrientedAmbientIsotopic (fun z => ν (z, 0)) (fun z => ν' (z, 0)) :=
  sorry

end Knot
