import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.SurgeryMap

/-!
# Rational surgery on a knot of the 3-sphere

The coefficient `p / r` of a surgery on a knot of the 3-sphere is read from the Seifert framing.
Here it is given with the map from the 3-sphere to the surgered manifold, through which spinᶜ
structures of that manifold are presented.

## Main definitions

* `GukovManolescu.IsKnotSurgery K p r o ψ`: the map `ψ` exhibits `(M, o)` as `S³_{p/r}(K)`.
-/

open scoped Manifold ContDiff

namespace GukovManolescu

/-- The map `ψ` exhibits the oriented manifold `(M, o)` as the **surgery `S³_{p/r}(K)`** on the knot
`K`: along some tube of `K` whose parallel has linking number `k` with `K`, it is a surgery map with
`p - r k` meridians and `r` parallels, that is `p` meridians and `r` Seifert longitudes. These are
the surgery maps with `p` meridians and `r` parallels along the tubes of `K` whose parallel is a
Seifert longitude (`SharedLemmasB.isKnotSurgery_iff_exists_isZeroFramed`). Such a map exists exactly
when `(M, o)` comes by surgery with the coefficient `p / r` along a tube of `K` with framing zero
(`SharedLemmasB.exists_isKnotSurgery_iff`).

See more: gukov-manolescu-two-variable-series p.32; gukov-manolescu-two-variable-series p.7
Convention: the meridian of the new solid torus is `p μ + r λ` with `λ` the Seifert longitude and `μ` the meridian of linking number `1`; `S³` is the unit sphere of `ℝ⁴` with its boundary orientation. -/
def IsKnotSurgery (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (p r : ℤ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
    (ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) : Prop :=
  ∃ U : Knot.Tube K, Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) U
    (fun _ => p - r * (U.corePair 0).sphereLinkingNumber 0 1) (fun _ => r) o ψ

end GukovManolescu
