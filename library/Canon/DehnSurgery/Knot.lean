/-
Surgery on a knot with a coefficient referred to the preferred longitude: the `1/m` surgeries on
a knot, and the Dehn fillings of the exterior of a knot of the 3-sphere.
-/
import Canon.Manifold3.OrientedSurgery
import Canon.Knot.Framing
import Canon.Manifold.Orientation.Sphere

/-!
# Surgery on a knot along its preferred longitude

Let `K` be a knot in an oriented 3-manifold and let `T` be a tubular neighbourhood of `K`.  If
`T` is zero-framed, its parallel is the preferred longitude `λ` of `K`, the longitude which is
null-homologous in the complement of `K`; if `T` preserves the orientation, its meridian `μ` has
linking number `+1` with `K`.  A coefficient `p/q` then stands for the slope `±(p μ + q λ)`.

## Main definitions

* `DehnSurgery.IsReciprocalSurgery oY T m oM`: the oriented manifold `(M, oM)` is the `1/m`
  surgery on `(Y, oY)` along the knot of the tube `T`.
* `DehnSurgery.IsKnotFilling T p q N`: the manifold `N` is the Dehn filling `E_K(p/q)` of the
  exterior of a knot `K` of the 3-sphere, the exterior being the complement of the tube `T`.

Both are relations, stated through `Manifold3.IsOrientedDehnSurgery`.
-/

open scoped Manifold ContDiff

namespace DehnSurgery

/-- `IsReciprocalSurgery oY T m oM` says that the oriented manifold `(M, oM)` is the
**`1/m` surgery** `Y_{K;1/m}` on the oriented 3-manifold `(Y, oY)` along the knot `K`, whose
tubular neighbourhood is the tube `T`: the manifold obtained by deleting the tubular
neighbourhood of `K` and gluing a solid torus to the exterior so that the meridian of the solid
torus goes to a curve of slope `1/m`, of class `±(μ + m λ)`, with the orientation that extends
the orientation of the exterior.  Here `μ` is the meridian of `K` with linking number `+1` with
`K` and `λ` is the preferred longitude, null-homologous in the complement of `K` and parallel to
`K`.

In full: the tube `T` is zero-framed, so that its parallel is `λ`, and `(M, oM)` is obtained from
`(Y, oY)` by oriented Dehn surgery along `T` with the coefficient `1/m`; this includes that `T`
preserves the orientation, so that its meridian is `μ`.  For `m = 0` the surgery gives `(Y, oY)`
back.

See more: habiro-unified-wrt p.59
See more: meilhan-borromean-casson p.2; habiro-unified-wrt p.59 ; meilhan-borromean-casson p.2
Convention: the tubular neighbourhood which is deleted is given, as the tube `T`, and the surgery is a relation between oriented manifolds, which determines `(M, oM)` up to orientation-preserving diffeomorphism; the ambient manifold is any oriented 3-manifold, the source's case being an integral homology sphere, where every knot has a preferred longitude; manifolds are smooth. -/
def IsReciprocalSurgery {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
    [IsManifold I' ∞ M] (oY : Manifold.Orientation (𝓡 3) Y) {K : Knot.Link (𝓡 3) Y 1}
    (T : Knot.Tube K) (m : ℤ) (oM : Manifold.Orientation I' M) : Prop :=
  T.IsZeroFramed ∧ Manifold3.IsOrientedDehnSurgery oY T (fun _ => 1) (fun _ => m) oM

/-- `IsKnotFilling T p q N` says that the 3-manifold `N` is the **Dehn filling** `E_K(p/q)` of
the exterior `E_K` of the knot `K` of the 3-sphere, where `E_K` is the complement of the tubular
neighbourhood `T` of `K`: the closed manifold obtained by gluing a solid torus to `E_K` so that
the meridian of the solid torus goes to a curve of slope `p/q` on the boundary torus, a curve of
class `±(p μ + q λ)`.  Here `λ` is the longitude of `K`, parallel to `K` and null-homologous in
the exterior, and `μ` is the meridian of `K` with linking number `+1` with `K`.

In full: the tube `T` is zero-framed, so that its parallel is `λ`, and for some orientation of
`N` the manifold `N` is obtained from the 3-sphere with its standard orientation by oriented Dehn
surgery along `T` with the coefficient `p/q`; this includes that `T` preserves the orientation,
so that its meridian is `μ`.  The relation can hold only for coprime `p` and `q`, and the slope
`1/0` gives the 3-sphere.

See more: detcherry-kalfagianni-sikora-small-manifolds p.3
See more: murakami-intro-volume-conjecture p.35; detcherry-kalfagianni-sikora-small-manifolds p.3 ; murakami-intro-volume-conjecture p.35
Convention: the tubular neighbourhood of the knot is given, as the tube `T`, and the filling is a relation, which determines `N` up to diffeomorphism; the 3-sphere is the unit sphere of `ℝ⁴` with its standard orientation; manifolds are smooth, and the solid torus is glued along an open collar of the boundary torus, as in `Manifold3.IsOrientedDehnSurgery`. -/
def IsKnotFilling {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Knot.Tube K) (p q : ℤ) (N : Type*) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] : Prop :=
  T.IsZeroFramed ∧ ∃ oN : Manifold.Orientation (𝓡 3) N,
    Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q) oN

end DehnSurgery
