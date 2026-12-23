/-
Casson's surgery formula for integer-valued maps on the set of oriented integral homology
3-spheres.
-/
import Canon.Casson.Basic
import Canon.Manifold3.FiniteType

/-!
# Casson's surgery formula

Let `ZHS` be the set of oriented integral homology 3-spheres, two of them being the same element
when an orientation-preserving diffeomorphism carries one to the other
(`Manifold3.HomologySphereClass`).  A map from `ZHS` to the integers obeys Casson's surgery
formula when it vanishes at the 3-sphere and its values on the surgeries with slopes `1/(n + 1)`
and `1/n` along a knot differ by half of the second derivative at `1` of the normalised
Alexander polynomial of the knot.

## Main definition

* `Casson.ObeysSurgeryFormula lam`: the map `lam : Manifold3.HomologySphereClass → ℤ` obeys
  Casson's surgery formula.

The two integer relations of the formula are those of `Casson.IsCassonInvariant`, which states
the same properties for functions of manifolds in place of maps of classes:
`Casson.IsCassonInvariant.IsConsecutive` for the two slopes and
`Casson.IsCassonInvariant.IsSurgeryJump` for the difference of the two values.
-/

open scoped Manifold ContDiff LaurentPolynomial

namespace Casson

/-- The map `lam`, from the set of oriented integral homology 3-spheres up to
orientation-preserving diffeomorphism to the integers, **obeys Casson's surgery formula**.  This
means two things.

* `lam` takes the value `0` at the class of the 3-sphere, the unit sphere of `ℝ⁴` with an
  orientation.
* Let `K` be a knot in an oriented integral homology sphere `M`, and `T` a tubular neighbourhood
  of `K` that is zero-framed, so that its parallel is the longitude of `K` that bounds in the
  complement, and that preserves orientation, so that meridian and longitude have intersection
  number one for the orientation of `M` and the slope `1/n` is `μ + n ℓ`, not `μ - n ℓ`.
  Let `N` and `N'` be oriented integral homology spheres obtained from `M` by oriented Dehn
  surgery in `T` with the slopes `1/m` and `1/n`, for consecutive integers `m = n + 1`: the
  meridian of the new solid torus is glued to the meridian plus `m` times, respectively `n`
  times, the longitude.  Let `Δ` be the Alexander polynomial of `K` normalised by
  `Δ(T⁻¹) = Δ(T)` and `Δ(1) = 1`.  Then `2 * (lam [N] - lam [N'])` is the second derivative of
  `Δ` at `1`.

See more: meilhan-borromean-casson p.2
Convention: the 3-sphere is the unit sphere of `ℝ⁴` with either orientation, which have the same class since a reflection exchanges them; the formula is multiplied by `2` to avoid the fraction; surgery is a relation between oriented manifolds, so the formula is asked of every pair of homology spheres obtained by the two surgeries. -/
def ObeysSurgeryFormula (lam : Manifold3.HomologySphereClass → ℤ) : Prop :=
  (∀ (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (h : Manifold3.IsIntegralHomologySphere (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      lam (Manifold3.HomologySphereClass.mk
        { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, orientation := o } h) = 0) ∧
    ∀ (M : BordismB.ClosedOrientedManifold 3)
      (_hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier)
      (K : Knot.Link (𝓡 3) M.carrier 1) (T : Knot.Tube K) (m n : ℤ)
      (N : BordismB.ClosedOrientedManifold 3)
      (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier)
      (N' : BordismB.ClosedOrientedManifold 3)
      (hN' : Manifold3.IsIntegralHomologySphere (𝓡 3) N'.carrier) (Δ : ℤ[T;T⁻¹]),
      T.IsZeroFramed → T.PreservesOrientation M.orientation →
      IsCassonInvariant.IsConsecutive m n →
      Manifold3.IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => m) N.orientation →
      Manifold3.IsOrientedDehnSurgery M.orientation T (fun _ => 1) (fun _ => n) N'.orientation →
      Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
      IsCassonInvariant.IsSurgeryJump Δ (lam (Manifold3.HomologySphereClass.mk N hN))
        (lam (Manifold3.HomologySphereClass.mk N' hN'))

end Casson
