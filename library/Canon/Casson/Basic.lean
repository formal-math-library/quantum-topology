/-
The Casson invariant of oriented integral homology 3-spheres, through its characterising
properties.
-/
import Canon.Knot.Framing
import Canon.Knot.Complement
import Canon.Manifold3.OrientedSurgery
import Canon.Manifold3.HomologySphere
import Canon.Alexander.NormalizedPolynomial
import Canon.Algebra.LaurentDerivative
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The Casson invariant

The Casson invariant is an integer attached to every oriented integral homology 3-sphere.  It is
singled out among all such assignments by its value on the 3-sphere and by a formula for its
change under Dehn surgery along a knot.  This file records these properties as a predicate on
integer-valued functions of oriented integral homology spheres.

An oriented integral homology sphere is given here by a Hausdorff space `M` with a smooth atlas
modelled on `ℝ³`, an orientation of `M`, and the fact `Manifold3.IsIntegralHomologySphere (𝓡 3) M`.

## Main definitions

* `Casson.IsCassonInvariant lam`: the function `lam` is invariant under orientation-preserving
  diffeomorphisms, vanishes on the 3-sphere, and satisfies Casson's surgery formula.

The arithmetic of the surgery formula is kept in two relations between integers,
`Casson.IsCassonInvariant.IsConsecutive` for the two surgery coefficients and
`Casson.IsCassonInvariant.IsSurgeryJump` for the difference of the two values.
-/

open scoped Manifold ContDiff LaurentPolynomial

namespace Casson

namespace IsCassonInvariant

/-- The integers `m` and `n` are consecutive, `m` being the larger one: in the surgery formula
`1/m` is the coefficient of the surgery whose value comes first and `1/n` that of the surgery
whose value is subtracted. -/
def IsConsecutive (m n : ℤ) : Prop :=
  m = n + 1

/-- The jump in the surgery formula: the integers `a` and `b` differ by half of the second
derivative at `1` of the Laurent polynomial `Δ`, that is, `2 * (a - b) = Δ''(1)`.  In the surgery
formula `a` and `b` are the values of the invariant on the surgeries with the larger and with the
smaller of two consecutive coefficients, and `Δ` is the normalised Alexander polynomial of the
knot. -/
def IsSurgeryJump (Δ : ℤ[T;T⁻¹]) (a b : ℤ) : Prop :=
  2 * (a - b) =
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
      (LaurentPolynomial.derivative (LaurentPolynomial.derivative Δ))

end IsCassonInvariant

/-- The function `lam`, which assigns an integer to every oriented integral homology 3-sphere, is
a Casson invariant.  This means three things.

* It is an invariant: its values on two oriented integral homology spheres agree whenever there
  is an orientation-preserving diffeomorphism from one to the other.
* It vanishes on the unit sphere of `ℝ⁴`, whichever orientation the sphere is given.
* It satisfies the surgery formula.  Let `K` be a knot in an oriented integral homology sphere
  `M`, and `T` a zero-framed tubular neighbourhood of `K`, whose parallel is the longitude of `K`
  that bounds in the complement.  Let `N` and `N'` be oriented integral homology spheres obtained
  from `M` by oriented Dehn surgery in `T` with the coefficients `1/m` and `1/n`, for consecutive
  integers `m = n + 1`: the new meridian is glued to the meridian plus `m` times, respectively
  `n` times, the longitude, with signs fixed by the orientation.  Let `Δ` be the Alexander
  polynomial of `K` normalised by `Δ(T⁻¹) = Δ(T)` and `Δ(1) = 1`.  Then `2 * (lam N - lam N')` is
  the second derivative of `Δ` at `1`.

There is exactly one such function (`Casson.existsUnique_invariant_proved`), and its double is the
signed count of the conjugacy classes of irreducible `SU(2)`-representations of the fundamental
group, taken in a Heegaard splitting (`Casson.isCassonInvariant_iff_isSignedCount`).

See more: meilhan-borromean-casson p.2
Convention: a homology sphere is a smooth manifold charted on `ℝ³` with an orientation, taken up to orientation-preserving diffeomorphism; the surgery formula is multiplied by `2` to avoid the fraction; the 3-sphere is the unit sphere of `ℝ⁴` with either orientation, a reflection exchanging the two. -/
def IsCassonInvariant
    (lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
      Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ) : Prop :=
  (∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
      (N : Type) [TopologicalSpace N] [T2Space N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
      (o' : Manifold.Orientation (𝓡 3) N) (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N)
      (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N), o.Preserves o' f → lam M o hM = lam N o' hN) ∧
    (∀ (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (h : Manifold3.IsIntegralHomologySphere (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      lam (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o h = 0) ∧
    ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (_hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
      (K : Knot.Link (𝓡 3) M 1) (T : Knot.Tube K) (m n : ℤ)
      (N : Type) [TopologicalSpace N] [T2Space N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
      (oN : Manifold.Orientation (𝓡 3) N) (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N)
      (N' : Type) [TopologicalSpace N'] [T2Space N']
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
      (oN' : Manifold.Orientation (𝓡 3) N')
      (hN' : Manifold3.IsIntegralHomologySphere (𝓡 3) N') (Δ : ℤ[T;T⁻¹]),
      T.IsZeroFramed → IsCassonInvariant.IsConsecutive m n →
      Manifold3.IsOrientedDehnSurgery o T (fun _ => 1) (fun _ => m) oN →
      Manifold3.IsOrientedDehnSurgery o T (fun _ => 1) (fun _ => n) oN' →
      Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
      IsCassonInvariant.IsSurgeryJump Δ (lam N oN hN) (lam N' oN' hN')

end Casson
