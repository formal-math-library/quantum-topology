/-
Walker's invariant of oriented rational homology 3-spheres, through its surgery formula.
-/
import Canon.Alexander.Multivariable
import Canon.Bordism.Basic
import Canon.Casson.Basic
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Manifold3.OrientedSurgery
import Canon.Manifold3.RationalHomologySphere
import Canon.NumberTheory.ArithmeticFunction.DedekindSum

/-!
# Walker's invariant

Walker extended Casson's invariant to a rational number attached to every oriented rational
homology 3-sphere.  He showed that it is the only such assignment that vanishes on the 3-sphere
and obeys his surgery formula, which compares two surgeries on one knot.  This file records these
properties as a predicate, in the way of `Casson.IsCassonInvariant`.

Let `K` be a knot with a tube `T`, with meridian `μ` and parallel `λ`, and write a class
`p μ + q λ` of the boundary torus as `(p, q)`, so that the intersection number is
`⟨(p, q), (r, s)⟩ = p s - q r`.  The rational longitude is `ℓ = δ y`, where `y` is a primitive
class that has finite order `δ` in the homology of the exterior.  With `x` such that
`⟨x, y⟩ = 1`, two slopes `a` and `b` give invariants that differ by

`τ(a, b; ℓ) + ⟨a, b⟩ / (⟨a, ℓ⟩ ⟨b, ℓ⟩) · Γ(K)`, where
`τ = -s(⟨x, a⟩, ⟨y, a⟩) + s(⟨x, b⟩, ⟨y, b⟩) + (δ² - 1) / 12 · ⟨a, b⟩ / (⟨a, ℓ⟩ ⟨b, ℓ⟩)`,

`s` is the Dedekind sum and `Γ(K) = Δ''(1)` for the Alexander polynomial of the exterior with
`Δ(t⁻¹) = Δ(t)` and `Δ(1) = 1`.  It is enough to state it for `a = μ`.

## Main definitions

* `Casson.IsWalkerInvariant lam`: the function `lam` is Walker's invariant, with `λ_W = 2 λ_C`
  on integral homology spheres.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Casson

namespace IsWalkerInvariant

/-- The intersection number `p s - q r` of the classes `(p, q)` and `(r, s)` of a torus, written
in the basis meridian, parallel. -/
def bracket (a b : ℤ × ℤ) : ℤ :=
  a.1 * b.2 - a.2 * b.1

/-- The Dedekind sum `s(h, k)` for a non-zero integer `k` of either sign:
`s(h, k) = sign k · s(h, |k|)`. -/
def signedDedekindSum (h k : ℤ) : ℚ :=
  (k.sign : ℚ) * dedekindSum h k.natAbs

/-- The class `p μ + q λ` in the first homology of the complement of a knot, taken as the
abelianised fundamental group. -/
def torusClass {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)
    (a : ℤ × ℤ) : Additive (Abelianization (FundamentalGroup K.complement (T.basePoint 0))) :=
  Additive.ofMul (Abelianization.of (T.meridianClass 0 ^ a.1 * T.parallelClass 0 ^ a.2))

/-- The classes `x`, `y` of the boundary torus and the number `δ` give the rational longitude
`δ y`: the intersection number `⟨x, y⟩` is `1`, so `y` is primitive, and the image `c y` of `y`
has finite order `δ`. -/
def IsLongitude {A : Type*} [AddMonoid A] (c : ℤ × ℤ → A) (x y : ℤ × ℤ) (δ : ℕ) : Prop :=
  bracket x y = 1 ∧ 0 < δ ∧ addOrderOf (c y) = δ

/-- The rational numbers `lam` of the rational homology spheres are, on the integral homology
spheres, twice the integers `lamC`. -/
def ExtendsCasson
    (lam : ∀ M : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier → ℚ)
    (lamC : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
        Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ) : Prop :=
  ∀ (M : BordismB.ClosedOrientedManifold 3) (hM)
    (h : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier),
    lam M hM = 2 * (lamC M.carrier M.orientation h : ℚ)

/-- The number `Γ` read from a Laurent polynomial `Δ = ∑ c_a t^a` with `Δ(1) ≠ 0`: the quantity
`∑ c_a a² / Δ(1) - (∑ c_a a / Δ(1))²`.  It does not change when `Δ` is multiplied by a non-zero
number or by a power of `t`, and it is `Δ''(1)` when `Δ` is symmetric with `Δ(1) = 1`. -/
def gamma (Δ : AddMonoidAlgebra ℤ ℤ) : ℚ :=
  (Δ.coeff.sum fun a c => (c : ℚ) * (a : ℚ) ^ 2) / (Δ.coeff.sum fun _ c => (c : ℚ)) -
    ((Δ.coeff.sum fun a c => (c : ℚ) * (a : ℚ)) / (Δ.coeff.sum fun _ c => (c : ℚ))) ^ 2

/-- The right-hand side `τ(μ, b; ℓ) + ⟨μ, b⟩ / (⟨μ, ℓ⟩ ⟨b, ℓ⟩) · Γ` of the surgery formula, for
the slope `b`, the primitive class `y` of finite order `δ`, an `x` with `⟨x, y⟩ = 1`, and the
number `Γ`. -/
def surgeryJump (x y b : ℤ × ℤ) (δ : ℕ) (Γ : ℚ) : ℚ :=
  -signedDedekindSum (bracket x (1, 0)) (bracket y (1, 0)) +
      signedDedekindSum (bracket x b) (bracket y b) +
    ((((δ : ℚ) ^ 2 - 1) / 12) + Γ) *
      ((bracket (1, 0) b : ℚ) /
        (((δ : ℚ) * bracket (1, 0) y) * ((δ : ℚ) * bracket b y)))

end IsWalkerInvariant

open IsWalkerInvariant in
/-- The function `lam`, which assigns a rational number to every oriented rational homology
3-sphere, is **Walker's invariant** `λ_W`, the extension of the Casson invariant normalised by
`λ_W = 2 λ_C` on integral homology spheres.  This means four things.

* It is an invariant of oriented manifolds up to orientation-preserving diffeomorphism.
* It vanishes on the unit sphere of `ℝ⁴`, with either orientation.
* It satisfies Walker's surgery formula.  Let `K` be a knot in a rational homology sphere `M`,
  with tube `T`, and let the rational homology sphere `N` be obtained by surgery on `K` with
  slope `b = p μ + q λ`.  Let `y` be a primitive class of the boundary torus whose image in the
  first homology of the complement has finite order `δ ≥ 1`, let `⟨x, y⟩ = 1`, let `φ` be a
  homomorphism of the group of the knot onto `ℤ` and `Δ` an order of the Alexander module
  `Alexander.Module φ` of `φ`.
  Then `lam N - lam M = τ(μ, b; δ y) + ⟨μ, b⟩ / (⟨μ, δ y⟩ ⟨b, δ y⟩) · Γ(Δ)`.
* On an integral homology sphere it is twice every Casson invariant.

Walker defines his invariant otherwise, by a count of the representations of a Heegaard surface in
`SU(2)` (`ComparisonTheorems.Walker.IsCorrectedCount`).  The two definitions agree: the function given by
the counts has these four properties, and it is the only one
(`ComparisonTheorems.Walker.exists_isCorrectedCount_isWalkerInvariant_proved`).

See more: standard textbooks
See more: ohtsuki-problems-invariants p.142
See more: standard textbooks
Convention: Walker (1992), by the surgery formula that characterises his invariant, with `⟨(p,q),(r,s)⟩ = ps - qr` in the basis meridian, parallel of an orientation preserving tube, stated for the pair of slopes meridian and `b`; existence and uniqueness are his theorems and are not asserted. -/
def IsWalkerInvariant
    (lam : ∀ M : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier → ℚ) : Prop :=
  (∀ (M N : BordismB.ClosedOrientedManifold 3) (hM hN),
      M.orientation.Diffeomorphic N.orientation → lam M hM = lam N hN) ∧
    (∀ (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (h),
      lam { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, orientation := o } h = 0) ∧
    (∀ (M N : BordismB.ClosedOrientedManifold 3) (hM hN)
      (K : Knot.Link (𝓡 3) M.carrier 1) (T : Knot.Tube K) (b : ℤ × ℤ) (x y : ℤ × ℤ) (δ : ℕ)
      (φ : FundamentalGroup K.complement (T.basePoint 0) →* Multiplicative ℤ)
      (hφ : Function.Surjective φ) (Δ : AddMonoidAlgebra ℤ ℤ),
      Manifold3.IsOrientedDehnSurgery M.orientation T (fun _ => b.1) (fun _ => b.2)
          N.orientation →
      IsLongitude (torusClass T) x y δ →
      Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (Alexander.Module φ hφ) Δ →
      lam N hN - lam M hM = surgeryJump x y b δ (gamma Δ)) ∧
    ∀ (lamC : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
        Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ),
      IsCassonInvariant lamC → ExtendsCasson lam lamC

end Casson
