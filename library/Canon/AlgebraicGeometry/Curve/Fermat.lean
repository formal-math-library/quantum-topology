import Canon.AlgebraicGeometry.Curve.Plane
import Canon.AlgebraicGeometry.Curve.Basic

universe u

open MvPolynomial CategoryTheory AlgebraicGeometry

namespace AffinePlaneCurve

/-- The affine plane curve over `ℚ` cut out by a nonzero polynomial `F(X, Y)` with integer
coefficients, read in `ℚ[X, Y]`. Applied to Milne's modular polynomial `F_N`, it is the curve `C` of
`F_N(X, Y) = 0` over `ℚ`.
Original citation: Milne, Modular Functions and Modular Forms, p. 95.
See more: Sutherland, 18.783 Elliptic Curves (Fall 2023), Lecture 19; Sutherland, 18.783 Elliptic
Curves, Lecture 20 (2023).
Catalogue: nt-con-the-affine-curve-fn-x-y-0-over-q. -/
noncomputable def ofInt (F : MvPolynomial (Fin 2) ℤ) (hF : F ≠ 0) : AffinePlaneCurve ℚ where
  eqn := F.map (Int.castRingHom ℚ)
  eqn_ne_zero := by
    rw [Ne, ← map_zero (MvPolynomial.map (σ := Fin 2) (Int.castRingHom ℚ))]
    exact fun h ↦ hF (map_injective _ Int.cast_injective h)

variable {k : Type u} [Field k] (C : AffinePlaneCurve k)

/-- The nonsingular locus `C^ns` of `C : f(X, Y) = 0`. It is the open subset of
`Spec k[X, Y]/(f)` where `∂f/∂X` or `∂f/∂Y` does not vanish, which is the complement of the primes
containing `(∂f/∂X, ∂f/∂Y) mod f`. Its closed points are the points of `C` that are not singular.
With the open immersion `ι` and the structure map to `Spec k`, the open subscheme
`↑C.nonsingularLocus` is the curve `C^ns` over `k`.
Original citation: Milne, Modular Functions and Modular Forms, p. 95.
See more: Poonen, Lectures on rational points on curves (2006), Example 1.7.4 and §2.1.2 with Remark
2.1.3; Sutherland, 18.783 Elliptic Curves, Lecture 1 (2023), Definition 1.5; Hoskins, Moduli
problems and geometric invariant theory, Definition 7.4.
Catalogue: nt-con-the-affine-curve-fn-x-y-0-over-q. -/
noncomputable def nonsingularLocus : (Spec (.of C.coordinateRing)).Opens :=
  PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (pderiv 0 C.eqn)) ⊔
    PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (pderiv 1 C.eqn))

/-- A complete regular model `(C̄, x, y)` of `C : f(X, Y) = 0`. It consists of a complete curve
`C̄ → Spec k` whose local rings are regular, and rational functions `x, y ∈ k(C̄)` such that
`f(x, y) = 0` and `k(C̄) = k(x, y)`. `x` and `y` are the coordinate functions, read on `C̄`. The
`k`-algebra structure on `k(C̄)` comes from the structure morphism. Integrality is recorded
because `k(C̄)` must be a field. A curve is already integral, so this adds no condition.
Original citation: Milne, Modular Functions and Modular Forms, p. 95.
See more: Sutherland, 18.783 Elliptic Curves (Fall 2023), Lecture 19; Sutherland, 18.783 Elliptic
Curves, Lecture 20 (2023).
Catalogue: nt-con-the-complete-regular-curve-c-with-coordinate-functions-x-y. -/
structure CompleteRegularModel where
  /-- The underlying scheme `C̄`. -/
  X : Scheme.{u}
  /-- The structure morphism `C̄ → Spec k`. -/
  toSpec : X ⟶ Spec (.of k)
  /-- `C̄` is a complete algebraic curve over `k`. -/
  isCompleteCurve : IsCompleteCurve toSpec
  /-- `C̄` is regular: every local ring is a regular local ring. -/
  isRegularVariety : IsRegularVariety toSpec
  /-- `C̄` is integral. -/
  [isIntegral : IsIntegral X]
  /-- The coordinate function `x`. -/
  x : X.functionField
  /-- The coordinate function `y`. -/
  y : X.functionField
  /-- `f(x, y) = 0` in `k(C̄)`. -/
  aeval_eq_zero :
    letI : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
    letI : Algebra k X.functionField :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ toSpec.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
    aeval ![x, y] C.eqn = 0
  /-- `k(C̄) = k(x, y)`. -/
  adjoin_eq_top :
    letI : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
    letI : Algebra k X.functionField :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ toSpec.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
    IntermediateField.adjoin k {x, y} = ⊤

attribute [instance] CompleteRegularModel.isIntegral

end AffinePlaneCurve
