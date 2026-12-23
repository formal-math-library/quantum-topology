/-
The theorems on the Århus integral: statements.
-/
import Canon.Aarhus.Integral
import Canon.Aarhus.LensPairing
import Canon.Aarhus.SurgeryPairing
import Canon.Jacobi.BaseChange
import Canon.Kirby.Moves
import Canon.Kontsevich.FramedLink
import Canon.Knot.Standard
import Canon.LMO.ZInvariant
import Canon.Manifold.OrientedHomeomorphic
import Canon.Manifold3.FiniteType
import Canon.Manifold3.OrientedSurgery
import Canon.Manifold3.RationalHomologySphere
import Canon.NumberTheory.ArithmeticFunction.DedekindSum

/-!
# The Århus integral: invariance, universality, the LMO invariant and rational surgery

* The Århus integral does not change under the Kirby moves and is an invariant of rational
  homology spheres.
* It is universal for the finite type invariants of integral homology spheres.
* It is the LMO invariant with the degree `n` part divided by the `n`-th power of the order of
  the first homology.
* Its value on a rational surgery along a knot is given by a pairing of the Kontsevich integral
  of the knot against wheels, and its values on lens spaces and on Seifert fibred spaces over
  the sphere are given by wheels.
-/

open scoped Manifold
open Metric

namespace Aarhus

open Jacobi

/-- **Kirby invariance of the Århus integral.**

Convention: `Ž` has one `ν` per strand and parallels of one `ν` for the closing strands, as in the source (else it depends on the string link); the complex Kontsevich integral stands for a rational associator's; string links are Morse, with L's framings; Kirby moves in S³, end matrices invertible. 

(0) Every framed link of `ℝ³` is the closure of a Morse string link. When surgery on a framed
link gives a rational homology sphere `M`, the absolute value of the determinant of its linking
matrix is the order of `H₁(M; ℤ)`, and is not zero.

(i) Let `T` be a Morse string link closing to a framed link `L` with invertible linking matrix
`Λ`. Then `σ Ž(T)` is Gaussian with matrix `Λ`, its formal Gaussian integral converges, which
means that for every `n` only finitely many of the terms of its perturbation contribute to the
degrees up to `n`, and the term of degree `0` of the integral is `1`. The same holds for the
straight strand with framing `1` or `-1` and the matrix `(1)` or `(-1)`.

(ii) The integral, normalised by the powers of those of the two framed unknots, does not depend
on the string link that closes to `L`. It is the same for framed links with invertible linking
matrices related by isotopies of framed links, which may renumber and reverse components, and
Kirby moves: handle slides and the insertion or removal of a split unknot with framing `±1`.
Every rational homology sphere therefore has exactly one value, the same for manifolds related
by an orientation-preserving homeomorphism, and it has rational coefficients.

Catalogue: qt-thm-w-kirby-invariance-of-the-arhus-integral
The closing arcs are planar, so a string link carries the framings of the components, and Kirby
equivalence is read on the images of the links with invertible matrices at both ends. With one `ν`
on every strand alone the integral would be no invariant:
`Checks.PrintedNormalisation.not_forall_isValue_eq`. Computed with a rational associator in place of
the complex Kontsevich integral, the value is the same: `Aarhus.isValue_iff_of_isSurgeryValue`.
First proved or stated (we believe): Bar-Natan, Garoufalidis, Rozansky, Thurston (1998), The Aarhus integral of rational homology 3-spheres II. -/
theorem integral_invariant :
    ((∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
        ∃ T : TangleB m 0, T.IsMorse ∧ T.ClosesTo L.toLink) ∧
      ∀ (M : BordismB.ClosedOrientedManifold 3),
        Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
        ∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
          Kirby.IsSurgery L.toSphere M.carrier M.orientation →
            (L.toSphere.toLink.linkingMatrix L.framing).det.natAbs =
                Manifold3.firstHomologyOrder M.carrier ∧
              (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0) ∧
    (∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (T : TangleB m 0),
      T.IsMorse → T.ClosesTo L.toLink →
        (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0 →
          IsGaussian ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℂ)) (symmetrizedIntegral T L.framing) ∧
          GaussianIntegralConverges ((L.toSphere.toLink.linkingMatrix L.framing).map
              (Int.cast : ℤ → ℂ)) (symmetrizedIntegral T L.framing) ∧
          GradedCompletion.component _ 0 (preIntegral T L) = 1) ∧
    (∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      IsGaussian (Matrix.of fun _ _ => (ε : ℂ) : Matrix (Fin 1) (Fin 1) ℂ)
          (symmetrizedIntegral straightStrand fun _ => ε) ∧
        GaussianIntegralConverges (Matrix.of fun _ _ => (ε : ℂ) : Matrix (Fin 1) (Fin 1) ℂ)
          (symmetrizedIntegral straightStrand fun _ => ε) ∧
        GradedCompletion.component _ 0 (unknotIntegral ε) = 1) ∧
    (∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
        (T T' : TangleB m 0),
      (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0 →
        T.IsMorse → T.ClosesTo L.toLink → T'.IsMorse → T'.ClosesTo L.toLink →
          integral T L = integral T' L) ∧
    (∀ (m m' : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
        (L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m')
        (T : TangleB m 0) (T' : TangleB m' 0),
      (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0 →
        (L'.toSphere.toLink.linkingMatrix L'.framing).det ≠ 0 →
          T.IsMorse → T.ClosesTo L.toLink → T'.IsMorse → T'.ClosesTo L'.toLink →
            Kirby.Equivalent L.toSphere L'.toSphere → integral T L = integral T' L') ∧
    (∀ M : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      ∃ z, IsValue M z ∧
        ∃ x : Space.Completed ℚ, Space.Completed.baseChange (algebraMap ℚ ℂ) x = z) ∧
    ∀ (M M' : BordismB.ClosedOrientedManifold 3) (z z' : Space.Completed ℂ),
      (∃ h : M.carrier ≃ₜ M'.carrier, M.orientation.HomeomorphPreserves M'.orientation h) →
        IsValue M z → IsValue M' z' → z = z' :=
  sorry

/-- **Universality of the Århus integral for the finite type invariants of Ohtsuki.** Every
integral homology 3-sphere has a value of the Århus integral, and there is a linear map `Z` from
the free rational module on the integral homology 3-spheres to the rational series of trivalent
graphs that sends every sphere to its value. For such a map, a rational invariant `v` is of finite
type of degree at most `d`, for the filtration by algebraically split links with unit framings, if
and only if there is a linear form `φ` on the series truncated after the degree `⌊d/3⌋` such that
`v` is `φ` of the truncation of `Z`; and this `φ` is unique. So the truncated integral is itself of
finite type, and the invariants of degree at most `d` are exactly its linear functions. The classes
of integral homology spheres are those up to orientation-preserving homeomorphism:
`Manifold3.HomologySphereClass.exists_equiv_homeoClass`.

Catalogue: qt-thm-w-universality-of-the-arhus-integral-for-rational
Convention: the value is `Aarhus.IsValue`, read with rational coefficients through `Jacobi.Space.Completed.baseChange`; homology spheres are smooth and taken up to orientation-preserving diffeomorphism, which in dimension three is the same as homeomorphism.
First proved or stated (we believe): Le (1997), An invariant of integral homology 3-spheres which is universal for all finite type invariants (for LMO); Bar-Natan, Garoufalidis, Rozansky, Thurston (1998), The Aarhus integral of rational homology 3-spheres II (for the Århus integral). -/
theorem integral_universal :
    (∀ M : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier → ∃ z, IsValue M z) ∧
    (∃ Z : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] Space.Completed ℚ,
      ∀ (M : BordismB.ClosedOrientedManifold 3)
        (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (z : Space.Completed ℂ),
        IsValue M z → Space.Completed.baseChange (algebraMap ℚ ℂ)
          (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)) = z) ∧
    ∀ Z : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] Space.Completed ℚ,
      (∀ (M : BordismB.ClosedOrientedManifold 3)
        (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (z : Space.Completed ℂ),
        IsValue M z → Space.Completed.baseChange (algebraMap ℚ ℂ)
          (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)) = z) →
      ∀ (d : ℕ) (v : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] ℚ),
        Manifold3.IsFiniteTypeOfDegree (Manifold3.asFiltration ℚ) d v ↔
          ∃! φ : (Space.Completed ℚ ⧸
              GradedCompletion.degreeGE (Space.degreePart ℚ) (d / 3 + 1)) →ₗ[ℚ] ℚ,
            v = φ ∘ₗ (GradedCompletion.degreeGE (Space.degreePart ℚ) (d / 3 + 1)).mkQ ∘ₗ Z :=
  sorry

/-- **The Århus integral and the LMO invariant.** An oriented rational homology 3-sphere `M` has
a value `z` of the Århus integral and a value `w` of the LMO invariant, and for any two such
values the term of degree `n` of `z` is the term of degree `n` of `w` divided by the `n`-th
power of the order of `H₁(M; ℤ)`.  Both series have rational coefficients, and the comparison holds
over the rational numbers (`Aarhus.exists_rational_eq_lmo`).  The Århus integral is the rescaled LMO
invariant `Ẑ^LMO` (`Aarhus.isValue_iff_isNormalizedValue`).

Catalogue: qt-thm-w-the-aarhus-integral-agrees-with-the-lmo-invarian
Convention: the LMO invariant is `LMO.IsValue`, the series `1 + Ω_1^(1) + Ω_2^(2) + ⋯` normalised by the two framed unknots; the order of `H₁` replaces the source's symbol for it.
First proved or stated (we believe): Bar-Natan, Garoufalidis, Rozansky, Thurston (1998), The Aarhus integral of rational homology 3-spheres III. -/
theorem integral_eq_lmo (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    (∃ z, IsValue M z) ∧ (∃ w, LMO.IsValue M w) ∧
      ∀ z w : Space.Completed ℂ, IsValue M z → LMO.IsValue M w → ∀ n : ℕ,
        GradedCompletion.component _ n z =
          (Manifold3.firstHomologyOrder M.carrier : ℂ)⁻¹ ^ n • GradedCompletion.component _ n w :=
  sorry

/-- **The rational surgery formula of Bar-Natan and Lawrence.** A knot `K` in `ℝ³`, seen in the
3-sphere, is surgered along a zero-framed tube with coefficient `p / q`, for coprime integers with
`p ≥ 1`. Such surgeries exist and give rational homology spheres, which have values of the Århus
integral.

(1) The integral `Ž` of the unknot is `Ω_x`. For `q ≠ 0` the value is the pairing of `Ž(K)`
against `Ω_x⁻¹ Ω_{x/p} exp (-q x² / 2p)`, divided by that of the unknot and multiplied by the
value of the lens space; so two knots with equal integrals give equal values for each slope.
`surgeryPairing` is this pairing up to a factor that is the same for all knots
(`Aarhus.surgeryPairing_eq_thetaExp_mul_seriesPairing`), and the formula holds with the printed
pairing itself (`Aarhus.mul_seriesPairing_kernel_eq`).  With the wheeled integrals of the two knots
in it the formula is false (`Checks.WheeledSurgeryFormula.not_forall_mul_seriesPairing_eq`).

(2) For the unknot, when the result is the lens space `L(p, q)`, the value is
`⟨Ω_x, Ω_x⁻¹ Ω_{x/p}⟩ · exp (-s(q, p) θ / 4)`, with the Dedekind sum
`s(q, p) = ∑ ((i/p)) ((iq/p))`.  With `θ / 48` for `θ / 4` the claim fails as we read it
(`Checks.PrintedLensFactor.not_forall_isValue_eq`).

(3) The Seifert fibred space `M = S³(b; p₁/q₁, …, p_n/q_n)`, surgery on the key chain with
coefficients `-b` and `p_i/q_i`, with `e = -(b + ∑ q_i/p_i) ≠ 0`, has as value
`⟨Ω_x, Ω_x⟩⁻¹ ⟨Ω_x^(2-n) ∏ Ω_{x/p_i}, exp (-x²/2e)⟩ · exp (c θ / 48)`,
`c = -e + 3 sign e - 12 ∑ s(q_i, p_i)`.

Catalogue: qt-thm-w-bar-natanlawrence-rational-surgery-formula-for-t
First proved or stated (we believe): Bar-Natan, Lawrence (2000), A rational surgery formula for the LMO invariant [surgery formula and lens space values]; Thurston (2000), Wheeling: a diagrammatic analogue of the Duflo isomorphism [Wheels theorem, unknot value]; Bar-Natan, Le, Thurston (2003), Two applications of elementary knot theory to Lie algebras and Vassiliev invariants [Wheels theorem, unknot value].
See more: bar-natan-lawrence-rational-surgery-formula p.11
Convention: `Ž(K) = σZ(K⁰)`, as `⟨Ω̂⁻¹σZ, D⟩ = ⟨σZ, Ω⁻¹D⟩`: wheeling it again falsifies (1); `L(p, q)`: `p/q` on the unknot; `θ/4`: the printed `/48` belongs to the symbol `S = 12 s` of the source and, as we read and formalise it, does not hold for `s`; (3) keeps the factor `⟨Ω,Ω⟩⁻¹` of p. 11, and `e = -e₀`; complex coefficients. -/
theorem integral_rationalSurgery :
    (∀ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (p : ℕ) (q : ℤ),
      1 ≤ p → IsCoprime (p : ℤ) q →
        ∃ (T : Knot.Tube K.toSphere) (M : BordismB.ClosedOrientedManifold 3),
          T.IsZeroFramed ∧
            Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
              (fun _ => q) M.orientation ∧
            Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier ∧ ∃ z, IsValue M z) ∧
    (∀ (K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Knot.Tube K.toSphere)
        (T' : Knot.Tube K'.toSphere) (M M' : BordismB.ClosedOrientedManifold 3) (p : ℕ) (q : ℤ)
        (z z' : Space.Completed ℂ),
      1 ≤ p → q ≠ 0 → IsCoprime (p : ℤ) q → T.IsZeroFramed → T'.IsZeroFramed →
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
          (fun _ => q) M.orientation →
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' (fun _ => (p : ℤ))
          (fun _ => q) M'.orientation →
        knotOpenIntegral K = knotOpenIntegral K' →
          IsValue M z → IsValue M' z' → z = z') ∧
    (∀ (U : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1), U.IsUnknot →
      knotOpenIntegral U = FullOpenSpace.wheels ℂ) ∧
    (∀ (K U : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Knot.Tube K.toSphere)
        (M : BordismB.ClosedOrientedManifold 3) (p : ℕ) (q : ℤ) (z : Space.Completed ℂ),
      U.IsUnknot → 1 ≤ p → q ≠ 0 → IsCoprime (p : ℤ) q → T.IsZeroFramed →
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
          (fun _ => q) M.orientation →
        IsValue M z →
          IsUnit (surgeryPairing (knotOpenIntegral U) p q) ∧
            z * surgeryPairing (knotOpenIntegral U) p q =
              surgeryPairing (knotOpenIntegral K) p q *
                (lensPairing p * thetaExp (-(dedekindSum q p : ℂ) / 4))) ∧
    (∀ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Knot.Tube K.toSphere)
        (M : BordismB.ClosedOrientedManifold 3) (p : ℕ) (q : ℤ) (z : Space.Completed ℂ),
      K.IsUnknot → 1 ≤ p → IsCoprime (p : ℤ) q → T.IsZeroFramed →
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
          (fun _ => q) M.orientation →
        IsValue M z →
          z = lensPairing p * thetaExp (-(dedekindSum q p : ℂ) / 4)) ∧
    ∀ (n : ℕ) (b : ℤ) (p : Fin n → ℕ) (q : Fin n → ℤ),
      (∀ i, 1 ≤ p i) → (∀ i, IsCoprime (p i : ℤ) (q i)) →
        let e : ℚ := -((b : ℚ) + ∑ i, (q i : ℚ) / p i)
        e ≠ 0 →
          (∃ M, IsSeifertSurgery b p q M) ∧
          ∀ M, IsSeifertSurgery b p q M →
            Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier ∧ (∃ z, IsValue M z) ∧
              ∀ z, IsValue M z →
                z = seifertPairing p e *
                  thetaExp ((-(e : ℂ) + 3 * (SignType.sign e : ℂ) -
                    12 * ∑ i, (dedekindSum (q i) (p i) : ℂ)) / 48) :=
  sorry

end Aarhus
