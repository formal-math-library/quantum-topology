/-
The torsion of a knot exterior with adjoint coefficients at an abelian flat connection, in terms
of the Alexander polynomial: proof.
-/
import Canon.Alexander.AdjointTorsion.Statements
import Canon.Lemmas.Alexander.AdjointTorsion
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.FiniteGauge.Classification
import Canon.Lemmas.FiniteGauge.Sections
import Canon.Lemmas.Gauge.AdjointNonCartan
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.ExteriorTriangulation
import Canon.Lemmas.Knot.TubeTransfer

/-!
# The torsion of a knot complement at an abelian flat connection: proof

The statement of `Canon.Alexander.AdjointTorsion.Statements` is proved on the exterior `X` of a
tube of the knot `K`, with `ζ = e ^ (2 π i a)`.

* The group of `X` is the group of the knot; its abelianisation `ψ` sends the meridians to the
  generator of the infinite cyclic group (`Knot.Tube.exists_monoidHom_exterior_meridian`), so
  that the diagonal homomorphism to `SU(2)` with the prescribed value on the meridians exists
  and is unique (`Gauge.exists_unique_diagonal_monoidHom`).
* The exterior `X` is path connected, locally path connected and semilocally simply connected,
  so that this homomorphism is the holonomy of a principal bundle with the discrete group
  `SU(2)` at a point of the fibre (`FiniteGauge.PrincipalBundleB.exists_holonomy_eq`), and two
  bundles with the same holonomy at chosen points are related by a morphism that matches the
  points (`FiniteGauge.PrincipalBundleB.exists_hom_apply_eq_smul_iff`), an isomorphism
  (`FiniteGauge.PrincipalBundleB.isIso_hom`).
* The non-Cartan part of the adjoint representation is `diag(ζ ^ ψ(g), ζ ^ (-ψ(g)))`
  (`Gauge.adjointNonCartan_apply`), the sum of a character and of its complex conjugate.
* The exterior `X` has a finite triangulation (`Knot.Tube.nonempty_triangulation_exterior`), so
  that a torsion exists.
* For every triangulation of `X`, the twisted chain complex of the character `g ↦ ζ ^ ψ(g)` is
  acyclic when `Δ(ζ) ≠ 0` and has the torsion `u Δ(ζ) / (ζ - 1)` for a unit `u` of `ℤ[t, t⁻¹]`
  (`Alexander.twistedTorsion_exterior_eq`).
* The torsion of the conjugate character is the complex conjugate, and the torsion of the sum
  is the product up to the sign (`TriangulationB.twistedTorsion_map`,
  `TriangulationB.twistedTorsion_of_diagonal`); the absolute value squared of
  `u Δ(ζ) / (ζ - 1)` is `(Δ(ζ) / (2 sin(π a))) ^ 2`
  (`Alexander.inv_mul_conj_eval₂_eq_sq_sin_div`).

The assembly of all but the existence of a triangulation is
`Alexander.exists_diagonal_holonomy_inv_twistedTorsion`.
-/

open scoped Manifold LaurentPolynomial

namespace Alexander

/-- Let `K` be a smooth knot in the 3-sphere and let `N` and `k ≠ 0` be integers such that
`a = N / k` is not an integer.  The knot has a normalised Alexander polynomial and a tubular
neighbourhood; on the exterior of every tubular neighbourhood the abelian flat
`SU(2)`-connection with holonomy `diag(e^{πia}, e^{-πia})` around the meridians, a principal
bundle with the discrete structure group `SU(2)` and a point of its fibre over the base point,
exists and is unique up to gauge equivalence, the meridians act on the non-Cartan part of its
adjoint representation through the characters `e^{±2πia}`, and for every normalised Alexander
polynomial `Δ` with `Δ(e^{2πia}) ≠ 0` this non-Cartan part has a torsion computed on a finite
triangulation, has acyclic twisted chain complexes, and every torsion `τ` of it satisfies
`τ⁻¹ = ± (2 sin(πa) / Δ(e^{2πia}))²`; proved.

Route: the source quotes the formula from Milnor (A duality theorem for Reidemeister torsion)
and Turaev (Reidemeister torsion in knot theory); their theorem is that the torsion of the
exterior `X` of a knot with coefficients in the field of fractions of `ℤ[t, t⁻¹]` is
`Δ(t) / (t - 1)` up to `± t^m`.  Milnor computes it in a cell structure with one vertex given by
a presentation of the group of the knot, through the free differential calculus, and Turaev
from the orders of the homology modules of the infinite cyclic covering; the torsion of another
cell structure is the same by invariance under subdivision.  The theorem of Cheeger and Müller
that the analytic torsion agrees with this one is not needed, since the statement is about the
torsion of a triangulation.  The proof here follows Turaev, in four steps.  (1) The chain complex
of the infinite cyclic covering of `X`, a complex of free modules over `ℤ[t, t⁻¹]`, has the
homology `ℤ[t, t⁻¹] / (t - 1)` in degree `0`, the cokernel of a square matrix whose determinant
is an Alexander polynomial in degree `1`, and nothing else
(`Alexander.exists_homology_extendScalars_exterior`).  The covering is built for the given
triangulation, as the covering of a path transport, and the lifted simplices are a basis of its
cellular chains in which the matrices of the differentials are the boundary matrices of the
twisted chain complex (`TriangulationB.exists_simplexLift`,
`Topology.RelCWComplex.cellularChainComplex_d_ofSimplex`,
`TriangulationB.exists_basis_basisMatrix_eq`).  (2) There, the torsion of a complex over a field
is the alternating product of the orders of the homology of a lattice in it.  Departure: that
theorem and the invariance under subdivision are not used; every based complex over
`ℤ[t, t⁻¹]` with the homology of (1) becomes acyclic under a homomorphism `ι` to a field with
`ι (t - 1) ≠ 0` and `ι Δ ≠ 0`, with the torsion `ι Δ / ι (t - 1)` up to the image of a unit
(`Torsion.exists_unit_acyclicTorsion_extendScalars_eq_det_div`), so that every triangulation of
`X` has this torsion for the character `g ↦ ζ ^ ψ(g)`, where `ζ = e^{2πia}` and `ψ` is the
abelianisation (`Alexander.twistedTorsion_exterior_eq`).  (3) The flat connection and the adjoint
representation, which the source leaves to the reader: `ψ` sends the meridians to the generator
(`Knot.Tube.exists_monoidHom_exterior_meridian`), so that the diagonal homomorphism to `SU(2)`
with the given value on the meridians is the power `ψ(g)` of that value and is unique
(`Gauge.exists_unique_diagonal_monoidHom`).  By the classification of coverings it is the
holonomy of a principal bundle with the discrete structure group `SU(2)` at a point of the
fibre, the exterior being semilocally simply connected as a retract of an open subset of the
sphere (`FiniteGauge.PrincipalBundleB.exists_holonomy_eq`,
`SemilocallySimplyConnected.of_retraction`), and two bundles with the same holonomy at chosen
points are related by a morphism that matches the points, the exterior being path connected and
locally path connected (`FiniteGauge.PrincipalBundleB.exists_hom_apply_eq_smul_iff`,
`Knot.Tube.locallyPathConnectedSpace_exterior`); every morphism of principal bundles is an
isomorphism (`FiniteGauge.PrincipalBundleB.isIso_hom`).  The non-Cartan part of the adjoint
representation along the holonomy is the sum of the character `ζ ^ ψ(g)` and of its complex
conjugate (`Gauge.adjointNonCartan_apply`); on the meridians it is `diag(ζ, ζ⁻¹)`
(`Gauge.adjointNonCartan_apply_of_eq_diagonal_exp`).  The torsion of the conjugate character is
the complex conjugate (`TriangulationB.twistedTorsion_map`), the torsion of the sum is the product
up to the sign (`TriangulationB.twistedTorsion_of_diagonal`), and the absolute value squared of
`u Δ(ζ) / (ζ - 1)` is `(Δ(ζ) / (2 sin(πa)))²`, since `Δ(ζ)` is real and the units `± t^m` have
absolute value `1` on the unit circle (`Alexander.inv_mul_conj_eval₂_eq_sq_sin_div`); these are
assembled in `Alexander.exists_diagonal_holonomy_inv_twistedTorsion`.  (4) The existence of a
torsion, which the sources take from the triangulability of smooth manifolds (Cairns,
Whitehead).  Departure: that theorem is not used; the exterior of a tube is triangulated
directly (`Knot.Tube.nonempty_triangulation_exterior`).  In the stereographic chart from a point
of the knot the exterior is a compact region of `ℝ³`, and the tube gives a collar of its
boundary torus with a collar coordinate of class `C¹`; such a region has a finite triangulation
(`TriangulationB.nonempty_of_collar`): the linear interpolation of the collar coordinate on a
fine Kuhn triangulation of a box is strictly increasing along the collar lines
(`Kuhn.exists_weight`), so that the region is homeomorphic to the part of the box where the
interpolation is non-negative (`nonempty_homeomorph_collar_reparam`), and this part is
homeomorphic to a subcomplex of the barycentric subdivision
(`TriangulationB.nonempty_superlevel`).  The exterior is path connected, as a retract of the
complement of the knot (`Knot.Link.pathConnectedSpace_complement_knot`), which gives the lifts.
The normalised Alexander polynomial exists by
`Alexander.existsUnique_isAlexanderPolynomial_and_isConwayNormalized` and the tubular
neighbourhood by `Knot.Tube.nonempty_sphere`. -/
theorem inv_torsion_adjoint_eq_sq_sin_div_alexander_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (N k : ℤ) (hk : k ≠ 0) (ha : ¬ k ∣ N) :
    (∃ Δ : ℤ[T;T⁻¹], IsNormalizedAlexanderPolynomial ↥K.complement Δ) ∧
    Nonempty (Knot.Tube K) ∧
    ∀ (T : Knot.Tube K) (x₀ : ↥T.exterior),
      ∃ f : C(↥T.exterior, ↥K.complement),
        (∀ x : ↥T.exterior,
          ((f x : ↥K.complement) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = x) ∧
        (∃ (P : FiniteGauge.PrincipalBundleB (Matrix.specialUnitaryGroup (Fin 2) ℂ) ↥T.exterior)
          (e : P.proj ⁻¹' {x₀}),
          (∀ g, (P.holonomy e g : Matrix (Fin 2) (Fin 2) ℂ).IsDiag) ∧
          ∀ g, K.IsMeridian 0 (FundamentalGroup.map f x₀ g) →
            (P.holonomy e g : Matrix (Fin 2) (Fin 2) ℂ) =
              Matrix.diagonal ![Complex.exp (Real.pi * Complex.I * (N / k)),
                Complex.exp (-(Real.pi * Complex.I * (N / k)))]) ∧
        ∀ (P : FiniteGauge.PrincipalBundleB (Matrix.specialUnitaryGroup (Fin 2) ℂ) ↥T.exterior)
          (e : P.proj ⁻¹' {x₀})
          (hσ : ∀ g, (P.holonomy e g : Matrix (Fin 2) (Fin 2) ℂ).IsDiag),
          (∀ g, K.IsMeridian 0 (FundamentalGroup.map f x₀ g) →
            (P.holonomy e g : Matrix (Fin 2) (Fin 2) ℂ) =
              Matrix.diagonal ![Complex.exp (Real.pi * Complex.I * (N / k)),
                Complex.exp (-(Real.pi * Complex.I * (N / k)))]) →
          (∀ (P' : FiniteGauge.PrincipalBundleB (Matrix.specialUnitaryGroup (Fin 2) ℂ)
              ↥T.exterior) (e' : P'.proj ⁻¹' {x₀}),
            (∀ g, (P'.holonomy e' g : Matrix (Fin 2) (Fin 2) ℂ).IsDiag) →
            (∀ g, K.IsMeridian 0 (FundamentalGroup.map f x₀ g) →
              (P'.holonomy e' g : Matrix (Fin 2) (Fin 2) ℂ) =
                Matrix.diagonal ![Complex.exp (Real.pi * Complex.I * (N / k)),
                  Complex.exp (-(Real.pi * Complex.I * (N / k)))]) →
            ∃ φ : P ≅ P', φ.hom.toFun e = e') ∧
          (∀ g, K.IsMeridian 0 (FundamentalGroup.map f x₀ g) →
            (Gauge.adjointNonCartan (P.holonomy e) hσ g : Matrix (Fin 2) (Fin 2) ℂ) =
              Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * (N / k)),
                Complex.exp (-(2 * Real.pi * Complex.I * (N / k)))]) ∧
          ∀ Δ : ℤ[T;T⁻¹], IsNormalizedAlexanderPolynomial ↥K.complement Δ →
            LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k)))
                (Complex.exp_ne_zero _)) Δ ≠ 0 →
            (∃ τ, TriangulationB.IsSimplicialTorsion x₀
              (Gauge.adjointNonCartan (P.holonomy e) hσ) τ) ∧
            (∀ (𝒯 : TriangulationB ↥T.exterior) (γ : ∀ x, Path.Homotopic.Quotient x₀ x),
              (𝒯.twistedChainComplex (Gauge.adjointNonCartan (P.holonomy e) hσ) γ).Acyclic) ∧
            ∀ τ, TriangulationB.IsSimplicialTorsion x₀
                (Gauge.adjointNonCartan (P.holonomy e) hσ) τ →
              τ⁻¹ = (2 * Complex.sin (Real.pi * (N / k)) /
                  LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                    (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k)))
                      (Complex.exp_ne_zero _)) Δ) ^ 2 ∨
                τ⁻¹ = -(2 * Complex.sin (Real.pi * (N / k)) /
                  LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                    (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k)))
                      (Complex.exp_ne_zero _)) Δ) ^ 2 := by
  refine ⟨?_, Knot.Tube.nonempty_sphere K, fun T x₀ => ?_⟩
  · obtain ⟨Δ, hΔ, hn⟩ := (existsUnique_isAlexanderPolynomial_and_isConwayNormalized K).exists
    exact ⟨Δ, hΔ, hn⟩
  obtain ⟨σ, hσd, hσm, hσu, hσt⟩ := exists_diagonal_holonomy_inv_twistedTorsion K N k hk ha T x₀
  have := K.pathConnectedSpace_complement_knot
  have : PathConnectedSpace ↥T.exterior :=
    Function.Surjective.pathConnectedSpace
      (fun y => ⟨T.exteriorInclusion y, T.exteriorRetraction_exteriorInclusion y⟩)
      T.exteriorRetraction.continuous
  have : LocallyPathConnectedSpace ↥T.exterior := T.locallyPathConnectedSpace_exterior
  have hX : SemilocallySimplyConnected ↥T.exterior :=
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 3))
      ↥K.complement).of_retraction T.exteriorInclusion T.exteriorRetraction
      T.exteriorRetraction_exteriorInclusion
  refine ⟨T.exteriorInclusion, fun x => rfl, ?_, fun P e hσ hm => ⟨fun P' e' hσ' hm' => ?_,
    fun g hg => ?_, fun Δ hΔ hΔ0 => ?_⟩⟩
  · obtain ⟨P, e, hP⟩ := FiniteGauge.PrincipalBundleB.exists_holonomy_eq hX σ
    rw [← hP] at hσd hσm
    exact ⟨P, e, hσd, hσm⟩
  · have h : P'.holonomy e' = P.holonomy e := (hσu _ hσ' hm').trans (hσu _ hσ hm).symm
    obtain ⟨φ, hφ⟩ := (FiniteGauge.PrincipalBundleB.exists_hom_apply_eq_smul_iff P P' e e' 1).2
      fun γ => by rw [h, one_mul, inv_one, mul_one]
    have := FiniteGauge.PrincipalBundleB.isIso_hom φ
    exact ⟨CategoryTheory.asIso φ,
      by rw [CategoryTheory.asIso_hom, hφ, MulOpposite.op_one, one_smul]⟩
  · have h2 : (2 : ℂ) * (Real.pi * Complex.I * (N / k)) = 2 * Real.pi * Complex.I * (N / k) := by
      ring
    rw [Gauge.adjointNonCartan_apply_of_eq_diagonal_exp (P.holonomy e) hσ g _ (hm g hg), h2]
  · have h : P.holonomy e = σ := hσu _ hσ hm
    obtain ⟨hac, htor⟩ := hσt (Gauge.adjointNonCartan (P.holonomy e) hσ)
      (fun g => by rw [Gauge.adjointNonCartan_apply, h]) Δ hΔ.1 hΔ.2 hΔ0
    refine ⟨?_, hac, ?_⟩
    · obtain ⟨𝒯⟩ := T.nonempty_triangulation_exterior
      have γ : ∀ x : ↥T.exterior, Path.Homotopic.Quotient x₀ x := fun x =>
        ⟦PathConnectedSpace.somePath x₀ x⟧
      exact ⟨_, 𝒯, γ, fun n => Fintype.card (𝒯.Simplex n × Fin 2),
        fun n => Fintype.equivFin _, rfl⟩
    · rintro τ ⟨𝒯, γ, M, e, rfl⟩
      exact htor 𝒯 γ e

end Alexander
