/-
The Alexander polynomial of a knot as the determinant of a Seifert matrix: proof.
-/
import Canon.Alexander.Seifert.Statements
import Canon.Lemmas.Alexander.SeifertFormula

/-!
# The Alexander polynomial from a Seifert matrix: proof

The statement of `Canon.Alexander.Seifert.Statements` is proved by cutting the complement of the
knot along a Seifert surface `F` of genus `g`.

* The antisymmetrised Seifert form is unimodular: `S` has size `2 g` and `det (S - Sᵀ) = 1`
  (`Knot.det_seifertMatrix_sub_transpose`).
* The complement of the knot is the complement of `F` together with a two-sided collar of `F`,
  which presents the Alexander module of the knot by the matrix `T S - Sᵀ`, so that
  `det (T S - Sᵀ)` is an order of the module (`Knot.exists_isOrder_module_of_surface`).
* For a matrix `S` of size `2 g` with `det (S - Sᵀ) = 1`, the Laurent polynomial
  `det (t^{1/2} S - t^{-1/2} Sᵀ)` is Conway-normalised and equals `t^{-g} det (t S - Sᵀ)`
  (`Alexander.isConwayNormalized_det_seifert`).
* A knot of the 3-sphere has exactly one Conway-normalised Alexander polynomial
  (`Alexander.existsUnique_isAlexanderPolynomial_and_isConwayNormalized`).
-/

open scoped Manifold ContDiff Topology
open LaurentPolynomial Metric Set

namespace Alexander

/-- For a Seifert matrix `S` of a smooth oriented knot `K` in the 3-sphere, computed for a knot
`L` of `ℝ³` whose image in the 3-sphere is isotopic to `K`, the knot `K` has a Conway-normalised
Alexander polynomial, and every Conway-normalised Alexander polynomial `Δ` of `K` satisfies
`Δ(t) = det (t^{1/2} S - t^{-1/2} Sᵀ)` in `ℤ[t^{1/2}, t^{-1/2}]`; proved.

Route: the source quotes the formula without proof; the proof of the literature (Lickorish, An
introduction to knot theory, Theorems 6.5 and 6.10; Rolfsen, Knots and links, Chapter 8.C) has
four steps.  (1) The infinite cyclic covering of the complement of the knot is glued from copies
of the complement of a Seifert surface `F`, and the Mayer-Vietoris sequence presents its first
homology, a module over `ℤ[t, t⁻¹]`, by the first homology of the complement of `F` with the
relations that identify, up to `t`, the two push-offs of every class of `F`.  Departure: no
covering and no Mayer-Vietoris sequence are used; the Alexander module is the abelianised kernel
of the surjection of the knot group onto the integers, and the same presentation comes from the
theorem of Seifert and van Kampen for the complement of `F` and a two-sided collar of `F`
(`Knot.exists_bicollar`, `Knot.isPathConnected_cutOpen`, `VanKampen.exists_extension_of_collar`,
`Alexander.exists_module_universal_of_hnn`, `Alexander.exists_module_of_cut`).  (2) There,
Alexander duality identifies the first homology of the complement of `F` with the dual of that
of `F` through linking numbers, which turns the relations into the matrix `t S - Sᵀ`.
Departure: duality is not used; the linking numbers with the curves of the basis give a
homomorphism `ℓ` from the first homology of the complement of `F` to `ℤ^{2g}` that carries the
two push-offs of the basis to `S` and `Sᵀ` (`Knot.exists_pushOff_homs`), and `ℓ` is bijective by
algebra, from `det (S - Sᵀ) = 1` and because the Alexander module of a group with cyclic
abelianisation has no nonzero map to a module with trivial action
(`Alexander.Module.linearMap_eq_zero_of_ker_eq_commutator`,
`Alexander.bijective_of_det_sub_transpose_eq_one`,
`Alexander.isPresentationMatrix_of_seifert_presentation`); the steps (1) and (2) are assembled in
`Knot.exists_isOrder_module_of_surface`.  (3) There, `S - Sᵀ` is the matrix of the intersection
form of `F`, which is unimodular.  Here `Knot.det_seifertMatrix_sub_transpose`: a surface of
genus `g` with one boundary circle carries `2 g` smooth closed curves that generate its first
homology and cross in pairs, exactly once (`Surface.IsOfType.exists_chords_arcs`, from the disc
theorem and an explicit model surface, and `Knot.exists_symplectic_curves`); when a curve is
pushed through the surface at a crossing, its linking number with the other curve jumps by one
(`Knot.eventually_curveLinkingNumber_pushOff_sub`); and the determinant is read off in the
generating family (`Matrix.det_sub_transpose_eq_one_of_symplectic`).  (4) With
`det (S - Sᵀ) = 1`, the Laurent polynomial `det (t^{1/2} S - t^{-1/2} Sᵀ)` is symmetric, takes
the value `1` at `1` and equals `t^{-g} det (t S - Sᵀ)`
(`Alexander.isConwayNormalized_det_seifert`), and a knot has exactly one Conway-normalised
Alexander polynomial
(`Alexander.existsUnique_isAlexanderPolynomial_and_isConwayNormalized`).  The Seifert surface
lies in `ℝ³`: the group of a knot of `ℝ³` is the group of its image in the 3-sphere
(`Knot.nonempty_mulEquiv_fundamentalGroup_complement_toSphere`), and isotopic knots have
homeomorphic complements (`Knot.Link.IsotopicB.exists_homeomorph_isPeripheralPair`).  The four
steps are assembled in `Alexander.conwayNormalized_eq_det_of_isSeifertMatrix`. -/
theorem conwayNormalized_eq_det_seifertMatrix_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hL : L.toSphere.IsotopicB K)
    {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) (hS : Knot.IsSeifertMatrix L S) :
    (∃ Δ : ℤ[T;T⁻¹], IsNormalizedAlexanderPolynomial ↥K.complement Δ) ∧
      ∀ Δ : ℤ[T;T⁻¹], IsNormalizedAlexanderPolynomial ↥K.complement Δ →
        AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ =
          ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • S.map LaurentPolynomial.C -
            (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) • S.transpose.map LaurentPolynomial.C).det := by
  obtain ⟨⟨Δ₀, h₀⟩, h⟩ := conwayNormalized_eq_det_of_isSeifertMatrix K L hL S hS
  exact ⟨⟨Δ₀, h₀⟩, fun Δ hΔ => h Δ hΔ.1 hΔ.2⟩

end Alexander
