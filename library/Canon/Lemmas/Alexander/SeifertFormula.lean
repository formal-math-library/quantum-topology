/-
The Alexander polynomial of a knot is the determinant of a Seifert matrix.
-/
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Alexander.SeifertNormalized
import Canon.Lemmas.Knot.FibreSequence
import Canon.Lemmas.Knot.KnotCarrier
import Canon.Lemmas.Knot.PeripheralPairInvariance
import Canon.Lemmas.Knot.SeifertAlexanderModule
import Canon.Lemmas.Knot.SeifertUnimodular
import Canon.Lemmas.Knot.SpaceComplementGroup

/-!
# The Alexander polynomial from a Seifert matrix

Let `S` be a Seifert matrix of a knot `L` of `ℝ³`, and `K` a knot of the 3-sphere isotopic to the
image of `L`.  Then `K` has a Conway-normalised Alexander polynomial `Δ`, and
`Δ(t) = det (t^{1/2} S - t^{-1/2} Sᵀ)`.

The Seifert form is unimodular (`Knot.det_seifertMatrix_sub_transpose`), the determinant
`det (T S - Sᵀ)` is an order of the Alexander module of the knot
(`Knot.exists_isOrder_module_of_surface`), its normalisation is Conway-normalised
(`Alexander.isConwayNormalized_det_seifert`), and a knot of the 3-sphere has exactly one
Conway-normalised Alexander polynomial.

## Main results

* `Alexander.conwayNormalized_eq_det_of_isSeifertMatrix`: the formula.
-/

open scoped Manifold ContDiff Topology
open LaurentPolynomial Metric Set

namespace Alexander

/-- **The Alexander polynomial from a Seifert matrix.**  Let `K` be a knot in the 3-sphere and
`S` a Seifert matrix of a knot `L` of `ℝ³` whose image in the 3-sphere is isotopic to `K`.  Then
`K` has a Conway-normalised Alexander polynomial, and every Conway-normalised Alexander
polynomial `Δ` of `K` satisfies `Δ(t) = det (t^{1/2} S - t^{-1/2} Sᵀ)`, where `t^{1/2}` is the
variable `T` of the Laurent polynomials and `Δ` enters with all its exponents doubled. -/
theorem conwayNormalized_eq_det_of_isSeifertMatrix
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hL : L.toSphere.IsotopicB K)
    {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) (hS : Knot.IsSeifertMatrix L S) :
    (∃ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial ↥K.complement Δ ∧ IsConwayNormalized Δ) ∧
      ∀ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial ↥K.complement Δ → IsConwayNormalized Δ →
        AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) Δ =
          ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • S.map LaurentPolynomial.C -
            (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) • S.transpose.map LaurentPolynomial.C).det := by
  obtain ⟨F, ν, ⟨⟨g, hType⟩, hint, hedge, hν, hunit, ho⟩, hOn⟩ := hS
  have hSeif : Knot.IsSeifertSurface L F := ⟨⟨g, hType⟩, hint, hedge⟩
  have hB := hSeif.isPathConnected_diff
  have hF := hSeif.isCompact
  rw [Knot.carrier_eq_range_of_knot L] at hint hedge hB
  have hK : IsClosed (range (L 0)) := (L.isCompact_range_component 0).isClosed
  have ho' : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0 :=
    fun γ w h1 h2 => (ho γ w h1 h2).1
  -- the Seifert form is unimodular
  obtain ⟨hr, hdet⟩ : r = 2 * g ∧ (S - S.transpose).det = 1 := by
    obtain ⟨x₀, a, b, hsm, hb, hSev⟩ := hOn
    exact Knot.det_seifertMatrix_sub_transpose hK hF hint hedge hν hunit ho' hType
      (fun p => ⟨fun hpl hp => (hedge p hp).not_isPlanarAt hp hpl,
        fun hp => (hint p ⟨p.2, hp⟩).isPlanarAt⟩) a hsm b hb S hSev
  subst hr
  -- the determinant is an order of the Alexander module
  obtain ⟨x, n, hn, hker, hord⟩ := Knot.exists_isOrder_module_of_surface hK (range_nonempty _)
    hF hint hedge hν hunit ho' hType hB
    (Knot.isCyclic_abelianization_fundamentalGroup_compl_range L) hOn hdet
  obtain ⟨hnorm, hdouble⟩ := isConwayNormalized_det_seifert S hdet
  -- the normalised determinant is an Alexander polynomial of the knot of `ℝ³`
  have hunitT : IsUnit (T (-(g : ℤ)) : ℤ[T;T⁻¹]) := isUnit_T _
  have hG : IsAlexanderPolynomialOfGroup (FundamentalGroup ↥(range (L 0))ᶜ x)
      ((T (-(g : ℤ)) : ℤ[T;T⁻¹]) *
        ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).det) :=
    ⟨n, hn, hker, hord.of_associated ⟨hunitT.unit, by rw [IsUnit.unit_spec, mul_comm]⟩⟩
  -- transfer to the 3-sphere and along the isotopy
  obtain ⟨Δ₀, hpc, -⟩ := exists_isAlexanderPolynomial_knot_complement L.toSphere
  obtain ⟨y⟩ := hpc.nonempty
  obtain ⟨e⟩ := Knot.nonempty_mulEquiv_fundamentalGroup_complement_toSphere L x y
  have h1 : IsAlexanderPolynomial ↥L.toSphere.complement
      ((T (-(g : ℤ)) : ℤ[T;T⁻¹]) *
        ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).det) :=
    ⟨hpc, y, hG.congr e.symm⟩
  obtain ⟨c, -⟩ := hL.exists_homeomorph_isPeripheralPair
  have h2 := h1.of_homeomorph c.symm
  refine ⟨⟨_, h2, hnorm⟩, fun Δ hΔ hΔn => ?_⟩
  rw [(existsUnique_isAlexanderPolynomial_and_isConwayNormalized K).unique ⟨hΔ, hΔn⟩
    ⟨h2, hnorm⟩, hdouble]

end Alexander
