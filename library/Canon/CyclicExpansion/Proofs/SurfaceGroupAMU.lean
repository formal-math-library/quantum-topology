/-
The conjecture of Andersen, Masbaum and Ueno for surface groups from the polynomials of cyclic
expansions: proof.
-/
import Canon.CyclicExpansion.Statements
import Canon.Bridge.Proofs.QuantumRep.GraphKnotPolynomial
import Canon.Bridge.Proofs.QuantumRep.SurfaceGroupAMU

/-!
# Proof of Theorem 1.6 of Marché and Santharoubane

The polynomials of coloured banded graph knots exist, and one that is neither zero nor a unit
forces infinite order of the quantum representations at all large levels.

## Main result

* `QuantumRep.amu_surface_group_of_isLinkPolynomial_proved`
-/

open scoped Manifold ContDiff

namespace QuantumRep

/-- The polynomials of coloured banded graph knots exist, and the conjecture of Andersen, Masbaum
and Ueno for surface groups holds for a class with a polynomial that is neither zero nor a unit.

Route: `Knot.Tube.IsGraphOf.exists_isLinkPolynomial` replaces Theorem 1.3 of the source, cited
there for all banded links, by its case of coloured graph knots: the knot is a combination of lifts
of curve systems (`Canon.exists_lift_combination`, for the spanning by weighted multicurves), the
pair functional values these by colours of regions (`Canon.exists_colourRule`,
`Canon.exists_regionIndex`, for the decomposition along tori), and the sums over colourings have
cyclic expansions (`Canon.hasCyclicExpansion_of_graphSum`, for the count of points in polytopes).
`exists_forall_not_isOfFinOrder_surfaceGroupRep` is the proof of the source's theorem: its trace
formula enters through `Canon.QuantumRep.amu_surfaceGroup_of_tracePolynomial_proved`.  Departure
there: Proposition 1.4, on limits of traces on the circle, and Lemma 1.7 are not used; in their
place `Canon.QuantumRep.isUnit_of_letterOperators` bounds the sum of the absolute values of the
coefficients below two. -/
theorem amu_surface_group_of_isLinkPolynomial_proved
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] {g : ℕ} (Sg : Surface.ClosedOriented S g) (hg : 2 ≤ g)
    (x₀ : S) (γ : FundamentalGroup S x₀)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
    (φ : M → S × Circle) (hφ : o.IsProduct Sg.orientation Surface.circleOrientation φ)
    {K : Knot.Link (𝓡 3) M 1} (TK : Knot.Tube K) (hK : TK.IsGraphOf (𝓡 2) φ γ)
    (n : ℕ) (hn : 0 < n) :
    (∃ P : LaurentPolynomial ℤ, CyclicExpansion.IsLinkPolynomial o TK (fun _ => n) P) ∧
      ∀ P : LaurentPolynomial ℤ, CyclicExpansion.IsLinkPolynomial o TK (fun _ => n) P →
        P ≠ 0 → ¬ IsUnit P → γ ≠ 1 →
        (¬ ∃ (s : FundamentalGroup S x₀) (k : ℤ), Surface.IsSimpleElement s ∧ γ = s ^ k) →
        ∃ p₀ : ℕ, ∀ r : ℕ, p₀ ≤ 2 * r → ∀ A : {A : ℂˣ // IsPrimitiveRoot A (4 * r)},
          ¬ IsOfFinOrder (surfaceGroupRep Sg.orientation x₀ r A γ) :=
  ⟨hK.exists_isLinkPolynomial Sg hg hφ hn, fun _ hP hP0 hP1 hγ hsimple =>
    exists_forall_not_isOfFinOrder_surfaceGroupRep Sg hg hφ hK hn hP hP0 hP1 hγ hsimple⟩

end QuantumRep
