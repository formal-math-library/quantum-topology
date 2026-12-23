/-
Cyclic expansions and the Andersen–Masbaum–Ueno conjecture for surface groups: statement.
-/
import Canon.CyclicExpansion.LinkPolynomial
import Canon.QuantumRep.SurfaceGroup
import Canon.Knot.LoopGraph
import Canon.Surface.ClosedOriented
import Canon.Surface.SimpleElement
import Canon.Surface.Torus
import Canon.Manifold.Orientation.IsProduct
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Cyclic expansions and the Andersen–Masbaum–Ueno conjecture for surface groups

Let `γ` be an element of the fundamental group of a closed oriented surface `Σ` of genus at
least `2`.  The graph of a loop representing `γ` is a knot in `Σ × S¹`.  With a banded structure
and a colour `n ≥ 1` it is a coloured banded link, and its polynomial `P_{γ,n}`, the polynomial
of a cyclic expansion of its normalised traces, is defined up to a unit of `ℤ[A, A⁻¹]`.  Marché
and Santharoubane relate this polynomial to the conjecture of Andersen, Masbaum and Ueno for
surface groups.

* `QuantumRep.amu_surface_group_of_isLinkPolynomial`: the polynomials `P_{γ,n}` exist, and if
  some `P_{γ,n}` is neither zero nor a unit, the conjecture holds for `γ` (Theorem 1.6 of Marché
  and Santharoubane).
-/

open scoped Manifold ContDiff

namespace QuantumRep

/-- **Theorem 1.6 of Marché and Santharoubane.**  Let `S` be a closed oriented surface of genus
`g ≥ 2`, the structure being `Sg`, with a base point `x₀`, and let `γ` be an element of its
fundamental group.  Let `M` be the product `S × S¹` with the product orientation: a smooth
oriented 3-manifold that a map `φ : M → S × Circle` exhibits as the oriented product of `S` and
the circle with its counterclockwise orientation.  Let `TK` be a banded knot of `γ` in `M`: a
knot `K`, the graph `t ↦ (c(t), t)` of a closed curve `c` representing `γ`, with any banded
structure, given by a tube, and let `n ≥ 1` be a colour.

The banded knot coloured by `n` has a polynomial `P_{γ,n} ∈ ℤ[A, A⁻¹]`, the polynomial of the
cyclic expansion that its normalised traces admit; that they admit one, Theorem 1.3 of the same
paper, is what makes `P_{γ,n}` defined.  If such a polynomial is neither zero nor a unit, the
conjecture of Andersen, Masbaum and Ueno for surface groups holds for `γ`: if `γ` is non-trivial
and is not a power of a simple element, then for every large enough even `p = 2r` the quantum
representation of the surface group at level `p` sends `γ` to an element of infinite order.

Catalogue: qt-thm-a-non-unit-non-zero-p-n-implies-the-amu-conjecture-for
Convention: `Σ × S¹` is a 3-manifold `M` that `φ` exhibits as the oriented product; level `p = 2r` means any primitive `2p`-th root of unity `A` and the colours `0, …, r - 2` of the marked point; infinite order is that of the family of conjugation actions on operators.
First proved or stated (we believe): Marché, Santharoubane (2021), Asymptotics of quantum representations of surface groups. -/
theorem amu_surface_group_of_isLinkPolynomial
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
  sorry

end QuantumRep
