/-
The Hilbert-scheme invariant of torus knots built from the elliptic Hall algebra.
-/
import Canon.AlgebraicGeometry.HilbertScheme.FixedPoints
import Canon.FurtherNotions.HilbertAction
import Canon.SymmetricFunction.ModifiedMacdonald

/-!
# The invariant of Gorsky, Oblomkov, Rasmussen and Shende

The localised K-theory of the Hilbert schemes of points of the plane, with its geometric action of
the elliptic Hall algebra, is isomorphic to the polynomial representation.  The torus knot `(n, m)`
and a colour give an element of the algebra, and the invariant is the sum of the Euler
characteristics of its class with the exterior powers of the tautological bundle.

## Main definitions

* `EllipticHall.HallAlgebra.IsFixedPointExpansion q t f c`: the class `c` corresponds to `f`.
* `EllipticHall.HallAlgebra.IsHilbertSchemeInvariant`: the invariant of the torus knot `(n, m)`.
-/

noncomputable section

namespace EllipticHall.HallAlgebra

open FurtherNotions.HilbertAction SymmetricFunction

variable {K : Type*} [Field K] [CharZero K]

/-- The class `c = ∑ c_μ I_μ` in the localised K-theory `K` of the Hilbert schemes of points of the
plane corresponds to the symmetric function `f` under the isomorphism `Φ : K ≅ V` of the geometric
action of the elliptic Hall algebra with the polynomial representation: what acts on symmetric
functions as `P` becomes `φ P φ⁻¹` on `K`, where `φ` is `p_k ↦ p_k / (1 - t^(-k))`, and the class of
the empty subscheme becomes `1`.

See more: gorsky-negut-refined-knot-invariants p.12
See more: gorsky-negut-refined-knot-invariants p.13
Convention: K has the basis I_μ of the fixed points by localisation, V is the polynomials in the h_n; P is at (q, t⁻¹), p. 13, so the algebra at (q⁻¹, t); isomorphisms differ by a factor, fixed by I_∅ ↦ 1; exactly one Φ for independent q, t, none for others; p. 13's I_μ ↦ H̃_μ is then a theorem (tests). -/
def IsFixedPointExpansion (q t : K) (f : MvPolynomial ℕ K) (c : YoungDiagram →₀ K) : Prop :=
  let φ := powerSumScaling fun k => (1 - t⁻¹ ^ k)⁻¹
  let φ' := powerSumScaling fun k => 1 - t⁻¹ ^ k
  ∃ (A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K))
    (ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K))
    (Φ : (YoungDiagram →₀ K) ≃ₗ[K] MvPolynomial ℕ K),
    IsGeometricAction q t A ∧ IsMacdonaldRepresentation q⁻¹ t ρ ∧
      (∀ a c, Φ (A a c) = φ (ρ a (φ' (Φ c)))) ∧ Φ (Finsupp.single ⊥ 1) = 1 ∧ Φ c = f

/-- The polynomial `HS` in `a` is the Hilbert-scheme invariant
`∑ (-a)^i χ(Hilb_(n|λ|), (P^λ_(n,m) · 1) ⊗ Λ^i V^∨)` of the torus knot `(n, m)` in the colour `λ`,
one box if none is given, for algebraically independent `q`, `t` and coprime `n > 0` and `m`.  The
class `P^λ_(n,m) · 1` is `φ (ρ(ι P_λ) 1)` with `φ : p_k ↦ p_k / (1 - t^(-k))`, where `ι` places the
Macdonald function `P_λ(q, t⁻¹)` on the ray of `(n, m)` and `ρ` is the polynomial representation, in
which `(q - 1) u_(1,0)` multiplies by `p₁` and the `u_(0,k)` have the eigenvalues of Schiffmann and
Vasserot on the `P_μ(q⁻¹, t) = P_μ(q, t⁻¹)`; it is supported on the fixed points with `n |λ|` boxes
and `χ` is the sum over them. The operator of `(n, m)` is `(q - 1) u_(n,m)`, carried over from
`(1, 0)`. The source's geometric operator differs from it by a monomial in `q` and `t`, so the value
here is the source's up to such a monomial.

See more: gorsky-negut-refined-knot-invariants p.15
See more: gorsky-negut-refined-knot-invariants p.16
Convention: for coprime (n, m) alone, n the degree; uncoloured if no λ is given; ρ has parameters (q⁻¹, t), where (q - 1) u_(1,0) multiplies by p₁, so the element is φ P^λ_(n,m)(q, t⁻¹) φ⁻¹ of the source; for independent q, t exactly one ρ is such, the source's action on Λ; others are excluded. -/
def IsHilbertSchemeInvariant (q t : K)
    (ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K)) (n : ℕ) (m : ℤ) (hn : 0 < n)
    (HS : Polynomial K) (lam : YoungDiagram := YoungDiagram.ofRowLens [1]
      (List.sortedGE_iff_pairwise.mpr (List.pairwise_singleton _ _))) : Prop :=
  let x : Index := ⟨((n : ℤ), m), fun h => hn.ne' (by simpa using congrArg Prod.fst h)⟩
  IsCoprime (n : ℤ) m ∧ IsMacdonaldRepresentation q⁻¹ t ρ ∧
    ∃ (P : MvPolynomial ℕ K) (ι : MvPolynomial ℕ K →ₐ[K] nonnegative q⁻¹ t) (c : YoungDiagram →₀ K),
      IsMacdonaldFunction q t⁻¹ lam P ∧ IsRayMap (fun k => q ^ k - 1) x ι ∧
      (∀ μ ∈ c.support, μ.cells.card = n * lam.cells.card) ∧
      IsFixedPointExpansion q t (powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹) (ρ (ι P) 1)) c ∧
      HS = HilbertScheme.exteriorEulerSeries q t c

end EllipticHall.HallAlgebra

end
