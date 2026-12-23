/-
Cable invariants of the elliptic Hall algebra and DAHA-Jones polynomials.
-/
import Canon.DAHA.TypeA.IteratedJones
import Canon.DAHA.TypeA.Macdonald
import Canon.EllipticHall.MacdonaldRepresentation
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# The cable invariants of Morton and Samuelson

The field `K` is any extension of `ℚ` with two algebraically independent units `r = q^(1/2)` and
`v = t^(1/2)`, in particular any extension of `ℚ(q^(1/2), t^(1/2))`, and `a` is the variable of
`K[X]`.
-/

noncomputable section

namespace EllipticHall.HallAlgebra

open MvPolynomial SymmetricFunction DAHA.TypeA

/-- The half of the elliptic Hall algebra on the indices `(m, n)` with `m ≥ 0` acts on symmetric
functions by the representation diagonal on Macdonald functions.  For every iterated torus knot
given by `(m_i, n_i)` and every partition `μ` let `W = ε(g) / ε(P_μ)`, where `g` is the iterated
cabling of `P_μ` and `ε` the principal specialisation with `a = t^N`.  For all `N ≥ ℓ(μ)` the value
`W` is equal to `q^α t^β (t^N)^γ J^N` with half integers `α`, `β`, `γ` independent of `N`.  Here
`J^N` is the DAHA-Jones value for `GL_N` of the same sequences `(m_i, n_i')` at `P_μ`, divided by
that of the empty sequence, so that the unknot has the value `1`.

Catalogue: qt-thm-w-mortonsamuelson-cable-invariants-coincide-with-c
First proved or stated (we believe): Gorsky, Neguț (2013), Refined knot invariants and Hilbert schemes (torus knots); Cherednik, Danilenko (2014), DAHA and iterated torus knots (announced for iterated knots); Morton, Samuelson (2014), The HOMFLYPT skein algebra of the torus and the elliptic Hall algebra (proof for iterated knots).
See more: morton-samuelson-homflypt-skein-algebra p.29
Convention: E acts through E^≥ (m ≥ 0), all rays used; K ⊇ ℚ(r, v), r = q^(1/2), v = t^(1/2); N = n + 1, so q^α t^β (t^N)^γ with half integers α, β, γ is written by powers of r, v and v^(n+1); J^N of MS p.36 at P_μ over its value on no pairs is the polynomial normalised to 1 at the unknot. -/
theorem eval_cable_eq_iteratedJonesValue {K : Type*} [Field K] [CharZero K]
    (r v : Kˣ) (hrv : AlgebraicIndependent ℚ ![(r : K), (v : K)]) :
    let q : K := ((r ^ 2 : Kˣ) : K)
    let t : K := ((v ^ 2 : Kˣ) : K)
    let c : ℕ → K := fun k => q⁻¹ ^ k - 1
    let ε : MvPolynomial ℕ K →ₐ[K] Polynomial K := principalSpecialization t Polynomial.X
    Function.Surjective modularImage ∧
    (∀ μ, ∃! P, IsMacdonaldFunction q t μ P) ∧
    (∀ (n : ℕ) (μ : YoungDiagram), μ.colLen 0 ≤ n + 1 →
      ∃! P, IsMacdonaldPolynomial (n := n) (r ^ 2) v μ P) ∧
    (∀ x : {x : ℤ × ℤ // x ≠ 0}, 0 < (x : ℤ × ℤ).1 → Int.gcd (x : ℤ × ℤ).1 (x : ℤ × ℤ).2 = 1 →
      ∃! φ : MvPolynomial ℕ K →ₐ[K] nonnegative q t, IsRayMap c x φ) ∧
    (∃! ρ, IsMacdonaldRepresentation q t ρ) ∧
    ∀ (l : ℕ) (m nS n' : Fin l → ℤ) (x : Fin l → {x : ℤ × ℤ // x ≠ 0}),
      (∀ i, 1 ≤ m i ∧ Int.gcd (m i) (nS i) = 1) →
      (∀ i : Fin l, (i : ℕ) = 0 → n' i = nS i) →
      (∀ i j : Fin l, (j : ℕ) + 1 = i → n' i = nS i - m i * m j * nS j) →
      (∀ i, (x i : ℤ × ℤ) = (m i, n' i)) →
      ∀ d : ℕ,
      ∃ α β γ : ℤ, ∀ μ : YoungDiagram, μ.cells.card = d →
      ∀ P, IsMacdonaldFunction q t μ P →
        ∃ g, IsCableValue q t (List.ofFn (α := {x : ℤ × ℤ // x ≠ 0}) x) P g ∧
          (∀ g', IsCableValue q t (List.ofFn (α := {x : ℤ × ℤ // x ≠ 0}) x) P g' → g' = g) ∧
          ∀ n : ℕ, μ.colLen 0 ≤ n + 1 →
          ∀ PN, ∀ hPN : IsMacdonaldPolynomial (n := n) (r ^ 2) v μ PN,
          ∀ gs, ∀ hgs : List.Forall₂ IsCableWord (List.ofFn fun i => (m i, n' i)) gs,
            iteratedJonesValue n r v hPN List.Forall₂.nil ≠ 0 ∧
              (ε P).eval (t ^ (n + 1)) ≠ 0 ∧
              (ε g).eval (t ^ (n + 1)) / (ε P).eval (t ^ (n + 1)) =
                ((r ^ α * v ^ β * (v ^ (n + 1)) ^ γ : Kˣ) : K) *
                  (iteratedJonesValue n r v hPN hgs /
                    iteratedJonesValue n r v hPN List.Forall₂.nil) := by
  sorry

end EllipticHall.HallAlgebra

end
