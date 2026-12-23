import Canon.AlgebraicGeometry.Perverse.Purity
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Spectrum.Prime.Topology

universe v₁ u₁ u

open CategoryTheory Limits AlgebraicGeometry MvPolynomial

namespace MvPolynomial

/-- The monomials `X^m` of degree `≤ d` in `n` variables, as exponent vectors
`m : Fin n → Fin (d + 1)` with `Σ_i m_i ≤ d`. They index the coordinates `a_m` of the
parameter space `S_d`.
See more: Deligne, *La conjecture de Weil. II*, (3.7.2), p. 216.
Catalogue: rt-con-parameter-space-bounded-degree-hypersurfaces-universal-vanis. -/
abbrev BoundedDegreeMonomial (n d : ℕ) : Type :=
  {m : Fin n → Fin (d + 1) // ∑ i, (m i : ℕ) ≤ d}

end MvPolynomial

namespace AlgebraicGeometry.BoundedDegreeHypersurface

variable (k : Type u) [Field k] (n d : ℕ)

/-- The parameter space `S_d` of polynomials of degree `≤ d` in `n` variables over `k`. It is
the affine space `Spec k[a_m : |m| ≤ d]`, with one coordinate `a_m` for each monomial `X^m`.
See more: Deligne, *La conjecture de Weil. II*, (3.7.2), p. 216.
Catalogue: rt-con-parameter-space-bounded-degree-hypersurfaces-universal-vanis. -/
noncomputable def parameterSpace : Scheme.{u} :=
  Spec (.of (MvPolynomial (BoundedDegreeMonomial n d) k))

/-- The universal polynomial `Q_S = Σ_{|m| ≤ d} a_m X^m` over `S_d`. It is an element of
`H^0(S_d, O)[X_1, …, X_n] = Γ(S_d × 𝔸ⁿ, O)`, whose specialisation at `a = c` is the polynomial
with coefficients `c`.
See more: Deligne, *La conjecture de Weil. II*, (3.7.2), p. 216.
Catalogue: rt-con-parameter-space-bounded-degree-hypersurfaces-universal-vanis. -/
noncomputable def universalPolynomial :
    MvPolynomial (Fin n) (MvPolynomial (BoundedDegreeMonomial n d) k) :=
  ∑ m : BoundedDegreeMonomial n d,
    monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (m.1 i : ℕ)) (X m)

/-- The open subscheme `S_d^0 ⊆ S_d` of polynomials whose degree-`d` homogeneous part `Q_d`
defines a nonsingular hypersurface of `ℙ^{n-1}` (nonzero discriminant). It is the complement
of `V(J)`, where `J` is the projective elimination ideal of `(Q_d, ∂_1 Q_d, …, ∂_n Q_d)`: the
`g ∈ k[a]` with `g · X_i^N` in that ideal for every `i`, for some `N`. `V(J)` is the image of
the singular locus `V_+(Q_d, ∂_i Q_d) ⊆ ℙ^{n-1}_{S_d}`.
See more: Deligne, *La conjecture de Weil. II*, (3.7.2), p. 216.
Catalogue: rt-con-parameter-space-bounded-degree-hypersurfaces-universal-vanis. -/
def nonsingularLocus : (Spec (.of (MvPolynomial (BoundedDegreeMonomial n d) k))).Opens where
  carrier := (PrimeSpectrum.zeroLocus {g | ∃ N : ℕ, ∀ i : Fin n, C g * X i ^ N ∈
    Ideal.span (insert (homogeneousComponent d (universalPolynomial k n d))
      (Set.range fun j ↦ pderiv j (homogeneousComponent d (universalPolynomial k n d))))})ᶜ
  is_open' := (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

end AlgebraicGeometry.BoundedDegreeHypersurface

namespace CategoryTheory.PullbackTensorFormalism

variable (D : PullbackTensorFormalism.{v₁, u₁} Scheme.{u})

/-- The sheaf `F_P = P^* L` on `𝔸ⁿ_R = Spec R[X_1, …, X_n]` attached to a polynomial
`P ∈ R[X_1, …, X_n]` over a `k`-algebra `R`. It is the inverse image of `L` on
`𝔸¹_k = Spec k[T]` along `P : 𝔸ⁿ_R → 𝔸¹_k`, `T ↦ P`. For `L = L_ψ` and
`P = universalPolynomial k n d` (with `R = k[a]`) it is `F_{Q,S}` on `S_d × 𝔸ⁿ`; for `R = k`
and a rational point `Q` of `S_d^0` it is `F_Q = ψ(Q)`.
See more: Deligne, *La conjecture de Weil. II*, (3.7.2), p. 216.
Catalogue: rt-con-parameter-space-bounded-degree-hypersurfaces-universal-vanis. -/
noncomputable def polynomialSheaf {k : Type u} [CommRing k]
    (L : D.Fiber (Spec (.of (Polynomial k)))) {R : Type u} [CommRing R] [Algebra k R] {n : ℕ}
    (P : MvPolynomial (Fin n) R) :
    D.Fiber (Spec (.of (MvPolynomial (Fin n) R))) :=
  (D.inverseImage (Spec.map (CommRingCat.ofHom (Polynomial.aeval P).toRingHom))).obj L

end CategoryTheory.PullbackTensorFormalism
