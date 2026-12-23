import Canon.Algebra.Homology.MatrixFactorization.Graded
import Canon.Algebra.Homology.MatrixFactorization.Arc
import Canon.Algebra.Homology.MatrixFactorization.Potential
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.TensorProduct.Free

universe v u

open CategoryTheory

namespace MvPowerSeries

variable {σ K : Type*} [Field K] [Finite σ]

/-- `w` is a quasi-homogeneous potential: `w` is a potential (`IsPotential w`: `w ∈ m²` and its
Jacobian algebra is finite-dimensional) and some `K`-algebra automorphism `φ` of `K⟦x⟧` (a change of
variables) sends `w` to a polynomial that is weighted homogeneous of positive degree `d` for
positive weights `wt i` of the variables. The source's notion of quasi-homogeneity is read as
Saito's local notion: a basis is a formal change of variables, a `K`-algebra automorphism of
`K⟦x⟧`, with positive integer weights; it is not homogeneity for the generators of a polynomial
ring `R`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 47, prose,
'Quasi-homogeneous potentials').
Catalogue: qt-def-quasi-homogeneous-singularity. -/
def IsQuasiHomogeneous (w : MvPowerSeries σ K) : Prop :=
  IsPotential w ∧ ∃ (φ : MvPowerSeries σ K ≃ₐ[K] MvPowerSeries σ K) (wt : σ → ℕ+) (d : ℕ+)
    (p : MvPolynomial σ K), p.IsWeightedHomogeneous (fun i => (wt i : ℕ)) (d : ℕ) ∧
      φ w = (p : MvPowerSeries σ K)

end MvPowerSeries

namespace KhovanovRozansky

/-- The coefficient ring `ℤ[s]/(s² - 1)` of graded dimensions (`s` records the `ℤ/2`-degree).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 46, prose).
Catalogue: qt-def-graded-poincar-dimension-euler-characteristic-of-a-complex. -/
abbrev ParityRing : Type := Polynomial ℤ ⧸ Ideal.span {(Polynomial.X ^ 2 - 1 : Polynomial ℤ)}

/-- The variable `s ∈ ℤ[s]/(s² - 1)`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 46, prose).
Catalogue: qt-def-graded-poincar-dimension-euler-characteristic-of-a-complex. -/
noncomputable def paritySign : ParityRing := Ideal.Quotient.mk _ Polynomial.X

/-- The specialisation `s = 1`, `ℤ[s]/(s² - 1) → ℤ`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 46, prose).
Catalogue: qt-def-graded-poincar-dimension-euler-characteristic-of-a-complex. -/
noncomputable def parityEval : ParityRing →+* ℤ :=
  Ideal.Quotient.lift _ (Polynomial.evalRingHom 1) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, one_pow, sub_self, mul_zero]

/-- The trace `ε : A → K`, `ε(X^{n-1}) = ζ`, `ε(Xⁱ) = 0` for `i ≠ n - 1` (`i < n`), for a chosen
unit `ζ`: `ζ` times the coefficient of `X^{n-1}` of the remainder mod `Xⁿ` (zero when `n = 0`); the
domain is `A`, written out. Wider than the print: the source has K = ℚ, ζ a non-zero rational
number (that is, ζ : ℚˣ) and n ≥ 1; here K is any commutative ring and ζ any unit of it.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 40, unnumbered.
Catalogue: qt-def-the-trace-map-a-q. -/
noncomputable def traceMap (K : Type u) [CommRing K] (n : ℕ) (ζ : Kˣ) :
    (Polynomial K ⧸ Ideal.span {(Polynomial.X ^ n : Polynomial K)}) →ₗ[K] K :=
  Submodule.liftQ ((Ideal.span {(Polynomial.X ^ n : Polynomial K)}).restrictScalars K)
    ((ζ : K) • (Polynomial.lcoeff K (n - 1) ∘ₗ Polynomial.modByMonicHom (Polynomial.X ^ n)))
    (fun p hp => by
      show (ζ : K) * (p %ₘ Polynomial.X ^ n).coeff (n - 1) = 0
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow n)).2
        (Ideal.mem_span_singleton.1 hp), Polynomial.coeff_zero, mul_zero]) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv K _).symm.toLinearMap

end KhovanovRozansky

namespace GradedMatrixFactorization

open KhovanovRozansky

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] {𝒜 : ℤ → σ} {δ : ℤ} {w : R}
  {K : Type u} [CommRing K] (ε : R →+* K) (hw : ε w = 0) (M : GradedMatrixFactorization.{v} 𝒜 δ w)

/-- The degree-`j` part of `(M/𝔪M)⁰ = K ⊗_R M⁰`, spanned by the `1 ⊗ bₖ` with `deg₀ k = j`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 46, prose).
Catalogue: qt-def-graded-cohomology-h-m-of-a-homogeneous-factorization. -/
noncomputable def reductionPieceZero (j : ℤ) : Submodule K (M.reduction ε hw).X₀ :=
  letI := ε.toAlgebra
  Submodule.span K (Set.range fun k : {k // M.deg₀ k = j} =>
    Algebra.TensorProduct.basis K M.basis₀ k)

/-- The degree-`j` part of `(M/𝔪M)¹ = K ⊗_R M¹`, spanned by the `1 ⊗ bₖ` with `deg₁ k = j`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 46, prose).
Catalogue: qt-def-graded-cohomology-h-m-of-a-homogeneous-factorization. -/
noncomputable def reductionPieceOne (j : ℤ) : Submodule K (M.reduction ε hw).X₁ :=
  letI := ε.toAlgebra
  Submodule.span K (Set.range fun k : {k // M.deg₁ k = j} =>
    Algebra.TensorProduct.basis K M.basis₁ k)

/-- `H^{0,j}(M) ⊆ H⁰(M)`: the classes of the cycles of `(M/𝔪M)⁰` of internal degree `j`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 46, prose).
Catalogue: qt-def-graded-cohomology-h-m-of-a-homogeneous-factorization. -/
noncomputable def gradedCohomologyZero (j : ℤ) :
    Submodule K (M.reduction ε hw).cohomologyZero :=
  ((M.reductionPieceZero ε hw j).comap (LinearMap.ker (M.reduction ε hw).d₀).subtype).map
    (Submodule.mkQ _)

/-- `H^{1,j}(M) ⊆ H¹(M)`: the classes of the cycles of `(M/𝔪M)¹` of internal degree `j`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 46, prose).
Catalogue: qt-def-graded-cohomology-h-m-of-a-homogeneous-factorization. -/
noncomputable def gradedCohomologyOne (j : ℤ) :
    Submodule K (M.reduction ε hw).cohomologyOne :=
  ((M.reductionPieceOne ε hw j).comap (LinearMap.ker (M.reduction ε hw).d₁).subtype).map
    (Submodule.mkQ _)

/-- Auxiliary: `∑_{j, i} dim H^{i,j}(M) qʲ sⁱ ∈ ℤ[s]/(s² - 1)[q, q⁻¹]` (a `finsum` over `j`) along
any ring map `ε : R → K` to a commutative ring, with no tie to the grading.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 46, prose)
(auxiliary; the printed notion is `gdim`).
Catalogue: qt-def-graded-poincar-dimension-euler-characteristic-of-a-complex. -/
noncomputable def gradedDim : LaurentPolynomial ParityRing :=
  ∑ᶠ j : ℤ, ((Module.finrank K (M.gradedCohomologyZero ε hw j) : LaurentPolynomial ParityRing) +
    (Module.finrank K (M.gradedCohomologyOne ε hw j) : LaurentPolynomial ParityRing) *
      LaurentPolynomial.C paritySign) * LaurentPolynomial.T j

end GradedMatrixFactorization

namespace GradedMatrixFactorization

open KhovanovRozansky

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] {𝒜 : ℤ → σ} {δ : ℤ} {w : R}
  {K : Type u} [Field K] (ε : R →+* K) (hw : ε w = 0) (M : GradedMatrixFactorization.{v} 𝒜 δ w)

/-- `gdim M = ∑_{j, i} dim H^{i,j}(M) qʲ sⁱ ∈ ℤ[s]/(s² - 1)[q, q⁻¹]` (a `finsum` over `j`), over a
field `K`, along `ε : R → K` onto and killing every element of `𝒜 j` for `j ≠ 0`, as the quotient
by the maximal homogeneous ideal does. It is the source's `gdim M` when the cohomology is
finite-dimensional; otherwise its value is a fallback: an infinite-dimensional `H^{i,j}(M)` counts
`0`; the whole sum is `0` when infinitely many `j` then have a nonzero count. Nothing is claimed
here about the choice of such an `ε`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 46, prose).
Catalogue: qt-def-graded-poincar-dimension-euler-characteristic-of-a-complex. -/
noncomputable def gdim (_hε : ∀ j ≠ 0, ∀ a ∈ 𝒜 j, ε a = 0) (_hs : Function.Surjective ε) :
    LaurentPolynomial ParityRing :=
  M.gradedDim ε hw

/-- `dim M = gdim M |_{q = s = 1}`, for `ε` as in `gdim`. It is the printed dimension when the
cohomology is finite-dimensional (finitely many nonzero `H^{i,j}(M)`, each finite-dimensional);
otherwise the value is a fallback (`0`, or a partial count), and the fallback `0` is also the
genuine dimension of a factorization with zero cohomology.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 46, prose).
Catalogue: qt-def-graded-poincar-dimension-euler-characteristic-of-a-complex. -/
noncomputable def dim (hε : ∀ j ≠ 0, ∀ a ∈ 𝒜 j, ε a = 0) (hs : Function.Surjective ε) : ℤ :=
  LaurentPolynomial.eval₂ parityEval 1 (M.gdim ε hw hε hs)

end GradedMatrixFactorization
