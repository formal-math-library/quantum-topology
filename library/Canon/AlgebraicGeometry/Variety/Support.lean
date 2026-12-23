import Canon.RingTheory.FilteredRing.HilbertSeries
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.RingTheory.Support

noncomputable section

universe u v w

namespace AlgebraicGeometry

/-- An affine variety over a field `k`: a `k`-scheme `f : X ⟶ Spec k` whose underlying scheme is
affine and which is of finite type over `k`, i.e. `X` is (isomorphic to) the zero set in some
affine space `𝔸ᴺ_k` of finitely many polynomials in `N` variables.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.1, unnumbered, p. 80, prose.
Catalogue: rt-def-affine-variety. -/
class IsAffineVariety {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) : Prop
    extends IsAffine X, LocallyOfFiniteType f

end AlgebraicGeometry

namespace MvPolynomial

variable (σ : Type u) (k : Type v) [Field k]

/-- The support `supp(M) = {x ∈ kᵠ | M_x ≠ 0}` of a module `M` over `A = k[X_i : i ∈ σ]`, where
`M_x` is the localisation of `M` at the maximal ideal `m_x` of the point `x`: the points `x` whose
`m_x` lies in Mathlib's `Module.support A M`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 14, prose, unnumbered.
Catalogue: rt-def-support-module. -/
def pointSupport (M : Type w) [AddCommGroup M] [Module (MvPolynomial σ k) M] : Set (σ → k) :=
  {x | pointToPoint (k := k) x ∈ Module.support (MvPolynomial σ k) M}

/-- `x ∈ supp(M)` exactly when the localisation `M_x` of `M` at `m_x = I({x})` is nonzero.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 14, prose, unnumbered.
Catalogue: rt-def-support-module. -/
@[simp]
theorem mem_pointSupport_iff {M : Type w} [AddCommGroup M] [Module (MvPolynomial σ k) M]
    (x : σ → k) : x ∈ pointSupport σ k M ↔
      Nontrivial (LocalizedModule (vanishingIdeal k ({x} : Set (σ → k))).primeCompl M) :=
  Iff.rfl

variable {σ k}

/-- The set of `k`-points of the punctual Hilbert scheme `(𝔸ᵠ)^{[n]}_x` of length `n` at the point
`x ∈ kᵠ`: the ideals `I` of `k[X_i : i ∈ σ]` with `dim_k k[X_i]/I = n` whose subscheme `Spec
k[X_i]/I` is supported at `x` (`m_x^N ⊆ I` for some `N`), i.e. the `n`-dimensional quotient rings
of `k[X_i]` supported at `x`. The source's `(ℂ²)^{[n]}_0` is `σ = Fin 2`, `x = 0`, `k = ℂ`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.2.3, unnumbered (p. 63, prose).
Catalogue: rt-def-punctual-hilbert-scheme. -/
def punctualHilbertPoints (x : σ → k) (n : ℕ) : Set (Ideal (MvPolynomial σ k)) :=
  {I | Module.rank k (MvPolynomial σ k ⧸ I) = n ∧ ∃ N : ℕ, pointIdeal x ^ N ≤ I}

end MvPolynomial
