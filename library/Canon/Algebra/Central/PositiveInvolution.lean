import Canon.Algebra.Central.Involution
import Mathlib.LinearAlgebra.Trace

open Module

namespace LinearMap.BilinForm

variable {k V : Type*} (B : Type*) [CommRing k] [AddCommGroup V] [Module k V] [Ring B]
  [StarRing B] [Module B V]

/-- A `k`-bilinear form `ψ` on a module `V` over an algebra with involution `(B, σ)` is
*balanced* if `ψ (σ b • u) v = ψ u (b • v)` for all `b : B` and `u v : V`; equivalently
(replace `b` by `σ b`) `ψ (b • u) v = ψ u (σ b • v)`, the relation of a symplectic
`(B, σ)`-module without skew-symmetry. No compatibility of the `k`- and `B`-actions is built in;
statements carry `IsScalarTower k B V`.

See more: Milne, Introduction to Shimura varieties, §8, p. 81, prose (below eq. 45).
Catalogue: nt-def-b-balanced-bilinear-form. -/
def IsBalanced (ψ : LinearMap.BilinForm k V) : Prop :=
  ∀ (b : B) (u v : V), ψ (star b • u) v = ψ u (b • v)

/-- A *hermitian form* on a module `V` over a (semisimple, real) algebra with involution
`(B, σ)`: a `k`-bilinear form on `V` that is symmetric and `B`-balanced. For `B = ℂ` with complex
conjugation these are the real parts `Re ∘ φ` (half of `Tr_{ℂ/ℝ} ∘ φ`) of the hermitian forms `φ`
of complex linear algebra. Semisimplicity of `B` and `k = ℝ` are hypotheses of the statements.

See more: Milne, Introduction to Shimura varieties, §8, p. 84, prose (Algebras with positive
involution).
See more: Kottwitz, Points on some Shimura varieties over finite fields (JAMS 1992), §2, unnumbered.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, p. 325, prose (before
Proposition 8.10).
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, p. 325, prose.
See more: Kottwitz, Points on some Shimura varieties over finite fields (JAMS 1992), §2, unnumbered.
Catalogue: nt-def-hermitian-form-on-a-module-over-a-semisimple-real-algebra-wi. -/
structure IsBalancedHermitian (ψ : LinearMap.BilinForm k V) : Prop where
  /-- `ψ` is symmetric. -/
  isSymm : ψ.IsSymm
  /-- `ψ` is `B`-balanced. -/
  isBalanced : ψ.IsBalanced B

/-- A hermitian form `ψ` on `V` with respect to `(B, σ)` is *positive-definite* if `ψ v v > 0`
for every nonzero `v`. On the zero module every hermitian form (namely `0`) is positive-definite.

See more: Milne, Introduction to Shimura varieties, §8, p. 84, prose (Algebras with positive
involution).
See more: Kottwitz, Points on some Shimura varieties over finite fields (JAMS 1992), §2, unnumbered.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, p. 325, prose (before
Proposition 8.10).
Catalogue: nt-def-hermitian-form-on-a-module-over-a-semisimple-real-algebra-wi. -/
def IsPosDefHermitian [PartialOrder k] (ψ : LinearMap.BilinForm k V) : Prop :=
  ψ.IsBalancedHermitian B ∧ ∀ v : V, v ≠ 0 → 0 < ψ v v

end LinearMap.BilinForm

/-- An involution `σ` (`star`) of an algebra `B` over an ordered ring `k` (Milne: `k = ℚ`,
`B` semisimple) is *positive* if it is `k`-linear (fixes the scalars; automatic for `k = ℚ`) and
`Tr_{B/k}(σ(b) b) > 0` for every nonzero `b`, where `Tr_{B/k}` is the trace of left
multiplication. For `k = ℝ` this is condition (c) of Milne's Proposition 8.10. Positivity for the
regular trace and for the reduced trace agree (`Tr = Σ dᵢ · Trdᵢ` over the simple factors, which a
positive involution preserves). If `B` is not finite over `k` the trace is `0` and only `B = 0`
qualifies; the zero algebra has a (unique, positive) involution.

See more: Milne, Introduction to Shimura varieties, §8, p. 86, prose.
Catalogue: nt-def-positive-involution-2. -/
def IsPositiveInvolution (k B : Type*) [CommRing k] [PartialOrder k] [Ring B] [Algebra k B]
    [StarRing B] : Prop :=
  (∀ c : k, star (algebraMap k B c) = algebraMap k B c) ∧
    ∀ b : B, b ≠ 0 → 0 < LinearMap.trace k B (LinearMap.mulLeft k (star b * b))

variable (k B V : Type*) [Field k] [Ring B] [Algebra k B] [AddCommGroup V] [Module k V]
  [Module B V] [IsScalarTower k B V]

/-- The *reduced dimension* `m = dim_F V / [B : F]^{1/2}` of a module `V` over a simple
`k`-algebra `B` with centre `F`, computed from `k`-dimensions as
`(dim_k V / dim_k F) / √(dim_k B / dim_k F)`. For `B` central simple of degree `d` over `F` and
`V` finite-dimensional this is exact (`dim_k V = m · d · [F:k]`); the zero module has `m = 0`.
Truncating divisions give junk values off these hypotheses, which statements carry.

See more: Milne, Introduction to Shimura varieties, Remark 8.8.
See more: Milne, Introduction to Shimura varieties, §8, p. 82, prose.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, p. 325, Remark 8.8.
Catalogue: nt-not-reduced-dimension.
Catalogue: nt-def-type-b-type-d-albert-classification. -/
noncomputable def Module.reducedDim : ℕ :=
  finrank k V / finrank k (Subalgebra.center k B) /
    Nat.sqrt (finrank k B / finrank k (Subalgebra.center k B))

variable [StarRing B]

/-- Type (B): `(B, σ)` is of type (BD) and the `B`-module `V` has odd reduced dimension `m`.
These are the cases whose groups are not part of a Shimura datum.

See more: Milne, Introduction to Shimura varieties, Remark 8.8.
Catalogue: nt-def-type-b-type-d-albert-classification. -/
def IsOfAlbertTypeB : Prop :=
  IsOfAlbertType k B .BD ∧ Odd (Module.reducedDim k B V)

/-- Type (D): `(B, σ)` is of type (BD) and the `B`-module `V` has even reduced dimension `m`
(including `V = 0`, `m = 0`).

See more: Milne, Introduction to Shimura varieties, Remark 8.8.
Catalogue: nt-def-type-b-type-d-albert-classification. -/
def IsOfAlbertTypeD : Prop :=
  IsOfAlbertType k B .BD ∧ Even (Module.reducedDim k B V)

/-- Type (Aeven): `(B, σ)` is of type (A) and the `B`-module `V` has even reduced dimension `m`
(including `V = 0`, `m = 0`).

See more: Milne, Introduction to Shimura varieties, §8, p. 88, prose (before Proposition 8.19).
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, p. 327-328, prose.
Catalogue: nt-def-types-a-even-and-a-odd-of-a-pel-datum. -/
def IsOfAlbertTypeAEven : Prop :=
  IsOfAlbertType k B .A ∧ Even (Module.reducedDim k B V)

/-- Type (Aodd): `(B, σ)` is of type (A) and the `B`-module `V` has odd reduced dimension `m`.

See more: Milne, Introduction to Shimura varieties, §8, p. 88, prose (before Proposition 8.19).
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, p. 327-328, prose.
Catalogue: nt-def-types-a-even-and-a-odd-of-a-pel-datum. -/
def IsOfAlbertTypeAOdd : Prop :=
  IsOfAlbertType k B .A ∧ Odd (Module.reducedDim k B V)
