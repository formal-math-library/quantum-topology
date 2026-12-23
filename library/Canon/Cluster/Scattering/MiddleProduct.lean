import Canon.Cluster.Scattering.ClusterChamber
import Canon.Cluster.Scattering.MiddleAlgebra
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.RepresentationTheory.Basic

/-!
# The products of the middle cluster algebras

Gross, Hacking, Keel and Kontsevich take for the middle cluster algebra of `A_prin`, of `A` and of
`X` the free vector space on the set `Θ` of the variety, multiplied by the structure constants of
theta functions.  A subset of this `Θ` that is intrinsically closed under addition, so that no
structure constant of two of its points leads out of it, spans a subalgebra; the theta functions
that are regular on a partial compactification are such a part.  Here the vector space with the
basis `S` is `S →₀ k`, and a bilinear map on it is tested on pairs of basis vectors: it is the
restriction of the product on all of `Θ`, and this product itself if `S` is `Θ`.

The lattices of the three varieties are `M° ⊕ N`, `M°` and `N`.  The first two have the bases dual
to those of `N°`, so that a point is a family of integers, and `Cluster.dualBasisPoint` turns it
into the coordinates of `Cluster.Wall`; the third enters the first by `Cluster.xTropicalPoint`.
The fibre `A_t` of `A_prin` over a point `t` of the torus `T_M` has the lattice of `A`, and a
section of the projection `M° ⊕ N → M°` fixes its theta functions.

## Main definitions

* `Cluster.ScatteringDiagram.IsRestrictedProduct`: the restriction of the product that has given
  structure constants.
* `Cluster.ScatteringDiagram.IsMiddleProductPrin`: the product of `mid(A_prin)`.
* `Cluster.ScatteringDiagram.HasAStructureConstant`: the structure constant of `A_t`, a sum over
  the translations by `N`.
* `Cluster.ScatteringDiagram.IsMiddleProductA`: the product of `mid(A_t)`.
* `Cluster.ScatteringDiagram.IsMiddleProductX`: the product of `mid(X)`.
-/

open Filter Topology

namespace Cluster.ScatteringDiagram

/-- Let `α p q r c` say that `c` is the structure constant at `p`, `q`, `r`.  The bilinear map `mul`
on the vector space with the basis `ϑ_p`, `p ∈ S`, is the restriction of the product on the one with
the basis `ϑ_p`, `p ∈ Θ`: `S` is a part of `Θ`, no constant leads from `S` out of `S`, and those on
`S` are the coefficients of `mul`. -/
def IsRestrictedProduct {L k : Type*} [CommRing k] (Θ : Set L) (α : (p q r : L) → k → Prop)
    {S : Set L} (mul : LinearMap.BilinMap k (S →₀ k) (S →₀ k)) : Prop :=
  S ⊆ Θ ∧ (∀ p q : S, ∀ r ∉ S, α p q r 0) ∧
    ∀ p q r : S, α p q r (mul (Finsupp.single p 1) (Finsupp.single q 1) r)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {d : ι → ℕ+}

/-- The bilinear map `mul` on the vector space with the basis `ϑ_p`, `p ∈ S`, is the product of
the **middle cluster algebra of `A_prin`** on it: the algebra `mid(A_prin)` has the basis `ϑ_p` for
`p` in the set `Θ` of `A_prin`, the coefficient of `ϑ_r` in `ϑ_p * ϑ_q` is the structure constant
`α(p, q, r)`, and `mul` is the restriction of its product to the span of a part `S` of `Θ`, which is
intrinsically closed under addition.  This determines `mul`, and it is the product of `mid(A_prin)`
itself if `S` is all of `Θ`.  There `z ^ n` in `k[N]` acts as the product with `ϑ_(0, n)`; the
algebra `mid` of a partial compactification of `A_prin` has a smaller `S`.  That there is such a
product on `Θ` and that it is associative and commutative are theorems of the source.

See more: ghkk-canonical-bases-cluster p.68
See more: ghkk-canonical-bases-cluster p.58
See more: ghkk-canonical-bases-cluster p.67
Convention: the restriction `S = Θ(A_prin)` is dropped: `S` may be any subset of `Θ(A_prin)` intrinsically closed under addition (Definition 7.3), the source's being the case `S = Θ(A_prin)`, and p.105 has smaller ones; `𝔇` is any representative of the cluster diagram, `k` a field of characteristic `0`. -/
def IsMiddleProductPrin {k : Type*} [Field k] [CharZero k]
    (𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k)
    (h : 𝔇.IsClusterDiagram (Sum.elim d d)) {S : Set (ι ⊕ ι → ℤ)}
    (mul : (S →₀ k) →ₗ[k] (S →₀ k) →ₗ[k] (S →₀ k)) : Prop :=
  IsRestrictedProduct {g | dualBasisPoint (Sum.elim d d) g ∈ 𝔇.thetaIndexSet h}
    (fun p q r => 𝔇.HasStructureConstant (Sum.elim d d) (dualBasisPoint (Sum.elim d d) p)
      (dualBasisPoint (Sum.elim d d) q) (dualBasisPoint (Sum.elim d d) r)) mul

/-- The element `c` is the **structure constant of `A_t`** at `p`, `q`, `r` in `M°`, for a point `t`
of the torus `T_M` and a section `m ↦ (m, σ m)` of the projection `M° ⊕ N → M°`: the constants of
`A_prin` at `(p, σ p)`, `(q, σ q)` and each lift `(r, n)` of `r` exist, pairs of broken lines occur
for finitely many `n` only, and these constants add up to `c` when that at `(r, n)` is multiplied
by the value of `z ^ (n - σ r)` at `t`.  The point `t` is given by these values, which make the
line `k` a representation of `N`.  At the identity, where all of them are `1`, this is the
structure constant of `A`, the same for all sections.

See more: ghkk-canonical-bases-cluster p.73
Convention: by default the point `t` is `1` and the section of the projection `M° ⊕ N → M°` is `p ↦ (p, 0)`; the sum is finite when all but finitely many `n` have no pair of broken lines at general points near `(r, n)`, which by positivity is the same as finitely many non-zero summands. -/
def HasAStructureConstant {k : Type*} [Field k] [CharZero k]
    (𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k)
    (_h : 𝔇.IsClusterDiagram (Sum.elim d d)) (p q r : ι → ℤ) (c : k)
    (t : Representation k (Multiplicative (ι → ℤ)) k := 1)
    (σ : (ι → ℤ) → ι → ℤ := 0) : Prop :=
  ∃ β : (ι → ℤ) →₀ k,
    (∀ n : ι → ℤ, 𝔇.HasStructureConstant (Sum.elim d d)
      (dualBasisPoint (Sum.elim d d) (Sum.elim p (σ p)))
      (dualBasisPoint (Sum.elim d d) (Sum.elim q (σ q)))
      (dualBasisPoint (Sum.elim d d) (Sum.elim r n)) (β n)) ∧
    (∃ F : Finset (ι → ℤ), ∀ n ∉ F,
      ∀ᶠ z in 𝓝 (fun i => (dualBasisPoint (Sum.elim d d) (Sum.elim r n) i : ℝ)),
        LinearIndependent ℚ z → 𝔇.brokenLinePairs (Sum.elim d d) z
          (dualBasisPoint (Sum.elim d d) (Sum.elim p (σ p)))
          (dualBasisPoint (Sum.elim d d) (Sum.elim q (σ q)))
          (dualBasisPoint (Sum.elim d d) (Sum.elim r n)) = ∅) ∧
    (β.sum fun n b => t (.ofAdd (n - σ r)) b) = c

/-- The bilinear map `mul` on the vector space with the basis `ϑ_p`, `p ∈ S`, is the product of
the **middle cluster algebra of `A_t`** on it, for a point `t` of the torus `T_M` and a section
`m ↦ (m, σ m)`: the algebra `mid(A_t)` has the basis `ϑ_p` for `p` in the set `Θ(A_t)`, which is the
projection to `M°` of the set `Θ` of `A_prin` and so consists of the `g` whose lift `(g, 0)` is in
the latter; the coefficient of `ϑ_r` in `ϑ_p * ϑ_q` is the structure constant of `A_t`; and `mul` is
the restriction of its product to the span of a part `S` of `Θ(A_t)`, the product itself if `S` is
all of it.  So `mid(A_t)` is `mid(A_prin)` with the values at `t` put for the characters `z ^ n`.

See more: ghkk-canonical-bases-cluster p.72
See more: ghkk-canonical-bases-cluster p.73
Convention: the restriction `S = Θ(A)` is dropped: `S` may be any subset of `Θ(A)` out of which no structure constant leads, the source's being the case `S = Θ(A)`; by default `t` is `1` and the basis that of the section `p ↦ (p, 0)`, which for `A` is no choice; associativity and commutativity are theorems. -/
def IsMiddleProductA {k : Type*} [Field k] [CharZero k]
    (𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k)
    (h : 𝔇.IsClusterDiagram (Sum.elim d d)) {S : Set (ι → ℤ)}
    (mul : (S →₀ k) →ₗ[k] (S →₀ k) →ₗ[k] (S →₀ k))
    (t : Representation k (Multiplicative (ι → ℤ)) k := 1)
    (σ : (ι → ℤ) → ι → ℤ := 0) : Prop :=
  IsRestrictedProduct {g | dualBasisPoint (Sum.elim d d) (Sum.elim g 0) ∈ 𝔇.thetaIndexSet h}
    (fun p q r c => 𝔇.HasAStructureConstant h p q r c t σ) mul

/-- The bilinear map `mul` on the vector space with the basis `ϑ_n`, `n ∈ S`, is the product of
the **middle cluster algebra of `X`** on it, for the fixed data with initial seed `s`, the
multipliers `d` and a map `p*` with the matrix `P`: the algebra `mid(X)`, the invariant part of
`mid(A_prin)`, has the basis `ϑ_n` for `n` in the set `Θ(X)` of the points of `N` whose image
`ξ^T(n)` of weight `0` is in the set `Θ` of `A_prin`; the coefficient of `ϑ_c` in `ϑ_a * ϑ_b` is the
structure constant of `A_prin` at `ξ^T(a)`, `ξ^T(b)`, `ξ^T(c)`; and `mul` is the restriction of its
product to the span of a part `S` of `Θ(X)`, the product itself if `S` is all of it.

See more: ghkk-canonical-bases-cluster p.72
Convention: the restriction `S = Θ(X)` is dropped: `S` may be any subset of `Θ(X)` out of which no structure constant leads, the source's being the case `S = Θ(X)`; `N` is identified with the points of weight `0` by `ξ^T(n) = (-p*(n), -n)`; associativity and commutativity are theorems. -/
def IsMiddleProductX {k : Type*} [Field k] [CharZero k] (s : CoordinateSeed ι)
    (hd : ∀ i, s.d i = (d i : ℕ))
    (_hex : ∀ i, i ∈ ex ↔ i ∉ s.frozen) (P : Matrix ι ι ℤ)
    (hP : ∀ i j, i ∉ s.frozen ∨ j ∉ s.frozen → (P i j : ℚ) = s.ε j i)
    (𝔇 : ScatteringDiagram (principalCoefficientMatrix
      (Matrix.of fun i (j : ex) => dualBasisPoint d (fun a => P a j) i) d) k)
    (h : 𝔇.IsClusterDiagram (Sum.elim d d)) {S : Set (ι → ℤ)}
    (mul : (S →₀ k) →ₗ[k] (S →₀ k) →ₗ[k] (S →₀ k)) : Prop :=
  IsRestrictedProduct {n | xTropicalPoint s d hd P hP n ∈ 𝔇.thetaIndexSet h}
    (fun a b c => 𝔇.HasStructureConstant (Sum.elim d d) (xTropicalPoint s d hd P hP a)
      (xTropicalPoint s d hd P hP b) (xTropicalPoint s d hd P hP c)) mul

end Cluster.ScatteringDiagram
