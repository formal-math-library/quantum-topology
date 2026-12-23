import Canon.Cluster.Scattering.MiddleProduct
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The middle cluster algebras

Gross, Hacking, Keel and Kontsevich attach to a cluster variety `A_prin`, `A_t` or `X` its middle
cluster algebra: the vector space whose basis are the theta functions `ϑ_p` for the points `p` of
the set `Θ` of the variety, with the structure constants of theta functions as the coefficients of
the product.  Here it is a commutative algebra with a basis, and the products of
`Cluster.ScatteringDiagram.IsMiddleProductPrin`, `IsMiddleProductA` and `IsMiddleProductX` are its
product in the coordinates of this basis.

## Main definitions

* `FurtherTheorems.ThetaBases.IsMiddleAlgebraPrin`: the middle cluster algebra of `A_prin`.
* `FurtherTheorems.ThetaBases.IsMiddleAlgebraA`: the middle cluster algebra of `A_t`.
* `FurtherTheorems.ThetaBases.IsMiddleAlgebraX`: the middle cluster algebra of `X`.
-/

noncomputable section

open Cluster

namespace FurtherTheorems.ThetaBases

variable {k M : Type*} [Field k] [CommRing M] [Algebra k M]

/-- The product of the algebra `M` in the coordinates of the basis `ϑ`: the image of `u` and `v` is
the family of the coefficients of the product of the elements with the coefficients `u` and `v`. -/
def coordinateProduct {Θ : Type*} (ϑ : Module.Basis Θ k M) :
    (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k) :=
  ((LinearMap.mul k M).compl₁₂ ϑ.repr.symm.toLinearMap ϑ.repr.symm.toLinearMap).compr₂
    ϑ.repr.toLinearMap

variable [CharZero k] {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {d : ι → ℕ+}

/-- The commutative algebra `M` with the basis `ϑ` is the **middle cluster algebra of `A_prin`**,
`mid(A_prin)`: the basis is labelled by the set `Θ` of `A_prin` in `M° ⊕ N`, and the coefficient of
`ϑ_r` in `ϑ_p * ϑ_q` is the structure constant `α(p, q, r)` of theta functions
(`FurtherTheorems.ThetaBases.isMiddleAlgebraPrin_iff`), which is `0` for all `r` outside `Θ`.  Every
seed has such an algebra (`FurtherTheorems.ThetaBases.exists_isMiddleAlgebraPrin`), and it is unique
(`FurtherTheorems.ThetaBases.IsMiddleAlgebraPrin.existsUnique_algEquiv`).

See more: ghkk-canonical-bases-cluster p.68
Convention: `𝔇` is any representative of the cluster diagram with principal coefficients, `k` a field of characteristic `0`. -/
def IsMiddleAlgebraPrin (𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k)
    (h : 𝔇.IsClusterDiagram (Sum.elim d d)) {Θ : Set (ι ⊕ ι → ℤ)} (ϑ : Module.Basis Θ k M) :
    Prop :=
  Θ = {p | dualBasisPoint (Sum.elim d d) p ∈ 𝔇.thetaIndexSet h} ∧
    𝔇.IsMiddleProductPrin h (coordinateProduct ϑ)

/-- The commutative algebra `M` with the basis `ϑ` is the **middle cluster algebra of `A_t`**,
`mid(A_t)`, for a point `t` of the torus `T_M` and a section `m ↦ (m, σ m)` of the projection of
`M° ⊕ N` to `M°`. It is `mid(A_prin) ⊗_{k[N]} k`, where the characters `z ^ n` of `T_M` act on `k`
by their values at `t` (`FurtherTheorems.ThetaBases.isMiddleAlgebraA_iff_tensorProduct`): the basis is
labelled by the set `Θ(A_t)`, the projection to `M°` of the set `Θ` of `A_prin`, and the coefficient
of `ϑ_r` in `ϑ_p * ϑ_q` is the structure constant of `A_t`, which is `0` for all `r` outside
`Θ(A_t)`. At the identity `t` this is `mid(A)`. Every seed has such an algebra
(`FurtherTheorems.ThetaBases.exists_isMiddleAlgebraA`), and it is unique
(`FurtherTheorems.ThetaBases.IsMiddleAlgebraA.existsUnique_algEquiv`).

See more: ghkk-canonical-bases-cluster p.72
See more: ghkk-canonical-bases-cluster p.73
Convention: by default the point `t` is `1` and the section is `p ↦ (p, 0)`; for `A` all sections give the same basis. -/
def IsMiddleAlgebraA (𝔇 : ScatteringDiagram (principalCoefficientMatrix B d) k)
    (h : 𝔇.IsClusterDiagram (Sum.elim d d)) {Θ : Set (ι → ℤ)} (ϑ : Module.Basis Θ k M)
    (t : Representation k (Multiplicative (ι → ℤ)) k := 1) (σ : (ι → ℤ) → ι → ℤ := 0) : Prop :=
  Θ = {p | ∃ n : ι → ℤ, dualBasisPoint (Sum.elim d d) (Sum.elim p n) ∈ 𝔇.thetaIndexSet h} ∧
    𝔇.IsMiddleProductA h (coordinateProduct ϑ) t σ

/-- The commutative algebra `M` with the basis `ϑ` is the **middle cluster algebra of `X`**,
`mid(X)`, for the fixed data with initial seed `s`, the multipliers `d` and a map `p*` with the
matrix `P`. It is the part of `mid(A_prin)` that is invariant under the torus `T_N°`
(`FurtherTheorems.ThetaBases.isMiddleAlgebraX_iff_invariants`): the basis is labelled by the set `Θ(X)`
of the points `n` of `N` whose image of weight `0` in `M° ⊕ N` is in the set `Θ` of `A_prin`, and
the coefficient of `ϑ_c` in `ϑ_a * ϑ_b` is the structure constant of `A_prin` at the images of `a`,
`b` and `c`. Every seed has such an algebra (`FurtherTheorems.ThetaBases.exists_isMiddleAlgebraX`), and
it is unique (`FurtherTheorems.ThetaBases.IsMiddleAlgebraX.existsUnique_algEquiv`).

See more: ghkk-canonical-bases-cluster p.72
Convention: `N` is identified with the points of weight `0` by `n ↦ (-p*(n), -n)`. -/
def IsMiddleAlgebraX (s : CoordinateSeed ι) (hd : ∀ i, s.d i = (d i : ℕ))
    (hex : ∀ i, i ∈ ex ↔ i ∉ s.frozen) (P : Matrix ι ι ℤ)
    (hP : ∀ i j, i ∉ s.frozen ∨ j ∉ s.frozen → (P i j : ℚ) = s.ε j i)
    (𝔇 : ScatteringDiagram (principalCoefficientMatrix
      (Matrix.of fun i (j : ex) => dualBasisPoint d (fun a => P a j) i) d) k)
    (h : 𝔇.IsClusterDiagram (Sum.elim d d)) {Θ : Set (ι → ℤ)} (ϑ : Module.Basis Θ k M) : Prop :=
  Θ = {n | xTropicalPoint s d hd P hP n ∈ 𝔇.thetaIndexSet h} ∧
    ScatteringDiagram.IsMiddleProductX s hd hex P hP 𝔇 h (coordinateProduct ϑ)

end FurtherTheorems.ThetaBases

end
