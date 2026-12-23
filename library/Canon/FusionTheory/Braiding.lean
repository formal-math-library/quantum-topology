/-
Braidings of fusion theories and the topological spin.
-/
import Canon.FusionTheory.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Braided fusion theories and the topological spin

A braiding of a fusion theory `T` says how the counterclockwise exchange of two particles acts
on the spaces of splittings. In the chosen bases it is given by a matrix for each triple of
labels `a b c`, from the basis `T.V a b c` to the basis `T.V b a c`. The matrices are unitary and
satisfy the two hexagon equations, which say that an exchange commutes with splitting. From a
braiding and the quantum dimensions one obtains the topological spin of each label. Fusion
multiplicities are allowed throughout.

## Main definitions

* `FusionTheory.Braiding T`: a braiding of the fusion theory `T`.
* `FusionTheory.topologicalSpin T B a`: the topological spin `θ_a = d_a⁻¹ ∑_c d_c Tr R^{aa}_c`.
-/

open Matrix

namespace FusionTheory

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- A **braiding** of a fusion theory `T`: for labels `a b c` the matrix `R a b c` of the
counterclockwise exchange from the space of splittings of `c` into `a b` to that of `c` into
`b a`, whose entry `R a b c ψ ψ'` is the coefficient of `ψ'` in the image of `ψ`. The matrices
are unitary: the clockwise exchange is the conjugate transpose of the counterclockwise one. They
satisfy the two hexagon equations. For labels `x y z` with total charge `u`, the left tree
`(p, i, j)` of `x y z` is carried to the right tree `(q, k, l)` of `y z x` in two ways: exchange
`x` and `y`, move the brackets, then exchange `x` and `z`; or move the brackets, exchange `x`
with the product `r` of `y z`, and move the brackets again. The first equation says that the two
ways agree when all exchanges are counterclockwise, the second one that they agree when all
exchanges are clockwise.

See more: kitaev-anyons p.81 ; kitaev-anyons p.80
Convention: each exchange is written as a matrix in the orthonormal bases of the fusion theory, its rows indexed by the source basis, as the rows of the F-symbols are. -/
structure Braiding (T : FusionTheory M) where
  /-- The matrix of the counterclockwise exchange on the splittings of `c` into `a` and `b`. -/
  R : ∀ a b c, Matrix (T.V a b c) (T.V b a c) ℂ
  R_mul_conjTranspose : ∀ a b c, R a b c * (R a b c)ᴴ = 1
  conjTranspose_mul_R : ∀ a b c, (R a b c)ᴴ * R a b c = 1
  hexagon : ∀ (x y z u p q : M) (i : T.V x y p) (j : T.V p z u) (k : T.V y q u) (l : T.V z x q),
    ∑ i' : T.V y x p, ∑ m : T.V x z q,
        R x y p i i' * T.F y x z u ⟨p, i', j⟩ ⟨q, k, m⟩ * R x z q m l =
      ∑ r : M, ∑ g : T.V x r u, ∑ h : T.V y z r, ∑ g' : T.V r x u,
        T.F x y z u ⟨p, i, j⟩ ⟨r, g, h⟩ * R x r u g g' * T.F y z x u ⟨r, h, g'⟩ ⟨q, k, l⟩
  hexagon_clockwise : ∀ (x y z u p q : M) (i : T.V x y p) (j : T.V p z u) (k : T.V y q u)
      (l : T.V z x q),
    ∑ i' : T.V y x p, ∑ m : T.V x z q,
        (R y x p)ᴴ i i' * T.F y x z u ⟨p, i', j⟩ ⟨q, k, m⟩ * (R z x q)ᴴ m l =
      ∑ r : M, ∑ g : T.V x r u, ∑ h : T.V y z r, ∑ g' : T.V r x u,
        T.F x y z u ⟨p, i, j⟩ ⟨r, g, h⟩ * (R r x u)ᴴ g g' * T.F y z x u ⟨r, h, g'⟩ ⟨q, k, l⟩

/-- The **topological spin** `θ_a = d_a⁻¹ ∑_c d_c Tr R^{aa}_c` of a label `a` of a fusion theory
with braiding `B`: the sum runs over the labels `c`, `d` are the quantum dimensions, and
`Tr R^{aa}_c` is the trace of the matrix of the exchange of two particles `a` on the space of
splittings of `c` into `a a`, which is `0` when that space is zero. This is `d_a⁻¹` times the
quantum trace of the exchange of two particles `a`.

See more: kitaev-anyons p.82; kitaev-anyons p.82 ; kitaev-anyons p.80 -/
noncomputable def topologicalSpin (T : FusionTheory M) (B : T.Braiding) (a : M) : ℂ :=
  (T.qdim a : ℂ)⁻¹ * ∑ c, (T.qdim c : ℂ) * (B.R a a c).trace

end FusionTheory
