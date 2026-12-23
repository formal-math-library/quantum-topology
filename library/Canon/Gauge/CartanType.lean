/-
The Cartan type of a group of complex matrices.
-/
import Mathlib.Algebra.Lie.SerreConstruction
import Mathlib.Analysis.CStarAlgebra.Matrix
import Canon.Gauge.Connection

/-!
# The Cartan type of a matrix group

Let `G` be a group of complex `n × n` matrices, for instance a compact subgroup of the unitary
group.  Its Lie algebra `Gauge.lieAlgebra G` is a set of matrices, closed under the commutator,
and its complex linear span inside the algebra of all matrices is the complexified Lie algebra
of `G`.  The group has Cartan type `A`, for a Cartan matrix `A`, when this complexified Lie
algebra is isomorphic to the complex Lie algebra with Cartan matrix `A`.

## Main definition

* `Gauge.HasCartanType G A`: the complexified Lie algebra of `G` is isomorphic to the complex
  Lie algebra presented by the generators and relations of Chevalley and Serre for `A`
  (Mathlib's `Matrix.ToLieAlgebra ℂ A`).

## Implementation notes

Matrices carry the operator norm (`Matrix.Norms.L2Operator`), as in `Gauge.chernSimons`.  The
algebra of matrices is not given the structure of a Lie ring; the isomorphism is instead written
as an injective complex-linear map that takes the bracket to the commutator of matrices.
-/

open scoped Matrix.Norms.L2Operator

namespace Gauge

variable {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [DecidableEq ι]

/-- The group `G` of complex matrices has **Cartan type** `A`, where `A` is a Cartan matrix: the
complexified Lie algebra of `G` is isomorphic to the complex Lie algebra with Cartan matrix `A`.

The Lie algebra with Cartan matrix `A` is the one presented by generators `H i`, `E i`, `F i`
and the relations of Chevalley and Serre (`Matrix.ToLieAlgebra ℂ A`); in them
`[H i, E j] = A i j E j`, so that `A i j` is the value of the `j`th simple root on the `i`th
coroot.  The complexified Lie
algebra of `G` is the complex linear span of `Gauge.lieAlgebra G` in the algebra of matrices,
with the commutator as bracket.  The isomorphism is a complex-linear map `φ` from the first to
the matrices which is injective, takes brackets to commutators, and whose image is that span.

For a compact connected group `G` and a Cartan matrix `A` of finite type this says that `G` is
semisimple with Dynkin diagram that of `A`; `G` is simple when moreover `A` is indecomposable.
For a group of unitary matrices the Lie algebra meets its multiple by `i` in zero, so that the
complex span is the complexification.

See more: standard textbooks
Convention: the complexified Lie algebra is the complex span of the Lie algebra in the matrices, its complexification if no `X ≠ 0` has `X` and `i X` in it, as for unitary groups; `A` is any integer matrix, read as `A i j = α_j (H i)` as in Kac and Lusztig (the transpose of Bourbaki's tables); for compact connected `G` and a Cartan matrix `A` of finite type it is the type of Cartan and Killing. -/
def HasCartanType (G : Submonoid (Matrix n n ℂ)) (A : Matrix ι ι ℤ) : Prop :=
  ∃ φ : Matrix.ToLieAlgebra ℂ A →ₗ[ℂ] Matrix n n ℂ,
    (∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) ∧ Function.Injective φ ∧
      (LinearMap.range φ : Set (Matrix n n ℂ)) = Submodule.span ℂ (lieAlgebra G)

end Gauge
