/-
Semisimple and unipotent matrices, and semisimple and unipotent points of linear groups.
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Semisimple and unipotent elements

Let `k` be a field with an algebraic closure `Ω`, and let `K` be an intermediate field. A square
matrix with entries in `K` is semisimple when it becomes diagonal after conjugation by an
invertible matrix with entries in `Ω`; it is nilpotent when one of its powers vanishes, which is
Mathlib's `IsNilpotent`; it is unipotent when its difference with the identity matrix is nilpotent.

A group scheme over `k` enters through its points: it is a functor `G` from commutative `k`-algebras
to groups whose underlying functor to sets is corepresentable, as for an affine group scheme. A faithful representation of `G` is an injective morphism from `G` to `GL_n`, a natural
transformation all of whose components are injective; `G` is linear when it has one. A point `g`
of `G` with values in `K` is semisimple, or unipotent, when some faithful representation sends
it to a semisimple, or unipotent, matrix. The image of `g` is invertible, so for `n ≥ 1` it is
never nilpotent.

## Main definitions

* `Matrix.IsSemisimple x`: the matrix `x` is diagonalisable over the algebraic closure.
* `Matrix.GeneralLinearGroup.functor k n`: the functor `R ↦ GL_n(R)` on commutative `k`-algebras.
* `AlgebraicGroup.IsSemisimplePoint G K g`: the point `g` of `G(K)` is semisimple.
* `AlgebraicGroup.IsUnipotentPoint G K g`: the point `g` of `G(K)` is unipotent.
-/

open CategoryTheory

universe u

namespace Matrix

/-- A square matrix `x` with entries in an intermediate field `K` of an algebraic closure `Ω` of
a field `k` is *semisimple* when it is diagonalisable over `Ω`: there is an invertible matrix `g`
with entries in `Ω` such that `g⁻¹ x g` is a diagonal matrix.

A semisimple matrix need not be diagonalisable over `K` itself: a rotation of the rational plane
by a quarter turn is semisimple, with eigenvalues the two square roots of `-1`.

See more: getz-hahn p.9
See more: getz-hahn p.9
Convention: conjugation is by a matrix over the algebraic closure `Ω`, not over `k` or `K`; the field `k` need not be perfect, and the matrices may have any finite index type, the empty one included (the empty matrix is semisimple). -/
def IsSemisimple {k : Type*} [Field k] {Ω : Type*} [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
    {K : IntermediateField k Ω} {n : Type*} [Fintype n] [DecidableEq n] (x : Matrix n n K) :
    Prop :=
  ∃ g : GL n Ω, ((g⁻¹ : GL n Ω) * x.map (algebraMap K Ω) * g : Matrix n n Ω).IsDiag

/-- The general linear group `GL_n` over a commutative ring `k`, through its points: the functor
that sends a commutative `k`-algebra `R` to the group `GL_n(R)` of invertible matrices of size `n`
with entries in `R`, and a homomorphism of `k`-algebras to its action on the entries. -/
def GeneralLinearGroup.functor (k : Type u) [CommRing k] (n : ℕ) :
    CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (GL (Fin n) R)
  map f := GrpCat.ofHom (GeneralLinearGroup.map f.hom.toRingHom)
  map_id _ := by
    ext g
    rfl
  map_comp _ _ := by
    ext g
    rfl

end Matrix

namespace AlgebraicGroup

/-- A point `g` with values in `K` of a linear group `G` over a field `k` is *semisimple* when
`G` is an affine group scheme and some faithful representation of `G` sends it to a semisimple
matrix.

Here `K` is an intermediate field of an algebraic closure `Ω` of `k`. The group `G` is given by
its points, a functor from commutative `k`-algebras to groups. A faithful representation of `G`
of degree `n ≥ 1` is an injective morphism `φ` from `G` to `GL_n`: a natural transformation whose
component at every `k`-algebra is an injective homomorphism of groups. The matrix `φ(g)` has
entries in `K`, and it is to be diagonalisable over `Ω`.

See more: getz-hahn p.9
See more: getz-hahn p.9
Convention: group schemes are the affine ones and the predicate is false for a group-valued functor that is not corepresentable; `k` need not be perfect; "injective" is read on the points with values in every `k`-algebra; the degree is `n + 1 ≥ 1`; a group without faithful representation has no semisimple point; independence of `φ` is not used. -/
def IsSemisimplePoint {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosure k Ω] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (K : IntermediateField k Ω)
    (g : G.obj (CommAlgCat.of k K)) : Prop :=
  (G ⋙ forget GrpCat).IsCorepresentable ∧
    ∃ (n : ℕ) (φ : G ⟶ Matrix.GeneralLinearGroup.functor k (n + 1)),
      (∀ R, Function.Injective (φ.app R).hom) ∧
        (Units.val (α := Matrix (Fin (n + 1)) (Fin (n + 1)) K)
          ((φ.app (CommAlgCat.of k K)).hom g)).IsSemisimple

/-- A point `g` with values in `K` of a linear group `G` over a field `k` is *unipotent* when
`G` is an affine group scheme and some faithful representation `φ` of `G` sends it to a
unipotent matrix: the matrix `φ(g) - 1` is nilpotent.

Here `K` is an intermediate field of an algebraic closure `Ω` of `k`. The group `G` is given by
its points, a functor from commutative `k`-algebras to groups, and a faithful representation of
`G` of degree `n ≥ 1` is an injective morphism from `G` to `GL_n`: a natural transformation whose
component at every `k`-algebra is an injective homomorphism of groups.

See more: getz-hahn p.9
See more: getz-hahn p.9
Convention: group schemes are the affine ones and the predicate is false for a group-valued functor that is not corepresentable; `k` need not be perfect; "injective" is read on the points with values in every `k`-algebra; the degree is `n + 1 ≥ 1`; a group without faithful representation has no unipotent point; independence of `φ` is not used. -/
def IsUnipotentPoint {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosure k Ω] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (K : IntermediateField k Ω)
    (g : G.obj (CommAlgCat.of k K)) : Prop :=
  (G ⋙ forget GrpCat).IsCorepresentable ∧
    ∃ (n : ℕ) (φ : G ⟶ Matrix.GeneralLinearGroup.functor k (n + 1)),
      (∀ R, Function.Injective (φ.app R).hom) ∧
        IsNilpotent (Units.val (α := Matrix (Fin (n + 1)) (Fin (n + 1)) K)
          ((φ.app (CommAlgCat.of k K)).hom g) - 1)

end AlgebraicGroup
