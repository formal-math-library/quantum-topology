import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic

/-!
# Closed images that contain special unitary groups

The density condition of braiding universality: the closure of the image of a unitary
representation contains the special unitary group of its space, and its form for a tensor
product of two representations.

No inner product is carried by the spaces of this file. A representation on a complex vector
space is unitary in a basis when all its matrices in that basis are unitary matrices, that is,
when it preserves the inner product for which the basis is orthonormal; the unitary and the
special unitary group of the space are then the groups of unitary matrices of Mathlib.

* `JonesRep.ClosureContainsSU ρ`: in a basis in which `ρ` is unitary, every special unitary
  matrix is a limit of matrices of operators `ρ g`.
* `JonesRep.ClosureContainsSUTensor ρ₁ ρ₂`: in bases in which `ρ₁` and `ρ₂` are unitary, every
  Kronecker product of two special unitary matrices is a limit of matrices of the diagonal
  action of the group on the tensor product of the two spaces.
-/

namespace JonesRep

/-- The closure of the image of a representation `ρ` of `G` on a complex vector space `V`
contains the special unitary group of `V`. The Hilbert space structure of `V` enters through a
basis: there are a number `m` and a basis of `V` indexed by `Fin m` in which every operator
`ρ g` has a unitary matrix, so that `ρ` preserves the inner product for which this basis is
orthonormal, and every special unitary `m × m` matrix lies in the closure of the set of the
matrices of the operators `ρ g` in this basis.

See more: rowell-wang-math-tqc p.33
Convention: no inner product is fixed on `V`; a basis in which `ρ` is unitary stands for one, and the condition holds in every such basis as soon as it holds in one; a representation that is unitary in no basis does not satisfy it. -/
def ClosureContainsSU {G : Type*} [Monoid G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ∃ (m : ℕ) (b : Module.Basis (Fin m) ℂ V),
    (∀ g : G, LinearMap.toMatrix b b (ρ g) ∈ Matrix.unitaryGroup (Fin m) ℂ) ∧
      ∀ u ∈ Matrix.specialUnitaryGroup (Fin m) ℂ,
        u ∈ closure (Set.range fun g : G => LinearMap.toMatrix b b (ρ g))

/-- For two representations `ρ₁`, `ρ₂` of the same `G` on complex vector spaces `V₁`, `V₂`, the
closure of the image of the diagonal action of `G` on `V₁ ⊗ V₂` contains the tensor products of
the operators of the two special unitary groups. There are bases of `V₁` and of `V₂`, indexed by
`Fin m₁` and `Fin m₂`, in which `ρ₁` and `ρ₂` are unitary, and for all special unitary matrices
`u₁`, `u₂` of the sizes `m₁`, `m₂` the Kronecker product of `u₁` and `u₂` lies in the closure
of the set of the Kronecker products of the matrix of `ρ₁ g` with the matrix of `ρ₂ g`, the
same `g` in both factors.

See more: rowell-stong-wang-classification-mtc p.46
Convention: the Kronecker product of the matrices of `ρ₁ g` and `ρ₂ g` is the matrix, in the product basis, of `g` acting on `V₁ ⊗ V₂` by `ρ₁ g ⊗ ρ₂ g`; Hilbert space structures enter through bases in which `ρ₁` and `ρ₂` are unitary, and every such pair of bases gives the same condition. -/
def ClosureContainsSUTensor {G : Type*} [Monoid G] {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] (ρ₁ : Representation ℂ G V₁)
    (ρ₂ : Representation ℂ G V₂) : Prop :=
  ∃ (m₁ m₂ : ℕ) (b₁ : Module.Basis (Fin m₁) ℂ V₁) (b₂ : Module.Basis (Fin m₂) ℂ V₂),
    (∀ g : G, LinearMap.toMatrix b₁ b₁ (ρ₁ g) ∈ Matrix.unitaryGroup (Fin m₁) ℂ) ∧
    (∀ g : G, LinearMap.toMatrix b₂ b₂ (ρ₂ g) ∈ Matrix.unitaryGroup (Fin m₂) ℂ) ∧
      ∀ u₁ ∈ Matrix.specialUnitaryGroup (Fin m₁) ℂ,
        ∀ u₂ ∈ Matrix.specialUnitaryGroup (Fin m₂) ℂ,
          Matrix.kronecker u₁ u₂ ∈ closure (Set.range fun g : G =>
            Matrix.kronecker (LinearMap.toMatrix b₁ b₁ (ρ₁ g))
              (LinearMap.toMatrix b₂ b₂ (ρ₂ g)))

end JonesRep
