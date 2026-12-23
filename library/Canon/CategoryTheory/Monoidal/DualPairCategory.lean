import Canon.CategoryTheory.Monoidal.DualPair
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

universe u

namespace CategoryTheory

open MonoidalCategory
open scoped TensorProduct

/-- The *category of dual pairs* `DP_k` of a field `k`: objects are tuples `(U, V, b, d)` of
`k`-vector spaces with `b : k → U ⊗ V`, `d : V ⊗ U → k` satisfying the Zorro moves, morphisms
are pairs of linear maps `(f, g)` with `d = d' ∘ (g ⊗ f)` and `(f ⊗ g) ∘ b = b'`. It is the
category of dual pairs in the monoidal category `ModuleCat k`, with `U = P.right`, `V = P.left`.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.1,
unnumbered definition (p. 21).
Catalogue: qt-def-category-of-dual-pairs-dp-k. -/
abbrev DualPairCategory (k : Type u) [Field k] : Type (u + 1) :=
  DualPair (ModuleCat.{u} k)

namespace DualPairCategory

variable {k : Type u} [Field k]

/-- The *birth* map `b : k → U ⊗ V` of an object `(U, V, b, d)` of `DP_k`: the coevaluation
`η_ U V` of the dual pair, as a linear map.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.1,
unnumbered definition (p. 21).
Catalogue: qt-def-category-of-dual-pairs-dp-k. -/
def birth (P : DualPairCategory k) : k →ₗ[k] P.right ⊗[k] P.left :=
  (η_ P.right P.left).hom

/-- The *death* map `d : V ⊗ U → k` of an object `(U, V, b, d)` of `DP_k`: the evaluation
`ε_ U V` of the dual pair, as a linear map.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.1,
unnumbered definition (p. 21).
Catalogue: qt-def-category-of-dual-pairs-dp-k. -/
def death (P : DualPairCategory k) : P.left ⊗[k] P.right →ₗ[k] k :=
  (ε_ P.right P.left).hom

/-- The object `(U, V, b, d)` of `DP_k` presented by the source's data: vector spaces `U`, `V`,
linear maps `b : k → U ⊗ V`, `d : V ⊗ U → k`, and the Zorro moves
`(d ⊗ id_V) ∘ (id_V ⊗ b) = id_V` (`hV`) and `(id_U ⊗ d) ∘ (b ⊗ id_U) = id_U` (`hU`), each
written with the associator and unitors of `TensorProduct` made explicit.
See more: Carqueville–Runkel, Introductory lectures on topological quantum field theory, §3.1,
unnumbered definition (p. 21).
Catalogue: qt-def-category-of-dual-pairs-dp-k. -/
def ofZorro (U V : Type u) [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (b : k →ₗ[k] U ⊗[k] V) (d : V ⊗[k] U →ₗ[k] k)
    (hV : d.rTensor V ∘ₗ (TensorProduct.assoc k V U V).symm.toLinearMap ∘ₗ b.lTensor V =
      (TensorProduct.lid k V).symm.toLinearMap ∘ₗ (TensorProduct.rid k V).toLinearMap)
    (hU : d.lTensor U ∘ₗ (TensorProduct.assoc k U V U).toLinearMap ∘ₗ b.rTensor U =
      (TensorProduct.rid k U).symm.toLinearMap ∘ₗ (TensorProduct.lid k U).toLinearMap) :
    DualPairCategory k :=
  DualPair.mk (ModuleCat.of k V) (ModuleCat.of k U)
    { coevaluation' := ModuleCat.ofHom b
      evaluation' := ModuleCat.ofHom d
      coevaluation_evaluation' := ModuleCat.hom_ext hV
      evaluation_coevaluation' := ModuleCat.hom_ext hU }

end DualPairCategory

end CategoryTheory
