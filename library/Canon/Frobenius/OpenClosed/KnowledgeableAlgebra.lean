/-
Knowledgeable Frobenius algebras over a field.
-/
import Canon.Frobenius.NondegenerateTrace
import Canon.RingTheory.Frobenius.Basic
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Knowledgeable Frobenius algebras over a field

A knowledgeable Frobenius algebra over a field `k` is a commutative Frobenius algebra `C`, a
symmetric Frobenius algebra `A`, a central unital algebra map `ι : C → A` and its adjoint
`ι* : A → C` for the two forms, subject to the Cardy condition, written here in dual bases of `A`.

## Main definitions

* `OpenClosed.KnowledgeableAlgebra k`: a knowledgeable Frobenius algebra over `k`.
* `OpenClosed.KnowledgeableAlgebra.Iso`: an isomorphism of two of them.
-/

open Module

universe u v

namespace OpenClosed

/-- A knowledgeable Frobenius algebra over a field `k`: a commutative Frobenius algebra of closed
states, a finite-dimensional algebra of open states with a nondegenerate trace, a unital algebra
map from the first to the second with central values and its adjoint for the two forms, such that
for every basis `e` of the open algebra and its dual basis `e'` the composite of the adjoint and
the algebra map is `a ↦ ∑ e j * a * e' j`.

See more: lauda-pfeiffer-open-closed-strings p.7, lauda-pfeiffer-open-closed-strings p.8
See more: moore-segal-dbranes-ktheory-2d-tft p.9
Convention: algebras over a field given by their forms, one boundary label; the coproducts are those determined by the forms. -/
structure KnowledgeableAlgebra (k : Type u) [Field k] : Type max u (v + 1) where
  /-- The algebra of closed states, with its form. -/
  closedAlgebra : CommFrobeniusAlgebra.{u, v} k
  /-- The algebra of open states. -/
  openAlgebra : Type v
  [openRing : Ring openAlgebra]
  [openModule : Algebra k openAlgebra]
  [openFinite : FiniteDimensional k openAlgebra]
  /-- The form on the open algebra. -/
  openCounit : openAlgebra →ₗ[k] k
  /-- The form on the open algebra is a nondegenerate trace. -/
  isNondegenerateTrace : Frobenius.IsNondegenerateTrace openCounit
  /-- The closed-to-open map. -/
  toOpen : closedAlgebra →ₐ[k] openAlgebra
  /-- The closed-to-open map has central values. -/
  central : ∀ (c : closedAlgebra) (a : openAlgebra), toOpen c * a = a * toOpen c
  /-- The open-to-closed map. -/
  toClosed : openAlgebra →ₗ[k] closedAlgebra
  /-- The open-to-closed map is adjoint to the closed-to-open map, which determines it. -/
  adjoint_spec : ∀ (a : openAlgebra) (c : closedAlgebra),
    closedAlgebra.form (toClosed a * c) = openCounit (a * toOpen c)
  /-- The Cardy condition. -/
  cardy : ∀ (n : ℕ) (e e' : Basis (Fin n) k openAlgebra),
    (∀ i j, openCounit (e i * e' j) = if i = j then 1 else 0) →
      ∀ a, toOpen (toClosed a) = ∑ j, e j * a * e' j

namespace KnowledgeableAlgebra

variable {k : Type u} [Field k]

instance (K : KnowledgeableAlgebra.{u, v} k) : Ring K.openAlgebra := K.openRing

instance (K : KnowledgeableAlgebra.{u, v} k) : Algebra k K.openAlgebra := K.openModule

instance (K : KnowledgeableAlgebra.{u, v} k) : FiniteDimensional k K.openAlgebra := K.openFinite

/-- An isomorphism of knowledgeable Frobenius algebras: unital algebra isomorphisms of the closed
and of the open algebras which preserve the forms and commute with the closed-to-open maps. They
then commute with the open-to-closed maps.

See more: lauda-pfeiffer-open-closed-strings p.8 -/
@[ext]
structure Iso (K L : KnowledgeableAlgebra.{u, v} k) where
  /-- The isomorphism of the closed algebras. -/
  closedEquiv : K.closedAlgebra ≃ₐ[k] L.closedAlgebra
  /-- The isomorphism of the open algebras. -/
  openEquiv : K.openAlgebra ≃ₐ[k] L.openAlgebra
  /-- The form on the closed algebra is preserved. -/
  form_closedEquiv : ∀ c, L.closedAlgebra.form (closedEquiv c) = K.closedAlgebra.form c
  /-- The form on the open algebra is preserved. -/
  openCounit_openEquiv : ∀ a, L.openCounit (openEquiv a) = K.openCounit a
  /-- The closed-to-open maps are respected. -/
  toOpen_comm : ∀ c, openEquiv (K.toOpen c) = L.toOpen (closedEquiv c)

end KnowledgeableAlgebra

end OpenClosed
