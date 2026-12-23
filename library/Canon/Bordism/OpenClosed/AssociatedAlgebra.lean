/-
The knowledgeable Frobenius algebra associated to an open-closed TQFT.
-/
import Canon.Bordism.OpenClosed.InducedMaps
import Canon.Frobenius.OpenClosed.KnowledgeableAlgebra
import Canon.Lemmas.OpenClosedTFT.ForgetEquivalence
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# The knowledgeable Frobenius algebra of an open-closed TQFT

An open-closed TQFT in vector spaces gives product, unit and form on its closed and on its open
states and maps between the two in both directions. It has a knowledgeable Frobenius algebra as its
associated algebra when these data are carried to those of the algebra by linear isomorphisms.

## Main definitions

* `OpenClosedTQFT.ofFiniteDimensional`: a theory on all compact oriented one-manifolds with values
  in finite-dimensional spaces, restricted to sequences and read in all vector spaces.
* `OpenClosedTQFT.HasAssociatedAlgebra Z K`: the associated algebra of such a theory `Z` is
  isomorphic to `K`.
-/

open CategoryTheory MonoidalCategory

universe u

noncomputable section

namespace OpenClosedTQFT

open OpenClosedWord

variable {k : Type u} [Field k]

/-- An open-closed TQFT on all compact oriented one-manifolds with values in finite-dimensional
vector spaces, as a TQFT on sequences of circles and intervals with values in vector spaces: its
restriction along the inclusion of the sequences, followed by the inclusion of the
finite-dimensional spaces. -/
def ofFiniteDimensional (Z : BraidedFunctor CompactOrientedCurve (FGModuleCat.{u} k)) :
    OpenClosedTQFT (ModuleCat.{u} k) :=
  ⟨forget ⋙ Z.toFunctor ⋙ ObjectProperty.ι (ModuleCat.isFG k), inferInstance⟩

/-- The knowledgeable Frobenius algebra associated to the open-closed TQFT `Z` is isomorphic to
`K`: linear isomorphisms from the closed and the open states of `Z` onto the algebras of `K` carry
the products, units and forms induced by the generators and the images of the zipper and of the
zipper read backwards to the products, units and forms of `K`, its closed-to-open and its
open-to-closed map.

See more: moore-segal-dbranes-ktheory-2d-tft p.12, lauda-pfeiffer-open-closed-strings p.21
Convention: stated for a given algebra, so that it presupposes no axiom for the data of the theory; as in a knowledgeable Frobenius algebra over a field, the two comultiplications are no separate data, being those determined by the products and the nondegenerate forms. -/
def HasAssociatedAlgebra (Z : BraidedFunctor CompactOrientedCurve (FGModuleCat.{u} k))
    (K : OpenClosed.KnowledgeableAlgebra.{u, u} k) : Prop :=
  let T := ofFiniteDimensional Z
  ∃ (φ : T.obj circle ≃ₗ[k] K.closedAlgebra) (ψ : T.obj interval ≃ₗ[k] K.openAlgebra),
    (∀ x y, φ (T.closedMul x y) = φ x * φ y) ∧ φ T.closedUnit = 1 ∧
      (∀ x, K.closedAlgebra.form (φ x) = T.closedCounit x) ∧
      (∀ a b, ψ (T.openMul a b) = ψ a * ψ b) ∧ ψ T.openUnit = 1 ∧
      (∀ a, K.openCounit (ψ a) = T.openCounit a) ∧
      (∀ x, ψ (T.closedToOpen x) = K.toOpen (φ x)) ∧
      ∀ a, φ ((T.map cozipperHom).hom a) = K.toClosed (ψ a)

end OpenClosedTQFT
