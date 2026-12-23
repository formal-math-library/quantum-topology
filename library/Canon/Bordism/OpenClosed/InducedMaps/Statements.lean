/-
The algebraic data extracted from an open-closed TQFT.
-/
import Canon.Bordism.OpenClosed.InducedMaps
import Canon.Frobenius.NondegenerateTrace
import Canon.RingTheory.Frobenius.Basic

/-!
# The algebraic data of an open-closed TQFT

* `OpenClosedTQFT.exists_algebraicData`: closed states form a commutative Frobenius algebra,
  open states a symmetric one, and the zipper gives a unital algebra map with central values.
-/

open CategoryTheory

universe u

namespace OpenClosedTQFT

open OpenClosedWord

/-- For an open-closed TQFT `Z` with values in vector spaces over a field `k`, the closed states
`Z(S¹)`, with the product, unit and counit of the closed generators, are a commutative Frobenius
algebra, the open states `Z(I)`, with those of the open generators, are a symmetric Frobenius
algebra, and the image of the zipper is a homomorphism of unital algebras with values in the
centre: linear isomorphisms onto a commutative algebra with a Frobenius form and onto an algebra
with a nondegenerate trace carry the induced maps to product, unit and form, and the zipper to
an algebra map with central values.

Catalogue: qt-thm-w-algebraic-data-extracted-from-an-openclosed-2d-t
First proved or stated (we believe): Lazaroiu (2001), On the structure of open-closed topological field theory in two dimensions; Moore–Segal (2006), D-branes and K-theory in 2D topological field theory. -/
theorem exists_algebraicData (k : Type u) [Field k] (Z : OpenClosedTQFT (ModuleCat.{u} k)) :
    ∃ (C : CommFrobeniusAlgebra.{u, u} k) (A : Type u) (_ : Ring A) (_ : Algebra k A)
      (_ : FiniteDimensional k A) (trA : A →ₗ[k] k) (ι : C →ₐ[k] A)
      (φ : Z.obj circle ≃ₗ[k] C) (ψ : Z.obj interval ≃ₗ[k] A),
      Frobenius.IsNondegenerateTrace trA ∧ (∀ (c : C) (a : A), ι c * a = a * ι c) ∧
      (∀ x y, φ (Z.closedMul x y) = φ x * φ y) ∧ φ Z.closedUnit = 1 ∧
      (∀ x, C.form (φ x) = Z.closedCounit x) ∧
      (∀ a b, ψ (Z.openMul a b) = ψ a * ψ b) ∧ ψ Z.openUnit = 1 ∧
      (∀ a, trA (ψ a) = Z.openCounit a) ∧
      ∀ x, ψ (Z.closedToOpen x) = ι (φ x) :=
  sorry

end OpenClosedTQFT
