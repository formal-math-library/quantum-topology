/-
Proof that an open-closed TQFT carries two Frobenius algebras joined by a central map.
-/
import Canon.Bordism.OpenClosed.InducedMaps.Statements
import Canon.Lemmas.OpenClosedTFT.GeneratedData
import Canon.Lemmas.OpenClosedTFT.Relations.WordGenerators

/-!
# The algebraic data of an open-closed TQFT

The generators of `2Cob^ext` satisfy the relations of a knowledgeable Frobenius object, so their
images under a TQFT in vector spaces give the algebras and the central map.

## Main results

* `OpenClosedTQFT.exists_algebraicData_proved`.
-/

open CategoryTheory

universe u

namespace OpenClosedTQFT

open OpenClosedWord

/-- The images of the generators give the algebraic data.

Route: Lauda–Pfeiffer's Proposition 3.10 is `OpenClosedWord.PlanarGenerators.knowledgeable`, and
its image under the functor is read in vector spaces by
`OpenClosedTQFT.IsGeneratedBy.algebraicData`. Departure: the relations between cobordisms are
proved by comparing the data of marked surfaces (`OpenClosedWord.eq_of_hasData`) rather than by
exhibiting diffeomorphisms. -/
theorem exists_algebraicData_proved (k : Type u) [Field k]
    (Z : OpenClosedTQFT (ModuleCat.{u} k)) :
    ∃ (C : CommFrobeniusAlgebra.{u, u} k) (A : Type u) (_ : Ring A) (_ : Algebra k A)
      (_ : FiniteDimensional k A) (trA : A →ₗ[k] k) (ι : C →ₐ[k] A)
      (φ : Z.obj circle ≃ₗ[k] C) (ψ : Z.obj interval ≃ₗ[k] A),
      Frobenius.IsNondegenerateTrace trA ∧ (∀ (c : C) (a : A), ι c * a = a * ι c) ∧
      (∀ x y, φ (Z.closedMul x y) = φ x * φ y) ∧ φ Z.closedUnit = 1 ∧
      (∀ x, C.form (φ x) = Z.closedCounit x) ∧
      (∀ a b, ψ (Z.openMul a b) = ψ a * ψ b) ∧ ψ Z.openUnit = 1 ∧
      (∀ a, trA (ψ a) = Z.openCounit a) ∧
      ∀ x, ψ (Z.closedToOpen x) = ι (φ x) :=
  (planarGenerators.isGeneratedBy rfl rfl rfl rfl rfl rfl rfl).algebraicData Z

end OpenClosedTQFT
