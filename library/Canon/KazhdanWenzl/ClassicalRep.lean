/-
The representation categories of the complex orthogonal and symplectic groups.
-/
import Canon.RepresentationTheory.PolynomialRep.Monoidal
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The categories `Rep O(N)` and `Rep Sp(N)`

* `TubaWenzl.OrthogonalRep N`: finite-dimensional representations of the group of complex
  orthogonal `N × N` matrices, and `TubaWenzl.OrthogonalRep.vector N`, its vector representation.
* `TubaWenzl.SymplecticRep N`: finite-dimensional representations of the group of complex
  symplectic `2N × 2N` matrices, and `TubaWenzl.SymplecticRep.vector N`, its vector representation.

Both are symmetric monoidal categories over `ℂ`, with the structure of the full subcategories of
Mathlib's `FDRep`.
-/

open CategoryTheory

noncomputable section

namespace TubaWenzl

variable (N : ℕ)

/-! ### The orthogonal group -/

/-- The category **`Rep O(N)`** of finite-dimensional complex representations of the full
orthogonal group: the `N × N` complex matrices `A` with `A * Aᵀ = 1`. The representations are those
of the algebraic group, with matrix coefficients that are polynomials in the entries of the matrix.

See more: tuba-wenzl-braided p.14 -/
def OrthogonalRep : Type 1 :=
  (FDRep.IsPolynomial (Matrix.orthogonalGroup (Fin N) ℂ).subtype).FullSubcategory

instance : Category (OrthogonalRep N) := ObjectProperty.FullSubcategory.category _

instance : Preadditive (OrthogonalRep N) := Preadditive.fullSubcategory _

instance : Linear ℂ (OrthogonalRep N) := Linear.fullSubcategory _

instance : MonoidalCategory (OrthogonalRep N) := ObjectProperty.fullMonoidalSubcategory _

instance : SymmetricCategory (OrthogonalRep N) := ObjectProperty.fullSymmetricSubcategory _

/-- The **vector representation** of `O(N)`, of dimension `N`: a matrix acts on `ℂ ^ N` by
multiplication.

See more: tuba-wenzl-braided p.14 -/
def OrthogonalRep.vector : OrthogonalRep N :=
  ⟨FDRep.vector _, FDRep.isPolynomial_vector _⟩

/-! ### The symplectic group -/

/-- The category **`Rep Sp(N)`** of finite-dimensional complex representations of the symplectic
group of `2N × 2N` complex matrices. The representations are those of the algebraic group, with
matrix coefficients that are polynomials in the entries of the matrix.

See more: tuba-wenzl-braided p.14 -/
def SymplecticRep : Type 1 :=
  (FDRep.IsPolynomial (Matrix.symplecticGroup (Fin N) ℂ).subtype).FullSubcategory

instance : Category (SymplecticRep N) := ObjectProperty.FullSubcategory.category _

instance : Preadditive (SymplecticRep N) := Preadditive.fullSubcategory _

instance : Linear ℂ (SymplecticRep N) := Linear.fullSubcategory _

instance : MonoidalCategory (SymplecticRep N) := ObjectProperty.fullMonoidalSubcategory _

instance : SymmetricCategory (SymplecticRep N) := ObjectProperty.fullSymmetricSubcategory _

/-- The **vector representation** of `Sp(N)`, of dimension `2N`: a matrix acts on `ℂ ^ (2N)` by
multiplication.

See more: tuba-wenzl-braided p.14 -/
def SymplecticRep.vector : SymplecticRep N :=
  ⟨FDRep.vector _, FDRep.isPolynomial_vector _⟩

end TubaWenzl
