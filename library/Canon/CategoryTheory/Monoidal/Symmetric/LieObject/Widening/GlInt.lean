import Canon.CategoryTheory.Monoidal.Symmetric.LieObject
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.LinearAlgebra.Matrix.Notation

open CategoryTheory MonoidalCategory

namespace GlWidening

/-- The integer `2 × 2` matrices as an algebra (monoid) object of `ModuleCat ℤ`, with the
matrix product as multiplication. -/
@[instance_reducible]
noncomputable def matMon : MonObj (ModuleCat.of ℤ (Matrix (Fin 2) (Fin 2) ℤ)) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℤ (Matrix (Fin 2) (Fin 2) ℤ))

attribute [local instance] matMon

/-- The module's commutator bracket of the matrix algebra object is `XY - YX`. -/
theorem commutator_matrix (X Y : Matrix (Fin 2) (Fin 2) ℤ) :
    (MonObj.commutator (ModuleCat.of ℤ (Matrix (Fin 2) (Fin 2) ℤ))).hom (X ⊗ₜ[ℤ] Y) =
      X * Y - Y * X := by
  change LinearMap.mul' ℤ (Matrix (Fin 2) (Fin 2) ℤ) (X ⊗ₜ[ℤ] Y) -
    LinearMap.mul' ℤ (Matrix (Fin 2) (Fin 2) ℤ) (Y ⊗ₜ[ℤ] X) = X * Y - Y * X
  simp

/-- The commutator bracket of the integer matrix algebra is non-zero: `[E, F] = H ≠ 0`. -/
theorem commutator_matrix_ne_zero :
    (MonObj.commutator (ModuleCat.of ℤ (Matrix (Fin 2) (Fin 2) ℤ))).hom
      (!![(0 : ℤ), 1; 0, 0] ⊗ₜ[ℤ] !![(0 : ℤ), 0; 1, 0]) ≠ 0 := by
  rw [commutator_matrix]
  intro h
  have := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 0 0) h
  change _ = (0 : ℤ) at this
  simp at this

/-- The module's `gl` bracket evaluated at the unit object `ℤ` of `ModuleCat ℤ`, which has a
right dual (itself). A degenerate value: `gl` of the unit is the line `ℤ ⊗ ℤ`. -/
noncomputable abbrev glUnit :
    (𝟙_ (ModuleCat.{0} ℤ) ⊗ (𝟙_ (ModuleCat.{0} ℤ))ᘁ) ⊗ (𝟙_ (ModuleCat.{0} ℤ) ⊗
      (𝟙_ (ModuleCat.{0} ℤ))ᘁ) ⟶ 𝟙_ (ModuleCat.{0} ℤ) ⊗ (𝟙_ (ModuleCat.{0} ℤ))ᘁ :=
  glBracket (𝟙_ (ModuleCat.{0} ℤ))

/-- The source's standing assumption fails in abelian groups: in a tensor category over a field
every non-zero endomorphism of the unit object is invertible, while in `ModuleCat ℤ` the
endomorphism `2 · 𝟙` of the unit `ℤ` is non-zero and not an isomorphism. -/
theorem unit_endomorphism_not_invertible :
    ¬ ∀ f : 𝟙_ (ModuleCat.{0} ℤ) ⟶ 𝟙_ (ModuleCat.{0} ℤ), f ≠ 0 → IsIso f := by
  intro h
  have h2 : (2 : ℤ) • 𝟙 (𝟙_ (ModuleCat.{0} ℤ)) ≠ 0 := by
    intro e
    have := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℤ) ⟶ 𝟙_ (ModuleCat.{0} ℤ) =>
      f.hom (1 : ℤ)) e
    simp at this
    change (2 : ℤ) = 0 at this
    omega
  have hi := h _ h2
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective ((2 : ℤ) • 𝟙 (𝟙_ (ModuleCat.{0} ℤ)))).1
    inferInstance (1 : ℤ)
  have hb : ∃ b : ℤ, 2 * b = 1 := ⟨a, ha⟩
  obtain ⟨b, hb⟩ := hb
  omega

end GlWidening
