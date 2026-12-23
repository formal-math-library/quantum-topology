/-
Matrices as a dagger category.
-/
import Canon.CategoryTheory.Monoidal.Rigid.Conjugate
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The category of complex matrices

The finite-dimensional Hilbert spaces `ℂ^ι` with matrices as morphisms and the conjugate transpose
as dagger, for the tests of C*-categories.
-/

noncomputable section

namespace CategoryTheory.CompactQuantumGroupSanity

open scoped Matrix

/-- An object of `Mat`, a finite-dimensional Hilbert space `ℂ^ι` given by its orthonormal
basis `ι`. -/
structure FH where
  /-- The orthonormal basis. -/
  ι : Type
  /-- The basis is finite. -/
  [fintype : Fintype ι]
  /-- The basis has decidable equality. -/
  [decEq : DecidableEq ι]

/-- The basis is finite. -/
instance FH.instFintype (X : FH) : Fintype X.ι := X.fintype

/-- The basis has decidable equality. -/
instance FH.instDecidableEq (X : FH) : DecidableEq X.ι := X.decEq

/-- A morphism `ℂ^X → ℂ^Y` is a `Y × X` matrix; composition multiplies matrices. -/
instance FH.categoryStruct : CategoryStruct FH where
  Hom X Y := Matrix Y.ι X.ι ℂ
  id X := (1 : Matrix X.ι X.ι ℂ)
  comp f g := (g : Matrix _ _ ℂ) * (f : Matrix _ _ ℂ)

namespace FH

/-- The matrix of a morphism. -/
def m {X Y : FH} (f : X ⟶ Y) : Matrix Y.ι X.ι ℂ := f

/-- The morphism of a matrix. -/
def ofM {X Y : FH} (A : Matrix Y.ι X.ι ℂ) : X ⟶ Y := A

theorem hom_ext {X Y : FH} {f g : X ⟶ Y} (h : m f = m g) : f = g := h

@[simp] theorem m_ofM {X Y : FH} (A : Matrix Y.ι X.ι ℂ) : m (ofM (X := X) (Y := Y) A) = A := rfl
@[simp] theorem m_id (X : FH) : m (𝟙 X) = 1 := rfl
@[simp] theorem m_comp {X Y Z : FH} (f : X ⟶ Y) (g : Y ⟶ Z) : m (f ≫ g) = m g * m f := rfl

/-- `Mat` is a category. -/
instance category : Category FH where
  id_comp f := hom_ext (by simp)
  comp_id f := hom_ext (by simp)
  assoc f g h := hom_ext (by simp [Matrix.mul_assoc])

/-- The hom spaces are abelian groups of matrices. -/
instance preadditive : Preadditive FH where
  homGroup X Y := inferInstanceAs (AddCommGroup (Matrix Y.ι X.ι ℂ))
  add_comp _ _ _ f f' g := hom_ext (Matrix.mul_add (m g) (m f) (m f'))
  comp_add _ _ _ f g g' := hom_ext (Matrix.add_mul (m g) (m g') (m f))

@[simp] theorem m_add {X Y : FH} (f g : X ⟶ Y) : m (f + g) = m f + m g := rfl
@[simp] theorem m_sub {X Y : FH} (f g : X ⟶ Y) : m (f - g) = m f - m g := rfl

/-- The hom spaces are complex vector spaces of matrices. -/
instance linear : Linear ℂ FH where
  homModule X Y := inferInstanceAs (Module ℂ (Matrix Y.ι X.ι ℂ))
  smul_comp _ _ _ c f g := hom_ext (Matrix.mul_smul (m g) c (m f))
  comp_smul _ _ _ f c g := hom_ext (Matrix.smul_mul c (m g) (m f))

@[simp] theorem m_smul {X Y : FH} (c : ℂ) (f : X ⟶ Y) : m (c • f) = c • m f := rfl

/-- The dagger is the conjugate transpose. -/
instance dagger : DaggerCategory FH where
  dagger f := ofM (m f)ᴴ
  dagger_id X := hom_ext (by simp)
  dagger_comp f g := hom_ext (by simp [Matrix.conjTranspose_mul])
  dagger_dagger f := hom_ext (by simp)

@[simp] theorem m_dagger {X Y : FH} (f : X ⟶ Y) : m f† = (m f)ᴴ := rfl

end FH

end CategoryTheory.CompactQuantumGroupSanity

end
