import Canon.Lemmas.DrinfeldCenter.FPdimCatSq
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.Functor

/-!
# Fusion categories with equivalent Drinfeld centres have the same dimension

Over an algebraically closed field of characteristic zero the Drinfeld centre of a fusion
category is a fusion category whose Frobenius–Perron dimension is the square of that of the
category.  So two fusion categories whose centres are tensor equivalent, and in particular
those whose centres are braided equivalent, have the same Frobenius–Perron dimension
(`TensorCat.DrinfeldCenter.FPdimCat_eq_of_isTensorEquivalent`,
`TensorCat.DrinfeldCenter.FPdimCat_eq_of_isBraidedEquivalent`).
-/

open CategoryTheory MonoidalCategory

universe w v₁ v₂ u₁ u₂

namespace TensorCat

namespace DrinfeldCenter

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [IsFusion k D]

/-- Two fusion categories over an algebraically closed field of characteristic zero whose
Drinfeld centres are tensor equivalent have the same Frobenius–Perron dimension: the dimension
of the centre is the square of the dimension of the category, and dimensions are not
negative. -/
theorem FPdimCat_eq_of_isTensorEquivalent
    (h : IsTensorEquivalent k (DrinfeldCenter C) (DrinfeldCenter D)) :
    FPdimCat k C = FPdimCat k D := by
  have hC : IsFusion k (DrinfeldCenter C) := isFusion_of_isFusion_of_charZero k
  have hD : IsFusion k (DrinfeldCenter D) := isFusion_of_isFusion_of_charZero k
  have h1 := TensorCat.FPdimCat_eq_of_isTensorEquivalent k h
  rw [FPdimCat_eq_sq, FPdimCat_eq_sq] at h1
  exact (sq_eq_sq₀ (FrobeniusPerron.FPdimCat_nonneg k) (FrobeniusPerron.FPdimCat_nonneg k)).1 h1

/-- Two fusion categories over an algebraically closed field of characteristic zero whose
Drinfeld centres are braided equivalent have the same Frobenius–Perron dimension. -/
theorem FPdimCat_eq_of_isBraidedEquivalent
    (h : IsBraidedEquivalent k (DrinfeldCenter C) (DrinfeldCenter D)) :
    FPdimCat k C = FPdimCat k D :=
  FPdimCat_eq_of_isTensorEquivalent k h.isTensorEquivalent

end DrinfeldCenter

end TensorCat
