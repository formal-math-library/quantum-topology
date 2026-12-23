/-
A modular category that is the Drinfeld centre of no fusion category: the semion category.
-/
import Canon.Lemmas.DrinfeldCenter.FPdimCatSq
import Canon.Lemmas.TensorCat.EssSurjFPdim
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.Lemmas.TensorCat.VecG.Semion

/-!
# The semion category is not a Drinfeld centre

The Frobenius–Perron dimension of the Drinfeld centre of a fusion category is the square of
that of the category, and a fusion category with one class of simple objects has dimension
`1`, while every other one has dimension at least `2`.  So no centre has dimension `2`
(`TensorCat.DrinfeldCenter.FPdimCat_ne_two`), and the semion category, a modular category of
dimension `2`, is equivalent to none
(`TensorCat.VecG.not_isTensorEquivalent_drinfeldCenter_semion`).
-/

open CategoryTheory MonoidalCategory groupCohomology groupCohomology.mulAbelianCocycles₃

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k]

/-- A fusion category over an algebraically closed field either has Frobenius–Perron dimension
`1` or has dimension at least `2`: with one class of simple objects that class is the class of
the unit, and otherwise each of the classes contributes at least `1`. -/
theorem FPdimCat_eq_one_or_two_le (A : Type u) [Category.{v} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [IsFusion k A] : FPdimCat k A = 1 ∨ 2 ≤ FPdimCat k A := by
  classical
  rcases Nat.lt_or_ge (rank A) 2 with hr | hr
  · left
    have hfin : Finite (SimpleClass A) := SimpleClass.finite_of_isFiniteAbelian k _
    have hsub : Subsingleton (SimpleClass A) :=
      Finite.card_le_one_iff_subsingleton.1 (Nat.lt_succ_iff.1 hr)
    rw [FPdimCat, finsum_eq_single _ (SimpleClass.unit k A) fun a ha =>
      absurd (Subsingleton.elim a _) ha, FrobeniusPerron.FPdim_unit_out k, one_pow]
  · exact Or.inr ((Nat.ofNat_le_cast.2 hr).trans (rank_le_FPdimCat k))

/-- Over an algebraically closed field of characteristic zero the Drinfeld centre of a fusion
category does not have Frobenius–Perron dimension `2`. -/
theorem DrinfeldCenter.FPdimCat_ne_two [CharZero k] (A : Type u) [Category.{v} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [IsFusion k A] [IsFusion k (DrinfeldCenter A)] : FPdimCat k (DrinfeldCenter A) ≠ 2 := by
  rw [DrinfeldCenter.FPdimCat_eq_sq k]
  intro h
  rcases FPdimCat_eq_one_or_two_le k A with hA | hA
  · rw [hA] at h
    norm_num at h
  · nlinarith

namespace VecG

/-- No fusion category over the complex numbers has Drinfeld centre tensor equivalent to the
semion category, which is modular (`TensorCat.VecG.isModular_semion`). -/
theorem not_isTensorEquivalent_drinfeldCenter_semion (A : Type u) [Category.{v} A] [Preadditive A]
    [Linear ℂ A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear ℂ A]
    [IsFusion ℂ A] :
    ¬ IsTensorEquivalent ℂ (DrinfeldCenter A) (VecG ℂ (toCocycle semion)) := by
  intro h
  have : IsFusion ℂ (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  refine DrinfeldCenter.FPdimCat_ne_two ℂ A ?_
  rw [TensorCat.FPdimCat_eq_of_isTensorEquivalent ℂ h, FPdimCat_eq]
  simp

/-- No fusion category over the complex numbers has Drinfeld centre braided equivalent to the
semion category. -/
theorem not_isBraidedEquivalent_drinfeldCenter_semion (A : Type u) [Category.{v} A]
    [Preadditive A] [Linear ℂ A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear ℂ A]
    [IsFusion ℂ A] :
    ¬ IsBraidedEquivalent ℂ (DrinfeldCenter A) (VecG ℂ (toCocycle semion)) := fun h =>
  not_isTensorEquivalent_drinfeldCenter_semion A h.isTensorEquivalent

end VecG

end TensorCat
