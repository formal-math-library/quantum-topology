import Canon.ChainFactorization.CalabiYau.Extended
import Canon.Lemmas.ChainFactorization.OnePointThickening

/-!
# Sequences of intervals valued in the thickened rationals

Every sequence of intervals gets the rationals with a contractible square-zero ideal adjoined, and
sequences are compared by the product.

## Main definitions

* `ChainFactorization.Thickening.intervals`: the functor on sequences of intervals.
-/

universe u

open CategoryTheory
open scoped TensorProduct

namespace ChainFactorization.Thickening

open OnePoint (Triple tripleDeg tripleD tripleMul)

noncomputable section

variable {Λ : Type u}

variable (Λ) in
/-- The same complex at each sequence of intervals. -/
abbrev family : ComplexFamily.{0, 0} ℚ (List (Λ × Λ)) where
  obj _ := ModuleCat.of ℚ Triple
  deg _ := tripleDeg
  decomposition _ := OnePoint.tripleDecomposition
  d _ := tripleD
  d_mem h := OnePoint.thick.d_mem (a := OnePoint.pt) h
  d_d x := OnePoint.thick.d_d (a := OnePoint.pt) x

variable (Λ) in
/-- Sequences are compared by the product. -/
abbrev intervals : IntervalFunctor.{0, u, 0} ℚ Λ where
  toComplexFamily := family Λ
  perm _ := LinearMap.id
  comparison _ _ := TensorProduct.lift tripleMul
  perm_mem {_ _} _ {_ _} h := h
  d_perm _ _ := rfl
  perm_refl _ _ := rfl
  perm_trans _ _ _ := rfl
  comparison_mem hx hy := OnePoint.thick.μ_mem (a := OnePoint.pt) (a' := OnePoint.pt) hx hy
  d_comparison y hx := OnePoint.thick.d_μ (a := OnePoint.pt) (a' := OnePoint.pt) y hx
  comparison_perm _ _ _ _ := rfl
  comparison_assoc _ _ _ x y z :=
    ((one_smul ℚ _).symm.trans
      (OnePoint.thick.μ_assoc (a := OnePoint.pt) (a' := OnePoint.pt) (a'' := OnePoint.pt) x y z) :)
  comparison_symm hx hy :=
    ((one_smul ℚ _).symm.trans
      (OnePoint.thick.μ_braiding (a := OnePoint.pt) (a' := OnePoint.pt) hx hy) :)
  isHomologyIso_comparison _ _ := OnePoint.isHSplit_thick OnePoint.pt OnePoint.pt

end

end ChainFactorization.Thickening
