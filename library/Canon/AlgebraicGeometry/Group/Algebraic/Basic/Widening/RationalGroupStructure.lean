import Canon.AlgebraicGeometry.Group.Algebraic.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.NumberTheory.Real.Irrational

universe u

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.RationalGroupWidening

open CategoryTheory

/-- The additive group `𝔾_a` over a field `K`: the functor `R ↦ (R, +)` on `K`-algebras, written
multiplicatively so that it lands in groups. -/
def additive (K : Type u) [Field K] : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Multiplicative R)
  map φ := GrpCat.ofHom (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The polynomial ring `K[X]` corepresents `𝔾_a`: a `K`-algebra map `K[X] → R` is its value at
`X`. -/
def additiveCorep (K : Type u) [Field K] :
    (additive K ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K (Polynomial K)) where
  homEquiv {Y} :=
    { toFun := fun f => (Multiplicative.ofAdd (f.hom Polynomial.X) : Multiplicative Y)
      invFun := fun y =>
        CommAlgCat.ofHom (Polynomial.aeval (Multiplicative.toAdd (y : Multiplicative Y)))
      left_inv := fun f => CommAlgCat.hom_ext (Polynomial.algHom_ext (by simp))
      right_inv := fun y => by simp; rfl }
  homEquiv_comp _ _ := rfl

/-- The additive group is an affine group functor: `K[X]` corepresents it. -/
instance (K : Type u) [Field K] : (additive K ⋙ forget GrpCat).IsCorepresentable :=
  (additiveCorep K).isCorepresentable

/-- The widening at `ℚ → ℝ`: `ℝ` is not algebraically closed, and for `𝔾_a` over `ℝ` with its
`ℚ`-form `𝔾_a/ℚ`, the subgroup of `ℚ`-rational points is not all of `𝔾_a(ℝ)`. -/
theorem widening_rat_real :
    ¬ IsAlgClosed ℝ ∧
      ({ form := additive ℚ, hom := 𝟙 _ } : RationalGroupStructure ℚ
        (CommAlgCat.restrictScalarsToBase ℚ (K := ℝ) ⋙ additive ℚ)).rationalPoints ≠ ⊤ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (-1 : ℝ)
    nlinarith [mul_self_nonneg z]
  · obtain ⟨x, hx⟩ := (Subgroup.eq_top_iff' _).mp h (Multiplicative.ofAdd (Real.sqrt 2))
    exact irrational_sqrt_two ⟨Multiplicative.toAdd x, congrArg Multiplicative.toAdd hx⟩

/-- The printed case: over the algebraic closure of `ℚ`, `𝔾_a` with its `ℚ`-form `𝔾_a/ℚ` and the
identity comparison is a `ℚ`-group. -/
theorem printed_algebraicClosure :
    Nonempty (RationalGroupStructure ℚ
      (CommAlgCat.restrictScalarsToBase ℚ (K := AlgebraicClosure ℚ) ⋙ additive ℚ)) :=
  ⟨{ form := additive ℚ, hom := 𝟙 _ }⟩

end AlgebraicGeometry.AffineGroupScheme.RationalGroupWidening
