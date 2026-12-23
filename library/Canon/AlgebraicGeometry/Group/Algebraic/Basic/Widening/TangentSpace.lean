import Canon.AlgebraicGeometry.Group.Algebraic.Basic

universe u

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.TangentSpaceWidening

open CategoryTheory

/-- The additive group `𝔾_a` over a field `K`: the functor `R ↦ (R, +)` on `K`-algebras, written
multiplicatively so that it lands in groups. -/
def additive (K : Type u) [Field K] : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Multiplicative R)
  map φ := GrpCat.ofHom (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Over any field `K`, the tangent vector `a + ε ∈ 𝔾_a(K[ε])` lies in the tangent space of `𝔾_a`
at the point `a ∈ 𝔾_a(K)`. -/
theorem mem_tangentSpaceAt_additive (K : Type u) [Field K] (a : K) :
    (Multiplicative.ofAdd (TrivSqZeroExt.inl a + DualNumber.eps : DualNumber K) :
      tangentBundle (additive K)) ∈
      tangentSpaceAt (additive K) (Multiplicative.ofAdd a) := by
  show Multiplicative.ofAdd (TrivSqZeroExt.fst (TrivSqZeroExt.inl a + DualNumber.eps :
    DualNumber K)) = Multiplicative.ofAdd a
  rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, DualNumber.fst_eps, add_zero]

/-- The widening at `ℚ`: `ℚ` is not algebraically closed (no square root of `-1`), the point
`g = 1` of `𝔾_a(ℚ)` is not the identity of the group, and `1 + ε` lies in `T_g(𝔾_a)`. -/
theorem widening_rat :
    ¬ IsAlgClosed ℚ ∧
      (show (additive ℚ).obj (.of ℚ ℚ) from Multiplicative.ofAdd (1 : ℚ)) ≠ 1 ∧
      (Multiplicative.ofAdd (TrivSqZeroExt.inl 1 + DualNumber.eps : DualNumber ℚ) :
        tangentBundle (additive ℚ)) ∈
        tangentSpaceAt (additive ℚ) (Multiplicative.ofAdd (1 : ℚ)) := by
  refine ⟨fun h => ?_, fun h => ?_, mem_tangentSpaceAt_additive ℚ 1⟩
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (-1 : ℚ)
    nlinarith [mul_self_nonneg z]
  · have h' : Multiplicative.ofAdd (1 : ℚ) = 1 := h
    exact one_ne_zero (congrArg (Multiplicative.toAdd (α := ℚ)) h')

theorem printed_algebraicClosure :
    (Multiplicative.ofAdd (TrivSqZeroExt.inl 1 + DualNumber.eps :
        DualNumber (AlgebraicClosure ℚ)) : tangentBundle (additive (AlgebraicClosure ℚ))) ∈
      tangentSpaceAt (additive (AlgebraicClosure ℚ))
        (Multiplicative.ofAdd (1 : AlgebraicClosure ℚ)) :=
  mem_tangentSpaceAt_additive (AlgebraicClosure ℚ) 1

end AlgebraicGeometry.AffineGroupScheme.TangentSpaceWidening
