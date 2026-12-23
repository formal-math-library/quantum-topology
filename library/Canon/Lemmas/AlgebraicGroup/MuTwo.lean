/-
The group of square roots of unity over the field with two elements.
-/
import Canon.AlgebraicGeometry.Group.Affine.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# The group `μ_2` over `𝔽_2`

The group functor `μ_2` of square roots of unity over the field `𝔽_2` is an affine algebraic
group that is not smooth: its coordinate ring `𝔽_2[X]/(X² - 1)` has the nonzero nilpotent
`X - 1`.

* `SmoothAdditiveExample.muTwo`: the group functor; `muTwoCorep`: its coordinate ring.
* `SmoothAdditiveExample.isAlgebraicGroup_muTwo`, `not_isSmooth_muTwo`: it is an algebraic group
  that is not smooth.
-/

namespace SmoothAdditiveExample

open CategoryTheory Polynomial AlgebraicGeometry.FunctorOfPoints
  AlgebraicGeometry.AffineGroupScheme

section RootsOfUnity

/-- The polynomial `X² - 1` over `𝔽_2`, whose roots in an `𝔽_2`-algebra are the square roots
of unity. -/
noncomputable def sqOneSubOne : (ZMod 2)[X] :=
  X ^ 2 - C 1

/-- The group `μ_2` of square roots of unity over `𝔽_2`: the functor `R ↦ {x ∈ Rˣ : x² = 1}`
on `𝔽_2`-algebras. -/
def muTwo : CommAlgCat.{0} (ZMod 2) ⥤ GrpCat.{0} where
  obj R := GrpCat.of (rootsOfUnity 2 R)
  map φ := GrpCat.ofHom (restrictRootsOfUnity φ.hom 2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The group `μ_2` is commutative: its points are units of a commutative ring. -/
theorem muTwo_mul_comm (R : CommAlgCat.{0} (ZMod 2)) (g h : muTwo.obj R) : g * h = h * g :=
  mul_comm (G := rootsOfUnity 2 R) g h

/-- Evaluating `X² - 1` at an element `x` of an `𝔽_2`-algebra gives `x ^ 2 - 1`. -/
theorem eval₂_sqOneSubOne {Y : Type} [CommRing Y] [Algebra (ZMod 2) Y] (x : Y) :
    eval₂ (algebraMap (ZMod 2) Y) x sqOneSubOne = x ^ 2 - 1 := by
  simp [sqOneSubOne]

/-- `𝔽_2[X]/(X² - 1)` corepresents `μ_2`: a `𝔽_2`-algebra map out of it is the same as the image
of `X`, a square root of unity. -/
noncomputable def muTwoCorep :
    (muTwo ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of (ZMod 2) (AdjoinRoot sqOneSubOne)) where
  homEquiv {Y} :=
    { toFun := fun g => rootsOfUnity.mkOfPowEq (g.hom (AdjoinRoot.root sqOneSubOne)) (by
        have h := AdjoinRoot.aeval_algHom_eq_zero sqOneSubOne g.hom
        rw [aeval_def, eval₂_sqOneSubOne] at h
        exact sub_eq_zero.mp h)
      invFun := fun (ζ : rootsOfUnity 2 Y) => CommAlgCat.ofHom (AdjoinRoot.liftAlgHom
        sqOneSubOne (Algebra.ofId (ZMod 2) Y) ((ζ : Yˣ) : Y) (by
          have hz : ((ζ : Yˣ) : Y) ^ 2 = 1 := (mem_rootsOfUnity' 2 _).mp ζ.prop
          simp [sqOneSubOne, hz]))
      left_inv := fun g => CommAlgCat.hom_ext (AdjoinRoot.algHom_ext (by simp))
      right_inv := fun (ζ : rootsOfUnity 2 Y) => Subtype.ext (Units.ext (by
        simp [AdjoinRoot.liftAlgHom_root])) }
  homEquiv_comp _ _ := Subtype.ext (Units.ext rfl)

/-- `μ_2` is an affine group scheme: `𝔽_2[X]/(X² - 1)` corepresents it. -/
instance : (muTwo ⋙ forget GrpCat).IsCorepresentable :=
  muTwoCorep.isCorepresentable

/-- The ring of functions of `μ_2` is isomorphic to `𝔽_2[X]/(X² - 1)`. -/
noncomputable def muTwoRingEquiv :
    AdjoinRoot sqOneSubOne ≃ₐ[ZMod 2]
      ringOfFunctions (C := CommAlgCat.{0} (ZMod 2)) (muTwo ⋙ forget GrpCat) :=
  CommAlgCat.algEquivOfIso muTwoCorep.isoCoreprX

/-- `μ_2` over `𝔽_2` is an algebraic group: `𝔽_2[X]/(X² - 1)` is finitely generated. -/
theorem isAlgebraicGroup_muTwo : IsAlgebraicGroup (K := ZMod 2) muTwo :=
  Algebra.FiniteType.equiv inferInstance muTwoRingEquiv

/-- In `𝔽_2[X]/(X² - 1)` the class of `X - 1` is a nonzero nilpotent: `(X - 1)² = 0`. -/
theorem not_isReduced_adjoinRoot_sqOneSubOne : ¬ IsReduced (AdjoinRoot sqOneSubOne) := by
  intro hred
  have hmonic : Monic sqOneSubOne := monic_X_pow_sub_C 1 two_ne_zero
  have hne : AdjoinRoot.mk sqOneSubOne (X - C 1) ≠ 0 := by
    refine AdjoinRoot.mk_ne_zero_of_degree_lt hmonic (X_sub_C_ne_zero 1) ?_
    rw [degree_X_sub_C, sqOneSubOne, degree_X_pow_sub_C two_pos]
    decide
  have hroot : AdjoinRoot.root sqOneSubOne ^ 2 = 1 := by
    have h := AdjoinRoot.mk_self (f := sqOneSubOne)
    rw [sqOneSubOne, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_one,
      sub_eq_zero] at h
    exact h
  have htwo : (2 : AdjoinRoot sqOneSubOne) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (AdjoinRoot sqOneSubOne)) 2]
    exact (congrArg (algebraMap (ZMod 2) (AdjoinRoot sqOneSubOne)) rfl).trans (map_zero _)
  have hsq : AdjoinRoot.mk sqOneSubOne (X - C 1) ^ 2 = 0 := by
    rw [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_one]
    linear_combination hroot + (1 - AdjoinRoot.root sqOneSubOne) * htwo
  exact hne (hred.eq_zero _ ⟨2, hsq⟩)

/-- `μ_2` over `𝔽_2` is not smooth: its ring of functions, and so its base change to an
algebraic closure, has a nonzero nilpotent. It is an algebraic group, so only the reducedness
clause fails. -/
theorem not_isSmooth_muTwo : ¬ IsSmooth (K := ZMod 2) muTwo := by
  intro h
  have := h.2
  have hred := Algebra.isReduced_of_isGeometricallyReduced (ZMod 2)
    (A := ringOfFunctions (C := CommAlgCat.{0} (ZMod 2)) (muTwo ⋙ forget GrpCat))
  exact not_isReduced_adjoinRoot_sqOneSubOne (isReduced_of_injective muTwoRingEquiv.toAlgHom
    muTwoRingEquiv.injective)

end RootsOfUnity

end SmoothAdditiveExample
