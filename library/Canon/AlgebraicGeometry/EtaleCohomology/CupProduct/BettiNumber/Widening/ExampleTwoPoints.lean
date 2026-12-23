import Canon.AlgebraicGeometry.EtaleCohomology.CupProduct.BettiNumber
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Homology.AlternatingConst
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

open CategoryTheory Limits

noncomputable section

namespace BettiNumberExample

/-- The dual `Hom(-, ℚ)` on `ℚ`-vector spaces, the functor by which singular cochains are built
from singular chains. -/
abbrev dualQ : (ModuleCat.{0} ℚ)ᵒᵖ ⥤ ModuleCat.{0} ℚ :=
  (linearYoneda ℚ (ModuleCat.{0} ℚ)).obj (.of ℚ ℚ)

variable (X : Type) [TopologicalSpace X] [DiscreteTopology X] [Fintype X]

open AlgebraicTopology in
/-- For a finite discrete space `X`, the singular cochain complex `Hom(C_•(X; ℚ), ℚ)` is the
dual of the complex `ℚ^X ←0- ℚ^X ←1- ℚ^X ←0- ⋯`: every singular simplex is constant. -/
def cochainIso :
    TopCat.singularCochainComplex ℚ (ModuleCat.of ℚ ℚ) (TopCat.of X) ≅
    (dualQ.mapHomologicalComplex _).obj
      (ChainComplex.alternatingConst.obj (ModuleCat.of ℚ (X → ℚ))).op :=
  (dualQ.mapHomologicalComplex _).mapIso
    ((HomologicalComplex.opFunctor _ _).mapIso
      (singularChainComplexFunctorIsoOfTotallyDisconnectedSpace (ModuleCat.{0} ℚ)
        (.of ℚ ℚ) (TopCat.of X) ≪≫
          ChainComplex.alternatingConst.mapIso
            ((biproduct.isoCoproduct fun _ : X => ModuleCat.of ℚ ℚ).symm ≪≫
              ModuleCat.biproductIsoPi fun _ : X => ModuleCat.of ℚ ℚ)).symm.op)

/-- The zeroth Betti number of a finite discrete space is its number of points:
`β⁰(X) = dim_ℚ H⁰(X; ℚ) = dim_ℚ ℚ^X = #X`. -/
theorem bettiNumber_zero_of_discrete :
    TopCat.bettiNumber (TopCat.of X) 0 = Fintype.card X := by
  set K := (dualQ.mapHomologicalComplex _).obj
    (ChainComplex.alternatingConst.obj (ModuleCat.of ℚ (X → ℚ))).op
  have hd : K.d 0 1 = 0 := by
    change dualQ.map ((ChainComplex.alternatingConst.obj _).d 1 0).op = 0
    rw [show (ChainComplex.alternatingConst.obj (ModuleCat.of ℚ (X → ℚ))).d 1 0 = 0
      from rfl, op_zero, Functor.map_zero]
  have h₁ := K.isIso_homologyπ 0 0
    ((ComplexShape.down ℕ).symm.prev_eq_self' 0 fun k hk => Nat.succ_ne_zero k hk)
    (K.shape 0 0 (Nat.succ_ne_zero 0))
  have h₂ := K.isIso_iCycles 0 1
    (ComplexShape.next_eq' (ComplexShape.down ℕ).symm
      (show (ComplexShape.down ℕ).symm.Rel 0 1 from rfl)) hd
  let e : K.homology 0 ≅ K.X 0 := (asIso (K.homologyπ 0)).symm ≪≫ asIso (K.iCycles 0)
  let e' := (HomologicalComplex.homologyFunctor _ _ 0).mapIso (cochainIso X) ≪≫ e
  refine e'.toLinearEquiv.finrank_eq.trans ?_
  change Module.finrank ℚ (ModuleCat.of ℚ (X → ℚ) ⟶ ModuleCat.of ℚ ℚ) = _
  rw [(ModuleCat.homLinearEquiv (S := ℚ)).finrank_eq, Module.finrank_linearMap,
    Module.finrank_self, Module.finrank_fintype_fun_eq_card, mul_one]

/-- The first Betti number of a finite discrete space vanishes: in the complex
`ℚ^X ←0- ℚ^X ←1- ℚ^X`, every `1`-cocycle is a coboundary. -/
theorem bettiNumber_one_of_discrete : TopCat.bettiNumber (TopCat.of X) 1 = 0 := by
  have hA (W : ModuleCat.{0} ℚ) :
      ((dualQ.mapHomologicalComplex _).obj
        (ChainComplex.alternatingConst.obj W).op).ExactAt 1 := by
    have e10 : (ChainComplex.alternatingConst.obj W).d 1 0 = 0 :=
      rfl
    have e21 : (ChainComplex.alternatingConst.obj W).d 2 1 = 𝟙 W :=
      rfl
    have : IsIso ((ChainComplex.alternatingConst.obj W).d 2 1) := by
      rw [e21]
      exact IsIso.id W
    rw [HomologicalComplex.exactAt_iff' _ 0 1 2
      (ComplexShape.prev_eq' (ComplexShape.down ℕ).symm
        (show (ComplexShape.down ℕ).symm.Rel 0 1 from rfl))
      (ComplexShape.next_eq' (ComplexShape.down ℕ).symm
        (show (ComplexShape.down ℕ).symm.Rel 1 2 from rfl))]
    refine (ShortComplex.exact_iff_mono _ ?_).2 ?_
    · change dualQ.map ((ChainComplex.alternatingConst.obj W).d 1 0).op = 0
      rw [e10, op_zero, Functor.map_zero]
    · change Mono (dualQ.map ((ChainComplex.alternatingConst.obj W).d 2 1).op)
      infer_instance
  have hK : (TopCat.singularCochainComplex ℚ (ModuleCat.of ℚ ℚ) (TopCat.of X)).ExactAt 1 :=
    (hA _).of_iso (cochainIso X).symm
  have := ModuleCat.subsingleton_of_isZero hK.isZero_homology
  exact Module.finrank_zero_of_subsingleton

/-- The two-point discrete space `{0, 1}` has two path components: `β⁰ = 2`. -/
theorem bettiNumber_bool_zero : TopCat.bettiNumber (TopCat.of Bool) 0 = 2 := by
  rw [bettiNumber_zero_of_discrete, Fintype.card_bool]

/-- The two-point discrete space `{0, 1}` has no first rational cohomology: `β¹ = 0`. -/
theorem bettiNumber_bool_one : TopCat.bettiNumber (TopCat.of Bool) 1 = 0 :=
  bettiNumber_one_of_discrete Bool

/-- The point has `β⁰ = 1`, read off the same formula. -/
theorem bettiNumber_unit_zero : TopCat.bettiNumber (TopCat.of Unit) 0 = 1 := by
  rw [bettiNumber_zero_of_discrete, Fintype.card_unit]

/-- Non-degeneracy: the Betti number tells the two-point space from the point, and the two
degrees of the two-point space apart (`β⁰ = 2 ≠ 0 = β¹`). -/
theorem bettiNumber_bool_ne :
    TopCat.bettiNumber (TopCat.of Bool) 0 ≠ TopCat.bettiNumber (TopCat.of Unit) 0 ∧
      TopCat.bettiNumber (TopCat.of Bool) 0 ≠ TopCat.bettiNumber (TopCat.of Bool) 1 := by
  rw [bettiNumber_bool_zero, bettiNumber_unit_zero, bettiNumber_bool_one]
  exact ⟨by decide, by decide⟩

/-- A three-point discrete space has `β⁰ = 3`: the value grows with the number of points. -/
theorem bettiNumber_fin_three_zero : TopCat.bettiNumber (TopCat.of (Fin 3)) 0 = 3 := by
  rw [bettiNumber_zero_of_discrete, Fintype.card_fin]

end BettiNumberExample
