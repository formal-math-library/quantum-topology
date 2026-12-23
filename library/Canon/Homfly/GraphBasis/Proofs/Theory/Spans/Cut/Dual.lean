/-
Families of coupons that cut a circle of Kirby colour round a row.
-/
import Canon.Bridge.Proofs.CGP.SlicedExpression
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.RowDual
import Canon.Other.Proofs.Lemmas.Category.Modular.Encircling
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Encircling.Diagram

/-!
# Families that cut a circle of Kirby colour

Around the line of a row the loop in the Kirby colour is the dimension of the category times the
canonical element of the morphisms from the unit, so a basis and its trace dual cut the circle.

## Main results

* `SkeinStructure.GraphBasis.exists_cutFamily`
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle Canon.Skein.RibbonLevel DGGPR.Spanning DGGPR.SphereSum
open RibbonSkein.OtherBridge (labelArrow labelColour lineObjIso)
open Lyubashenko.Contraction (lineObj)

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [IsModularCategory k C]
  [Fintype (Canon.SimpleClass C)] [∀ s : Canon.SimpleClass C, HasScalarEnd_o k s.rep]

/-- **Cutting families.**  Every row has families of morphisms from and to the unit which, on its
line, cut a circle of Kirby colour round it and of which the first spans with coefficients read
by the second. -/
theorem exists_cutFamily (row : List (C × Bool)) :
    ∃ (n : ℕ) (x : Fin n → (𝟙_ C ⟶ rowObj row)) (y : Fin n → (rowObj row ⟶ 𝟙_ C))
      (x' : Fin n → (𝟙_ C ⟶ lineObj row)) (y' : Fin n → (lineObj row ⟶ 𝟙_ C)),
      (∀ j, labelArrow (⟨[], row, x' j⟩ : CouponLabel C (CouponColour C)) = Arrow.mk (x j)) ∧
      (∀ j, labelArrow (⟨row, [], y' j⟩ : CouponLabel C (CouponColour C)) = Arrow.mk (y j)) ∧
      (∀ v, v = ∑ j, endScalar k (x' j ≫ v) • y' j) ∧
      ∑ a : Canon.SimpleClass C, qdim k a.rep •
          (SlicedTangle.encircling (Coupon := CouponColour C) true row a.rep).eval _root_.id
            (fun _ _ f => f) = sphericalDim k C • ∑ j, y' j ≫ x' j := by
  classical
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have : Module.Finite k (𝟙_ C ⟶ lineObj row) :=
    IsMultifusionCategory.finiteDimensional_hom _ _
  set e : rowObj row ≅ lineObj row := eqToIso (rowObj_eq_lineObj row) ≪≫ lineObjIso row with he
  let b := Module.finBasis k (𝟙_ C ⟶ lineObj row)
  refine ⟨_, fun j => b j ≫ e.inv, fun j => e.hom ≫ StateSum.traceDual b j, fun j => b j,
    fun j => StateSum.traceDual b j, fun j => ?_, fun j => ?_, fun v => ?_, ?_⟩
  · refine Arrow.ext rfl (rowObj_eq_lineObj row).symm ?_
    change 𝟙 _ ≫ b j ≫ (lineObjIso row).inv = 𝟙 _ ≫ (b j ≫ e.inv) ≫ eqToHom _
    simp [he]
    erw [eqToHom_trans, eqToHom_refl, Category.comp_id]
  · refine Arrow.ext (rowObj_eq_lineObj row).symm rfl ?_
    change (lineObjIso row).hom ≫ StateSum.traceDual b j ≫ 𝟙 _ =
      eqToHom _ ≫ (e.hom ≫ StateSum.traceDual b j) ≫ 𝟙 _
    simp [he]
  · conv_lhs => rw [← StateSum.sum_traceScalar_smul_dual b v]
    refine Finset.sum_congr rfl fun j _ => congrArg (· • _) ?_
    rw [StateSum.traceScalar_apply, catTrace_unit]
  · refine Eq.trans ?_ (kirbyLoop_eq (lineObj row) b)
    exact Finset.sum_congr rfl fun a _ => congrArg _ (SlicedTangle.eval_encircling _ _ _ _ _)

end SkeinStructure.GraphBasis

end
