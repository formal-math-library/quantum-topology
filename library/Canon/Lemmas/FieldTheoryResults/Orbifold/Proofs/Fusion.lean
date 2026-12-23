/-
The category of bimodules with crossings of a simple special orbifold datum is fusion.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Semisimple
import Canon.Lemmas.DefectTQFT.Orbifold.Average.UnitEnd
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.DualPairing

/-!
# `C_A` is a fusion category

For a special orbifold datum in a braided fusion category over an algebraically closed field the
category `C_A` of bimodules with crossings, with the tensor product over `A`, is multifusion, and
it is fusion when the datum is simple.

## Main results

* `FieldTheoryResults.Orbifold.isMultifusion_crossingObject`: `C_A` is multifusion.
* `FieldTheoryResults.Orbifold.isFusion_crossingObject`: it is fusion when the datum is simple.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] [TensorCat.IsFusion k C]
  {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

/-- `C_A` is a multifusion category. -/
theorem isMultifusion_crossingObject : TensorCat.IsMultifusion k D.CrossingObject :=
  let h := CrossingObject.isFiniteAbelian D
  { toIsMultitensor :=
      { toIsLocallyFinite := h.toIsLocallyFinite
        rigid := ⟨BraidedCategory.rigidCategoryOfRightRigidCategory⟩
        monoidalPreadditiveB := CrossingObject.monoidalPreadditive
        monoidalLinear := CrossingObject.monoidalLinear }
    toIsSemisimple := CrossingObject.isSemisimple D
    enoughProjectives := h.enoughProjectives
    finite_simples := h.finite_simples }

/-- `C_A` of a simple datum is a fusion category. -/
theorem isFusion_crossingObject (hD : D.IsSimple) : TensorCat.IsFusion k D.CrossingObject :=
  { toIsMultifusion := isMultifusion_crossingObject D
    unit_end := hD.bijective_algebraMap_unitObject }

end FieldTheoryResults.Orbifold

end
