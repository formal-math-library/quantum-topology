/-
The categorical part of the closure theorem.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.Structure
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Transparent.PipeMonodromy

/-!
# The structure of `C_A` of a simple datum in a modular category

The monodromy with the pipes gives the trivial Müger centre and the dimension, hence all the
categorical conclusions of the closure theorem and the theories on both sides.

## Main results

* `FieldTheoryResults.Orbifold.exists_structure`: the structure and both theories.
-/

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory DefectTQFT SpecialOrbifoldDatum.CrossingObject

attribute [local instance] monoidalCategory braidedCategory rightRigidCategory

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

/-- **The categorical conclusions of the closure theorem**: the canonical structure of `C_A` is
modular of dimension `sqrtDim r` squared, and both categories have theories. -/
theorem exists_structure {r : k} (hC : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (hD : D.IsSimple) :
    D.IsCanonicalStructure (orbifoldTwist D) laxForget ∧
      TensorCat.IsModular k (orbifoldTwist D) ∧ D.sqrtDim r ≠ 0 ∧
      D.sqrtDim r ^ 2 = TensorCat.premodularDim k (orbifoldTwist D) ∧
      Nonempty (RTTheory k θ r) ∧
      Nonempty (RTTheory k (orbifoldTwist D) (D.sqrtDim r)) :=
  have := hC.1.1
  exists_structure_of_dimension hC hr hD (hasTrivialMugerCenter_crossingObject hC hD)
    (sqrtDim_sq_eq_premodularDim_crossingObject hC hD hr)

end FieldTheoryResults.Orbifold

end
