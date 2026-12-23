/-
The structure of `C_A` and the theories on both sides, from the criterion of modularity.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.CanonicalStructure
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Fusion
import Canon.DefectTQFT.Orbifold.Closure.Proofs.Theories
import Canon.Lemmas.TensorCat.ModularityCriterion

/-!
# The modular structure of `C_A`

The category `C_A` of a simple datum, with the twist of the bubble diagrams, is modular as soon as
its dimension is not zero and its Müger centre is trivial.  With the dimension formula this gives
the categorical conclusions of the closure theorem and the theories on both sides.

## Main results

* `FieldTheoryResults.Orbifold.isModular_orbifoldTwist_of_hasTrivialMugerCenter`: the criterion.
* `FieldTheoryResults.Orbifold.exists_structure_of_dimension`: the structure and both theories.
-/

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory DefectTQFT SpecialOrbifoldDatum.CrossingObject

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] monoidalCategory braidedCategory rightRigidCategory

/-- `C_A` of a simple datum is modular when its dimension is not zero and its Müger centre is
trivial. -/
theorem isModular_orbifoldTwist_of_hasTrivialMugerCenter [TensorCat.IsFusion k C]
    (hD : D.IsSimple) (hdim : TensorCat.premodularDim k (orbifoldTwist D) ≠ 0)
    (hM : TensorCat.HasTrivialMugerCenter D.CrossingObject) :
    TensorCat.IsModular k (orbifoldTwist D) :=
  have := isFusion_crossingObject D hD
  (TensorCat.isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k _
    ⟨inferInstance, isRibbon_orbifoldTwist D hD⟩
    fun X _ => TensorCat.IsLocallyFinite.bijective_algebraMap_end k X).2 ⟨hdim, hM⟩

/-- A modular structure of dimension `sqrtDim r` squared is the one that the closure theorem
asks for, and both categories then have theories. -/
theorem exists_structure_of_dimension {r : k} (hC : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (hD : D.IsSimple)
    (hM : TensorCat.HasTrivialMugerCenter D.CrossingObject)
    (hdim : D.sqrtDim r ^ 2 = TensorCat.premodularDim k (orbifoldTwist D)) :
    D.IsCanonicalStructure (orbifoldTwist D) laxForget ∧
      TensorCat.IsModular k (orbifoldTwist D) ∧ D.sqrtDim r ≠ 0 ∧
      D.sqrtDim r ^ 2 = TensorCat.premodularDim k (orbifoldTwist D) ∧
      Nonempty (RTTheory k θ r) ∧
      Nonempty (RTTheory k (orbifoldTwist D) (D.sqrtDim r)) :=
  have := hC.1.1
  have hne := sqrtDim_ne_zero hC hr D hD
  have hmod := isModular_orbifoldTwist_of_hasTrivialMugerCenter hD (hdim ▸ pow_ne_zero 2 hne) hM
  have h := exists_theories hC hr hmod hdim
  ⟨isCanonicalStructure_orbifoldTwist D hD, hmod, hne, hdim, h.1, h.2⟩

end FieldTheoryResults.Orbifold

end
