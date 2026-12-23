import Canon.DrinfeldCategory.Group
import Canon.Lemmas.DrinfeldCategory.AssociatorValues
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The Drinfeld category of a group exists

A Drinfeld associator of the Lie algebra of a linear group puts the structure of a
braided monoidal category on its formal representations, those being closed under tensor
products; for a symmetric invariant tensor the Knizhnik–Zamolodchikov series is one.

## Main results

* `Bridge.FormalRep.exists_isDrinfeldCategory`
* `Bridge.FormalRep.exists_isDrinfeldCategory_kzAssociator`
-/

open CategoryTheory LinearAlgebraicGroup

open scoped TensorProduct Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Bridge.FormalRep

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}

/-- A Drinfeld associator puts the structure of the Drinfeld category on the formal
representations of a group. -/
theorem exists_isDrinfeldCategory
    {t : lieAlgebra G ⊗[ℂ] lieAlgebra G}
    {Φ : PowerSeries (⨂[ℂ] (_ : Fin 3), UniversalEnvelopingAlgebra ℂ (lieAlgebra G))}
    (h : LieAlgebra.IsDrinfeldAssociator ℂ (lieAlgebra G) t Φ) :
    ∃ (_ : MonoidalCategory (IsFormalRep G).FullSubcategory)
      (_ : BraidedCategory (IsFormalRep G).FullSubcategory), TopologicallyFreeLieModule.IsDrinfeldCategory (IsFormalRep G) t Φ := by
  obtain ⟨M, B, hM, hB⟩ := h.braided
  have hM := hM.struct
  obtain @⟨S, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := M
  cases hM
  let M : MonoidalCategory (TopologicallyFreeLieModule ℂ (lieAlgebra G)) :=
    @MonoidalCategory.mk _ _ (TopologicallyFreeLieModule.drinfeldStruct ℂ (lieAlgebra G) Φ)
      h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  let _ : @BraidedCategory (TopologicallyFreeLieModule ℂ (lieAlgebra G)) _ M := B
  have : ObjectProperty.IsMonoidal (IsFormalRep G) :=
    { prop_unit := isFormalRep_unit G
      prop_tensor := fun _ _ h₁ h₂ => isFormalRep_tensorObj G h₁ h₂ }
  refine ⟨ObjectProperty.fullMonoidalSubcategory (IsFormalRep G),
    ObjectProperty.fullBraidedSubcategory (IsFormalRep G), h, isFormalRep_unit G,
    isFormalRep_tensorObj G, rfl, fun V W => ?_⟩
  refine heq_of_eq (ObjectProperty.hom_ext _ ?_)
  exact eq_of_heq (hB V.obj W.obj)

/-- The Knizhnik–Zamolodchikov series of a symmetric invariant tensor gives a Drinfeld category. -/
theorem exists_isDrinfeldCategory_kzAssociator
    {t : lieAlgebra G ⊗[ℂ] lieAlgebra G} (ht : LieAlgebra.IsSymmInvariantTensor ℂ t) :
    ∃ (_ : MonoidalCategory (IsFormalRep G).FullSubcategory)
      (_ : BraidedCategory (IsFormalRep G).FullSubcategory),
      TopologicallyFreeLieModule.IsDrinfeldCategory (IsFormalRep G) t (LieAlgebra.kzAssociator (lieAlgebra G) t) :=
  exists_isDrinfeldCategory
    (LieAlgebra.isDrinfeldAssociator_kzAssociator_of_isSymmInvariantTensor ht)

end Bridge.FormalRep
