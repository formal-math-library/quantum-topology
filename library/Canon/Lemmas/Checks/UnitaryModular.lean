/-
Unitary modular categories are the unitary braided fusion categories that are modular.
-/
import Canon.Lemmas.DefectTQFT.Walls.LocalModular
import Canon.Lemmas.TensorCat.Unitary.PositiveTwist

/-!
# Unitary modular categories and the `S`-matrix

Lan, Kong and Wen call a unitary braided fusion category modular when only the multiples of the
unit object are transparent (their Definition 3.19).  `TensorCat.IsUnitaryModular` says this, and
has no ribbon structure and no `S`-matrix in it.  A unitary braided fusion category has a canonical
ribbon structure, and the theorems below compare the notion with modularity for it.

* `existsUnique_isModular`: a unitary modular category has exactly one ribbon structure for which
  simple objects have positive dimensions, and is a modular category with it.
* `isUnitaryModular_iff_exists_isModular`: a braided fusion category with a dagger is a unitary
  modular category exactly when it is a unitary braided fusion category and is modular for some
  ribbon structure.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace Checks.UnitaryModular

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [RightRigidCategory C] [DaggerCategory C]

/-- A unitary modular category has exactly one ribbon structure for which the dimensions of simple
objects are positive, and with this ribbon structure it is a modular category. -/
theorem existsUnique_isModular [IsUnitaryModular C] :
    ∃! θ : 𝟭 C ≅ 𝟭 C, IsPositiveTwist (RingHom.id ℂ) θ ∧ IsModular ℂ θ := by
  have := FurtherNotions.isCStarFusion C
  obtain ⟨θ, hθ⟩ := exists_isPositiveTwist_of_isCStarFusion (C := C)
  exact ⟨θ, ⟨hθ, DefectTQFT.Walls.isModular_of_hasTrivialMugerCenter hθ.1.2
    IsUnitaryModular.hasTrivialMugerCenter⟩, fun θ' h =>
      IsPositiveTwist.eq_of_isPremodular h.1.1 hθ.1 h.1 hθ⟩

/-- A braided fusion category with a dagger is a unitary modular category exactly when it is a
unitary braided fusion category and is modular for some ribbon structure. -/
theorem isUnitaryModular_iff_exists_isModular :
    IsUnitaryModular C ↔ IsUnitaryBraidedFusion C ∧ ∃ θ : 𝟭 C ≅ 𝟭 C, IsModular ℂ θ := by
  refine ⟨fun h => ⟨h.toIsUnitaryBraidedFusion, ?_⟩, fun ⟨h, θ, hθ⟩ =>
    { h with
      hasTrivialMugerCenter := DefectTQFT.Walls.hasTrivialMugerCenter_of_isModular hθ }⟩
  obtain ⟨θ, hθ, -⟩ := existsUnique_isModular C
  exact ⟨θ, hθ.2⟩

end Checks.UnitaryModular
