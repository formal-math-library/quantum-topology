import Canon.AlgebraicTopology.AdamsSpectralSequence.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! # A tower of zero maps

Every object `X` of a pretriangulated category is each stage of a tower whose maps `X → X` vanish.
The maps `X → K_s` of this tower are monomorphisms. -/

open CategoryTheory Limits Pretriangulated

namespace ComplementaryLemmas

universe v u

/-- The tower of the maps `0 : X → X`. -/
theorem exists_zeroTower {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (X : C) :
    ∃ T : TriangleTower C, Nonempty (T.Y 0 ≅ X) ∧ Mono (T.b 0) := by
  obtain ⟨K, b, c, h⟩ := distinguished_cocone_triangle (0 : X ⟶ X)
  exact ⟨⟨fun _ => X, fun _ => K, fun _ _ _ => 0, fun _ => b, fun _ _ _ => c, fun _ _ _ => h⟩,
    ⟨Iso.refl X⟩, Triangle.mono₂ _ h rfl⟩

/-- There is a tower of complexes of abelian groups with a monomorphism `Y_0 → K_0`, where `Y_0` is
not zero. -/
theorem exists_tower_mono :
    ∃ T : TriangleTower (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)),
      Mono (T.b 0) ∧ 𝟙 (T.Y 0) ≠ 0 := by
  obtain ⟨T, ⟨e⟩, hT⟩ := exists_zeroTower ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
    ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℤ ℤ)))
  refine ⟨T, hT, fun h => ?_⟩
  have h₁ := (((IsZero.iff_id_eq_zero _).2 h).of_iso e.symm)
  have h₂ :=
    (HomotopyCategory.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).map_isZero h₁
  have h₃ := h₂.of_iso (((HomotopyCategory.homologyFunctorFactors _ _ 0).app _).trans
    (HomologicalComplex.singleObjHomologySelfIso _ 0 (ModuleCat.of ℤ ℤ))).symm
  have h₄ := (ModuleCat.isZero_iff_subsingleton ..).1 h₃
  exact zero_ne_one (α := ℤ) (Subsingleton.elim (α := ModuleCat.of ℤ ℤ) 0 1)

end ComplementaryLemmas
