import Canon.InfinityCat.CompactGenerator
import Canon.InfinityCat.UnitAndTensor
import Canon.Lemmas.FurtherTheory.ZeroTensor
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# The modules over the zero ring

The zero category is a symmetric monoidal ∞-category, whose unit is a compact generator.

## Main results

* `ComplementaryLemmas.CartierDuality.exists_isCompactGenerator_zeroModules`
-/

universe u w

open CategoryTheory Limits Simplicial SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas.CartierDuality

/-- The zero category as a symmetric monoidal ∞-category. -/
abbrev zeroModules : SymmetricMonoidalInfinityCategory.{u} :=
  ⟨_, 𝟙 NFin.{u}, inferInstance⟩

/-- The object of a one-point category is compact. -/
theorem isCardinalCompact_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (x : X _⦋0⦌) :
    IsCardinalCompact.{w} Cardinal.aleph0.{w} x := by
  have h := (isCardinalCompact_nerve_of_exists_le.{w} PUnit.unit
    (fun _ _ hS _ _ => ⟨hS.choose, hS.choose_spec, le_rfl⟩) le_rfl).app_of_iso
      (ZeroCategory.isTerminalPoint.uniqueUpToIso hX)
  exact (SSet.yonedaEquiv.symm.injective (hX.hom_ext _ _) : _ = x) ▸ h

/-- The unit of the zero category is a compact generator. -/
theorem exists_isCompactGenerator_zeroModules :
    ∃ A, zeroModules.{w + 1}.IsUnitObject A ∧ IsCompactGenerator.{w} A := by
  have hT : IsTerminal (underlying zeroModules.{w + 1}.proj : SSet.{w + 1}) :=
    FurtherTheory.ZeroTensor.isTerminalFibre _ _
  have hT' : IsTerminal (fibre zeroModules.{w + 1}.proj (NFin.pt 0) : SSet.{w + 1}) :=
    FurtherTheory.ZeroTensor.isTerminalFibre _ _
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration
    zeroModules.{w + 1}.isSymmetricMonoidal.isCoCartesianFibration (NFin.fold 0)
  exact ⟨_, ⟨F, SSet.yonedaEquiv (hT'.from _), hF, rfl⟩, isCardinalCompact_of_isTerminal hT _,
    fun P hP _ _ y => (SSet.yonedaEquiv.symm.injective (hT.hom_ext _ _) : _ = y) ▸ hP⟩

end ComplementaryLemmas.CartierDuality
