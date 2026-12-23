import Canon.InfinityCat.FilteredExtension
import Canon.Lemmas.InfinityCat.Filtered.FunctorCommaColimit
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.TrivialFibrationLocalization
import Canon.Lemmas.FurtherNotions.GluedExcision.LocalizationColimits
import Canon.Lemmas.FurtherNotions.MappingSpectrum.ClassifyingFunctor
import Canon.Lemmas.SSet.FilteredContractible

/-!
# Constant functors to spaces

A constant functor commutes with filtered colimits, since filtered diagrams are contractible.  A
trivial fibration is classified by a constant functor.

## Main results

* `ComplementaryLemmas.preservesFilteredColimits_const`
* `ComplementaryLemmas.exists_isClassifiedBySpaces_const`
* `ComplementaryLemmas.exists_preservesFilteredColimits_of_trivialFibrations`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat InfinityFoundations

namespace ComplementaryLemmas

/-- **Constant functors commute with filtered colimits.** -/
theorem preservesFilteredColimits_const {X Y : SSet.{u}} [Quasicategory Y] (y : Y _⦋0⦌) :
    InfinityCat.PreservesFilteredColimits.{w} (SSet.const y : X ⟶ Y) := by
  intro K _ p c hK _
  have := hK.1
  obtain ⟨k, -⟩ := exists_cylinder_of_isCardinalFiltered hK (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
    (Subcomplex.isInitialBot.to _)
  have h := FurtherNotions.GluedExcision.isColimitCocone_const_of_isContractible
    (isContractible_of_finite_nullhomotopic (exists_cylinder_of_isCardinalFiltered hK)) k y
  rw [mapsToColimit_iff_isColimitCocone, comp_const]
  exact (SSet.const_app_vertex y _).symm ▸ h

variable {B E : SSet.{w + 1}} [Quasicategory B] {p : E ⟶ B}

/-- **A trivial fibration is classified by a constant functor.** -/
theorem exists_isClassifiedBySpaces_const (hp : trivialFibrations p) :
    ∃ y, IsClassifiedBySpaces p (SSet.const y : B ⟶ kanComplexNerve.{w}) := by
  have key (X : SSet.{w + 1}) : trivialFibrations (𝟙 X) := MorphismProperty.rlp_of_isIso _ _
  have left {X Y : SSet.{w + 1}} {q : X ⟶ Y} (hq : trivialFibrations q) : leftFibrations q :=
    fun _ _ i hi ↦ hq i (by
      obtain ⟨j, -⟩ := hi
      exact MorphismProperty.monomorphisms.infer_property _)
  have : Quasicategory (Δ[0] : SSet.{w + 1}) := HomInitial.quasicategory_point
  obtain ⟨F, hF⟩ := FurtherNotions.MappingSpectrum.exists_isClassifiedBySpaces.{w}
    (left (key (Δ[0] : SSet.{w + 1}))) fun d t ↦
      small_of_injective (β := PUnit.{1}) (f := fun _ ↦ ⟨⟩) fun x y _ ↦
        Subtype.ext (x.2.trans y.2.symm)
  have hB : IsPullback (SSet.stdSimplex.isTerminalObj₀.from B) (𝟙 B) (𝟙 _)
      (SSet.stdSimplex.isTerminalObj₀.from B) :=
    IsPullback.of_vert_isIso ⟨SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hc : SSet.stdSimplex.isTerminalObj₀.from B ≫ F =
      SSet.const (F.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
    rw [← SSet.const_comp]
    exact congrArg (· ≫ F) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨-, χ, hχ⟩ := hc ▸ FurtherNotions.MappingSpectrum.isClassifiedBySpaces_comp hF hB
  refine ⟨_, left hp, p ≫ χ, IsEquivalenceOver.comp ?_ hχ
    (leftFibrations.isCoCartesianFibration (left hp))⟩
  obtain ⟨s, hs⟩ := exists_comp_eq_of_trivialFibrations hp (𝟙 B)
  exact ⟨Category.comp_id p, s, hs,
    areNaturallyEquivalentOver_of_trivialFibrations hp (by
      rw [Category.id_comp, Category.assoc, hs, Category.comp_id]),
    areNaturallyEquivalentOver_of_trivialFibrations (key B) (by rw [hs])⟩

/-- The functor that classifies a trivial fibration commutes with filtered colimits. -/
theorem exists_preservesFilteredColimits_of_trivialFibrations (hp : trivialFibrations p) :
    ∃ F : B ⟶ kanComplexNerve.{w},
      IsClassifiedBySpaces p F ∧ InfinityCat.PreservesFilteredColimits.{w} F := by
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  obtain ⟨y, hy⟩ := exists_isClassifiedBySpaces_const hp
  exact ⟨_, hy, preservesFilteredColimits_const y⟩

end ComplementaryLemmas
