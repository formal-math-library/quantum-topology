import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.StableSheaves.ModuleSuspension
import Canon.Lemmas.DerivedGeometry.StableSheaves.UnitSuspension
import Canon.Lemmas.FurtherTheory.InfinityCat.TensorFunctorColimits
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Operators.TensorIso
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackFree

/-!
# The modules over a semifree algebra are stable

The ground ring is any algebra over the rational numbers.

## Main result

* `DerivedGeometry.StableSheaves.isStableCategory_moduleCategory`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory SSet InfinityCat
open FurtherTheory.SheafColimits

noncomputable section

namespace DerivedGeometry.StableSheaves

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The algebra, shifted down and up again, is the algebra. -/
theorem shift_shift_unit (A : DGAlgCat.{u} k) :
    ((SemifreeModule.unit A).shift (-1)).shift 1 = SemifreeModule.unit A := by
  have h : ∀ i, (SemifreeModule.unit A).shiftDifferential (-1) i = 0 := fun i => by
    show ((-1 : ℤ).negOnePow : ℤ) • (SemifreeModule.unit A).suspend (-1) 0 = 0
    rw [map_zero, smul_zero]
  have h' : ∀ i, ((SemifreeModule.unit A).shift (-1)).shiftDifferential 1 i = 0 := fun i => by
    have e : ((SemifreeModule.unit A).shift (-1)).differential i = 0 := h i
    rw [SemifreeModule.shiftDifferential, e, map_zero, smul_zero]
  rw [SemifreeModule.shift]
  simp only [funext h']
  rfl

/-- **The modules over a semifree algebra are stable.** -/
theorem isStableCategory_moduleCategory [Algebra ℚ k] : IsStableCategory (moduleCategory R) := by
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, modProj (algebraVertex R), isSymmetricMonoidal_modProj R⟩
  have := quasicategory_moduleCategory R
  have hco : SSet.IsCocomplete.{u} (underlying C.proj : SSet.{u + 1}) :=
    isCocomplete_of_hasColimitsOfShape fun K hK => hasColimitsOfShape_moduleCategory R K hK
  obtain ⟨T, hT⟩ := InfinityCat.Operators.exists_tensorProduct C
  obtain ⟨w, hw₁, hw₂, hw, -, ⟨i⟩⟩ := exists_suspensionSquare
    (R := R) ((SemifreeModule.unit R.1.obj).shift (-1))
  refine isStableCategory_of_suspension_unit C hco ⟨_, hw₁⟩ hT
    (FurtherTheory.SimplicialModules.preservesColimitsInEachVariable_of_isTensorFunctor C hco
      (fun i V G hG => (preservesSmallColimits_iff _).2 fun K hK =>
        ((isCompatibleWithColimitsOfShape_id_iff K C.proj).1
          (isCompatibleWithColimitsOfShape_modProj R K hK)).2 2 i V G hG) hT) w hw₁ hw₂ hw ?_
  rw [shift_shift_unit] at i
  obtain ⟨g, hg⟩ := InfinityCat.Operators.exists_isInvertibleEdge_of_iso (C := C) i
  exact FoundationalLemmas.isUnitObject_of_isInvertibleEdge (isUnitObject_unitObject R _) hg

end DerivedGeometry.StableSheaves

end
