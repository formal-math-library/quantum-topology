import Canon.Lemmas.DerivedGeometry.CotangentSpace.DiagramNerves
import Canon.Lemmas.FurtherNotions.AffineLine.LineCotangentSpace

/-!
# The maps out of a complex as a relative nerve

The maps out of a complex to normalised chains form a diagram of simplicial sets on the category
of simplicial modules, and its relative nerve is equivalent to the arrows out of the complex.

## Main definitions and results

* `MainEquivalence.mapsDiagram L`: the diagram.
* `MainEquivalence.familiesMaps L`: the map to the arrows, with
  `MainEquivalence.isWeakEquivalence_familiesMaps`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat EnrichedDGCategory LanglandsSpectral
open DerivedGeometry FurtherNotions
open InfinityCat.Monadicity (valueIncl)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} (L : ChainComplex (ModuleCat.{u} K) ℤ)

/-- The families of maps out of a complex to simplicial modules. -/
abbrev mapsDiagram : ULiftHom.{u + 1} (SimplicialObject (ModuleCat.{u} K)) ⥤ SSet.{u + 1} :=
  familiesDiagram L (chainCycles K)

/-- The families of maps out of a complex, as its arrows, over simplicial modules. -/
def familiesMaps : diagramNerve (mapsDiagram L) ⟶ Over.mk (mapsFrom.proj L) :=
  Over.homMk (pullback.lift (relativeArrows L (chainCycles K)) _
    ((relativeArrows_forget L (chainCycles K)).trans (Category.assoc _ _ _).symm))
      (pullback.lift_snd _ _ _)

/-- **The families of maps are the arrows out of the complex.** -/
theorem isWeakEquivalence_familiesMaps
    (b : (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (overFibreMap (familiesMaps L) b) := by
  obtain ⟨M, rfl⟩ := exists_objectVertex b
  let X := (chainCycles K).obj M
  have hX : (simplicialModulesToComplexes K).app _ (objectVertex M) = cycleVertex X :=
    congrArg ((nerveToDGNerve ℤ (ChainComplex (ModuleCat.{u} K) ℤ)).app _)
      (ComposableArrows.ext₀ (G := ComposableArrows.mk₀ X) rfl)
  have sq := (IsPullback.of_hasPullback (mapsFrom.proj L)
    (SSet.const (X := Δ[0]) (objectVertex M))).paste_horiz
      (IsPullback.of_hasPullback (underVertex.forget (complexVertex L))
        (simplicialModulesToComplexes K))
  rw [const_comp, hX] at sq
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso (diagramValueIso (mapsDiagram L) M).hom)
    (HigherCat.IsWeakEquivalence.of_comp_right
      (HigherCat.isWeakEquivalence_of_isIso sq.isoPullback.hom)
      ((congrArg HigherCat.IsWeakEquivalence ?_).mp
        (@HigherCat.isWeakEquivalence_of_isIso _ _ _ (isIso_fibreArrows L X))))
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine (pullback.lift_fst _ _ _).trans ((valueIncl_relativeArrows L (chainCycles K)
    (ULiftHom.up.obj M)).symm.trans ?_)
  have h₁ : overFibreMap (familiesMaps L) (objectVertex M) ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (familiesMaps L).left := pullback.lift_fst _ _ _
  have h₂ : (familiesMaps L).left ≫ pullback.fst _ _ = relativeArrows L (chainCycles K) :=
    pullback.lift_fst _ _ _
  have h₃ : (diagramValueIso (mapsDiagram L) M).hom ≫ pullback.fst _ _ =
      valueIncl (mapsDiagram L) (ULiftHom.up.obj M) :=
    (isPullback_valueIncl (mapsDiagram L) M).isoPullback_hom_fst
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) sq.isoPullback_hom_fst)))).symm
  rw [← h₂, ← h₃]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₁.symm).trans (Category.assoc _ _ _))))

end MainEquivalence

end
