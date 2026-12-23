import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairInstance

/-!
# Families over finitely many connected pieces of parameters

The members of a family at parameters in one component are in one component.  So a condition on
all members is the condition on the members at representatives of the components, and a condition
that is, among regular members, read on one piece is read on that piece at the representatives.

## Main results

* `CobordismGeneral.Values.classesOver_insertParam_congr`
* `CobordismGeneral.Values.classesOver_pointClasses_eq_iInter`
* `CobordismGeneral.Values.classesOver_pointClasses_eq_iInter_of_inter`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismLow CobordismLow.Local
open Canon (mapSpace)

namespace CobordismGeneral.Values

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {X Y D : Diagram N} {L : SSet.{0}}

/-- Parameters in one component give one condition. -/
theorem classesOver_insertParam_congr (w : X ⋙ tensorRight L ⟶ Y)
    (T : Set (SSet.π₀ (mapSpace X (model C)))) {s t : L _⦋0⦌}
    (h : SSet.π₀.mk s = SSet.π₀.mk t) :
    classesOver (insertParam X s ≫ w) T = classesOver (insertParam X t ≫ w) T := by
  ext z
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective z
  simp only [classesOver_comp, mk_mem_classesOver, ← member_eq_precomp_insertParam,
    π₀_mk_member_eq _ h]

/-- **A condition on all members is one on the members at representatives of the components.** -/
theorem classesOver_pointClasses_eq_iInter (w : X ⋙ tensorRight L ⟶ Y)
    (T : Set (SSet.π₀ (mapSpace X (model C)))) {ι : Type*} (s : ι → L _⦋0⦌)
    (hs : ∀ t, ∃ i, SSet.π₀.mk (s i) = SSet.π₀.mk t) :
    classesOver w (pointClasses T L) = ⋂ i, classesOver (insertParam X (s i) ≫ w) T := by
  rw [classesOver_pointClasses]
  refine subset_antisymm (Set.subset_iInter fun i ↦ Set.iInter_subset _ (s i))
    fun z hz ↦ Set.mem_iInter.2 fun t ↦ ?_
  obtain ⟨i, hi⟩ := hs t
  exact classesOver_insertParam_congr w T hi ▸ Set.mem_iInter.1 hz i

/-- **Conditions read on one piece.** When among the components `R`, which hold of every member,
the chosen ones are those with restriction along `p` in `U`, the maps over chosen families are
those with that restriction, read at representatives of the parameters, in `U`. -/
theorem classesOver_pointClasses_eq_iInter_of_inter (w : X ⋙ tensorRight L ⟶ Y) (p : D ⟶ X)
    {U : Set (SSet.π₀ (mapSpace D (model C)))} {R T : Set (SSet.π₀ (mapSpace X (model C)))}
    (hT : T ∩ R = classesOver p U ∩ R)
    (hR : ∀ t, classesOver (insertParam X t ≫ w) R = Set.univ)
    {ι : Type*} (s : ι → L _⦋0⦌) (hs : ∀ t, ∃ i, SSet.π₀.mk (s i) = SSet.π₀.mk t) :
    classesOver w (pointClasses T L) = ⋂ i, classesOver (p ≫ insertParam X (s i) ≫ w) U := by
  rw [classesOver_pointClasses_eq_iInter w T s hs]
  refine Set.iInter_congr fun i ↦ ?_
  rw [classesOver_comp p]
  have hinter : ∀ A B : Set (SSet.π₀ (mapSpace X (model C))),
      classesOver (insertParam X (s i) ≫ w) (A ∩ B) =
        classesOver (insertParam X (s i) ≫ w) A ∩ classesOver (insertParam X (s i) ≫ w) B :=
    fun _ _ ↦ rfl
  have e := congrArg (classesOver (insertParam X (s i) ≫ w)) hT
  rwa [hinter, hinter, hR, Set.inter_univ, Set.inter_univ] at e

end CobordismGeneral.Values
