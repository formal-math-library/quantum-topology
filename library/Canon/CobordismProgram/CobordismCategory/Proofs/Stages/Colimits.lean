import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.CobordismProgram.CobordismCategory.Proofs.Stages.ScanTower
import Canon.Lemmas.CobordismProgram.SequentialUnion
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# The colimit of the ladder

In the colimit over the dimension of the ambient space long manifolds, loops of closed
submanifolds and loops of planes are weakly equivalent.

## Main definitions

* `CobordismProgram.Stages.longSeq`, `CobordismProgram.Stages.closedSeq`,
  `CobordismProgram.Stages.planeSeq`: the three sequences.
* `CobordismProgram.Stages.longToClosed`, `CobordismProgram.Stages.planeToClosed`: the maps
  between them.

## Main results

* `CobordismProgram.Stages.isWeakEquivalence_colimMap_longToClosed`
* `CobordismProgram.Stages.isWeakEquivalence_colimMap_planeToClosed`
-/

open CategoryTheory Limits CobordismProgram.Submanifolds

noncomputable section

namespace CobordismProgram.Stages

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The spaces of long manifolds along stabilisation. -/
def longSeq : ℕ ⥤ SSet.{0} :=
  Functor.ofSequence (longStep θ)

/-- The loops of closed submanifolds along stabilisation. -/
def closedSeq : ℕ ⥤ SSet.{0} :=
  Functor.ofSequence (closedStep θ)

/-- The loops of planes along stabilisation. -/
def planeSeq : ℕ ⥤ SSet.{0} :=
  Functor.ofSequence (planeStep θ)

/-- The iterated scans of all stages. -/
def longToClosed : longSeq θ ⟶ closedSeq θ :=
  NatTrans.ofSequence (closedHom θ) fun q ↦ by
    simp only [longSeq, closedSeq]
    rw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
    exact longStep_closedHom θ q

/-- The inclusions of the loops of planes of all stages. -/
def planeToClosed : planeSeq θ ⟶ closedSeq θ :=
  NatTrans.ofSequence (inclPlaneLoops θ) fun q ↦ by
    simp only [planeSeq, closedSeq]
    rw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
    exact planeStep_inclPlaneLoops θ q

/-- Scanning gives a weak equivalence of the colimits. -/
theorem isWeakEquivalence_colimMap_longToClosed
    (hD : ∀ q : ℕ, IsScanWeakEquivalence θ (q + 1)) :
    HigherCat.IsWeakEquivalence (colimMap (longToClosed θ)) :=
  isWeakEquivalence_of_isColimit (longToClosed θ)
    (fun q ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_closedHom θ q (hD q)))
    (colimit.isColimit _) (colimit.isColimit _) _ fun q ↦ ι_colimMap _ q

/-- Planes give a weak equivalence of the colimits. -/
theorem isWeakEquivalence_colimMap_planeToClosed :
    HigherCat.IsWeakEquivalence (colimMap (planeToClosed θ)) :=
  isWeakEquivalence_of_isColimit (planeToClosed θ)
    (fun q ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).1
      (isWeakEquivalence_inclPlanesLoops (kind θ (q + 1)) d q))
    (colimit.isColimit _) (colimit.isColimit _) _ fun q ↦ ι_colimMap _ q

end CobordismProgram.Stages
