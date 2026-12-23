import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.CobordismProgram.Collapse.Proofs.PlaneLoops
import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence

/-!
# The collapse on the stages of the infinite loop space

The collapse carries the stages of `Ω^∞ Σ^d MTθ(d)` to the loops of closed submanifolds strictly
compatibly with suspension and steps.  On the part over a subset `T` of the base it factors
through the loops of the Thom spaces of the normal planes over `T`, and gives a weak equivalence
of colimits.

## Main definitions

* `CobordismProgram.Collapse.collapseLadder θ`: the map of sequences.
* `CobordismProgram.Collapse.closedPartLadder θ T`: the loops of submanifolds over `T`.
* `CobordismProgram.Collapse.partCollapse θ T`: the map of sequences over `T`.

## Main results

* `CobordismProgram.Collapse.isWeakEquivalence_colimMap_partCollapse`
-/

open CategoryTheory Limits Set CobordismProgram.Submanifolds CobordismProgram.Stages
  CobordismProgram.MadsenTillmann CobordismProgram.StableGluing
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace CobordismProgram.Collapse

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))
  (T : Set X)

/-- The collapse of loops of a stage. -/
def collapseLoops (q : ℕ) :
    (loopSystem (spectrumShift (madsenTillmann θ) d)).obj q ⟶ closedStage θ q :=
  (familyClass (kind θ (d + q)) d univ).singularLoopsHom (T := ThomSpace θ (d + q)) q
    (t₀ := ThomSpace.base θ (d + q)) (fun z ↦ collapseAt θ 1 (stageThom θ (d + q) z))
    (collapseAt_base θ 1)
    fun f ↦ (isMember_collapseAt (θ := θ) ((stageThom θ (d + q)).continuous.comp f.continuous)
      continuous_const).1

/-- The collapse commutes strictly with suspension. -/
theorem collapseLoops_succ (q : ℕ) :
    TopCat.toSSet.map (loopStageSucc (spectrumShift (madsenTillmann θ) d) q) ≫
        collapseLoops θ (q + 1) = collapseLoops θ q ≫ closedStep θ q := by
  ext L x
  refine Subtype.ext (funext fun s ↦ funext fun y ↦ ?_)
  exact (congrArg (collapseAt θ 1) (stageThom_structFun θ (d + q) _ _)).trans
    (collapseAt_one_thomRaise θ _ _)

/-- The collapse on the sequence of stages. -/
def collapseLadder : loopSystem (spectrumShift (madsenTillmann θ) d) ⟶ closedLadder θ :=
  NatTrans.ofSequence (collapseLoops θ) fun q ↦
    (congrArg (· ≫ collapseLoops θ (q + 1)) (Functor.ofSequence_map_homOfLE_succ _ q)).trans
      ((collapseLoops_succ θ q).trans
        (congrArg (collapseLoops θ q ≫ ·) (closedLadder_map_succ θ q).symm))

/-! ### Over a subset -/

/-- Stabilising and scanning keep the subset. -/
def closedPartStep (q : ℕ) :
    (closedPart θ T q (d + q)).space ⟶ (closedPart θ T (q + 1) (d + (q + 1))).space :=
  FamilyClass.suspendHom (F := (familyClass (kind θ (d + q)) d univ).sub (ValuesIn T))
    (G := (familyClass (kind θ (d + q + 1)) d univ).sub (ValuesIn T)) q (stepMember θ (d + q))
    (fun _ hv ↦ ⟨isFamily_stepMember θ (d + q) hv.1,
      fun p ↦ ((hv.2 p.1).stabilise).scan _ p.2⟩)
    (fun _ ↦ scan_zero _ _) (fun _ ↦ scan_one _ _) (stepMember_emptyMember θ (d + q))

/-- The loops of submanifolds over the subset along the steps. -/
def closedPartLadder : ℕ ⥤ SSet.{0} :=
  Functor.ofSequence (closedPartStep θ T)

/-- The loops of submanifolds over the subset among all at a stage. -/
def inclClosedPartStage (q : ℕ) : (closedPart θ T q (d + q)).space ⟶ closedStage θ q :=
  FamilyClass.inclHom fun _ hv ↦ ⟨hv.1.1, hv.2⟩

/-- The submanifolds over the subset among all. -/
def inclClosedPart : closedPartLadder θ T ⟶ closedLadder θ :=
  NatTrans.ofSequence (inclClosedPartStage θ T) fun q ↦
    (congrArg (· ≫ inclClosedPartStage θ T (q + 1))
      (Functor.ofSequence_map_homOfLE_succ (closedPartStep θ T) q)).trans
      (congrArg (inclClosedPartStage θ T q ≫ ·) (closedLadder_map_succ θ q)).symm

/-- The collapse of planes over the subset commutes strictly with suspension. -/
theorem partPlanesStep_collapsePart (q : ℕ) :
    partPlanesStep θ T d q ≫ collapsePart θ T (q + 1) (d + (q + 1)) =
      collapsePart θ T q (d + q) ≫ closedPartStep θ T q := by
  ext L v
  exact Subtype.ext (funext fun s ↦ funext fun y ↦ collapseAt_one_thomRaise θ (y 0) _)

/-- The collapse of the loops over the subset as a map of sequences. -/
def planesCollapse : partPlanesSeq θ T d ⟶ closedPartLadder θ T :=
  NatTrans.ofSequence (fun q ↦ collapsePart θ T q (d + q)) fun q ↦
    (congrArg (· ≫ collapsePart θ T (q + 1) (d + (q + 1)))
      (Functor.ofSequence_map_homOfLE_succ _ q)).trans
      ((partPlanesStep_collapsePart θ T q).trans (congrArg (collapsePart θ T q (d + q) ≫ ·)
        (Functor.ofSequence_map_homOfLE_succ (closedPartStep θ T) q).symm))

/-- The collapse of the part over the subset. -/
def partCollapse : loopSystem (partSpectrum θ d T) ⟶ closedPartLadder θ T :=
  stagePartToPlanes θ T d ≫ planesCollapse θ T

/-- The collapse of the part over the subset is a weak equivalence of colimits. -/
theorem isWeakEquivalence_colimMap_partCollapse :
    HigherCat.IsWeakEquivalence (colimMap (partCollapse θ T)) := by
  have h : HigherCat.IsWeakEquivalence (colimMap (planesCollapse θ T)) :=
    isWeakEquivalence_of_isColimit (planesCollapse θ T)
      (fun q ↦ isWeakEquivalence_collapsePart θ T q (d + q))
      (colimit.isColimit _) (colimit.isColimit _) _ fun q ↦ ι_colimMap _ q
  rw [show colimMap (partCollapse θ T) =
      colimMap (stagePartToPlanes θ T d) ≫ colimMap (planesCollapse θ T) from
    colimit.hom_ext fun q ↦ by simp [partCollapse]]
  exact (isWeakEquivalence_colimMap_stagePartToPlanes θ T d).comp h

end CobordismProgram.Collapse
