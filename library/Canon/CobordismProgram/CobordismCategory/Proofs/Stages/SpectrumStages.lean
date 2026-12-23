import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.CobordismProgram.CobordismCategory.Proofs.Stages.Colimits
import Canon.CobordismProgram.InfiniteLoop
import Canon.CobordismProgram.ThomZoom.Proofs.ThomStabilise

/-!
# The stages of the infinite loop space and the loops of planes

The `q`-th stage of `Ω^∞ Σ MTθ(d)` is the singular set of the `q`-fold loops of the Thom space
over `θ⁻¹(Gr_d(ℝ^(1+q)))`.  It maps to the loops of the Thom space of the normal planes of
`ℝ^(q+1)`, strictly compatibly with suspension, and these loops map to the loops of planes
compatibly up to homotopy.  So the loops of planes have the same colimit as the loops of the Thom
spaces of the normal planes.

## Main definitions

* `CobordismProgram.Stages.thomCast`: identifying the Thom spaces of equal stages.
* `CobordismProgram.Stages.stageThomShift`: the map of Thom spaces at the shifted stage.
* `CobordismProgram.Stages.spectrumSeq`: the sequence of stages.
* `CobordismProgram.Stages.thomSeq`: the loops of the Thom spaces of the normal planes.
* `CobordismProgram.Stages.stageToThom`: the map of sequences from the stages.

## Main results

* `CobordismProgram.Stages.structFun_thomCast`
* `CobordismProgram.Stages.exists_span_thomSeq_planeSeq`: the colimits of loops of Thom spaces
  and of loops of planes.
-/

open CategoryTheory Limits CobordismProgram.Submanifolds CobordismProgram.MadsenTillmann
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace CobordismProgram.Stages

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The Thom spaces of equal stages are the same. -/
def thomCast {m n : ℕ} (h : m = n) : C(ThomSpace θ m, ThomSpace θ n) :=
  h ▸ ContinuousMap.id _

/-- Casts of Thom spaces keep the base point. -/
theorem thomCast_base {m n : ℕ} (h : m = n) :
    thomCast θ h (ThomSpace.base θ m) = ThomSpace.base θ n := by
  subst h
  rfl

/-- The identification of equal stages commutes with the structure maps. -/
theorem structFun_thomCast {m n : ℕ} (h : m = n) (h' : m + 1 = n + 1) (t : I)
    (z : ThomSpace θ m) :
    structFun θ (t, thomCast θ h z) = thomCast θ h' (structFun θ (t, z)) := by
  subst h
  rfl

/-- The map of Thom spaces at the shifted stage. -/
def stageThomShift (q : ℕ) :
    C(ThomSpace θ (1 + q), ThomPlanes (planeMap θ (EuclideanSpace ℝ (Fin (q + 1))))) :=
  (stageThom θ (q + 1)).comp (thomCast θ (Nat.add_comm 1 q))

/-- The shift of the stages keeps the base point. -/
theorem stageThomShift_base (q : ℕ) :
    stageThomShift θ q (ThomSpace.base θ (1 + q)) = thomBase _ := by
  show stageThom θ (q + 1) (thomCast θ (Nat.add_comm 1 q) (ThomSpace.base θ (1 + q))) = _
  rw [thomCast_base]
  exact stageThom_base θ (q + 1)

/-- The sequence of stages of `Ω^∞ Σ MTθ(d)`. -/
abbrev spectrumSeq : ℕ ⥤ SSet.{0} :=
  loopSystem (spectrumShift (madsenTillmann θ) 1)

/-- The loops of the Thom spaces of the normal planes along suspension. -/
def thomSeq : ℕ ⥤ SSet.{0} :=
  Functor.ofSequence
    (X := fun q ↦ ((continuousClass (ThomPlanes (euclideanPlaneMap θ (q + 1)))).loops q
      (thomBase _)).space)
    fun q ↦ thomSuspendHom θ (q + 1) q

/-- The map of a stage of the infinite loop space to loops of the Thom space of normal planes. -/
def stageLoops (q : ℕ) : (spectrumSeq θ).obj q ⟶ (thomSeq θ).obj q :=
  (continuousClass (ThomPlanes (euclideanPlaneMap θ (q + 1)))).singularLoopsHom q
    (stageThomShift θ q) (stageThomShift_base θ q)
    fun f ↦ (stageThomShift θ q).continuous.comp f.continuous

/-- The maps of the stages commute strictly with suspension. -/
theorem stageLoops_succ (q : ℕ) :
    TopCat.toSSet.map (loopStageSucc (spectrumShift (madsenTillmann θ) 1) q) ≫
        stageLoops θ (q + 1) = stageLoops θ q ≫ thomSuspendHom θ (q + 1) q := by
  ext L x
  refine Subtype.ext (funext fun s ↦ funext fun y ↦ ?_)
  show stageThom θ (q + 1 + 1) (thomCast θ (Nat.add_comm 1 (q + 1))
      (structFun θ (y 0, _))) = thomRaise θ (q + 1) (y 0, stageThom θ (q + 1) (thomCast θ _ _))
  rw [← stageThom_structFun]
  exact congrArg _ (structFun_thomCast θ (Nat.add_comm 1 q) _ _ _).symm

/-- The map of sequences from the stages to the loops of the Thom spaces of normal planes. -/
def stageToThom : spectrumSeq θ ⟶ thomSeq θ :=
  NatTrans.ofSequence (stageLoops θ) fun q ↦
    (congrArg (· ≫ stageLoops θ (q + 1)) (Functor.ofSequence_map_homOfLE_succ _ q)).trans
      ((stageLoops_succ θ q).trans
        (congrArg (stageLoops θ q ≫ ·) (Functor.ofSequence_map_homOfLE_succ
          (fun q ↦ thomSuspendHom θ (q + 1) q) q).symm))

/-- The colimit of the loops of planes is weakly equivalent to that of the loops of the Thom
spaces of normal planes. -/
theorem exists_span_thomSeq_planeSeq :
    ∃ (T S : SSet.{0}) (a : T ⟶ colimit (thomSeq θ)) (b : T ⟶ S)
      (e : colimit (planeSeq θ) ⟶ S), HigherCat.IsWeakEquivalence a ∧
      HigherCat.IsWeakEquivalence b ∧ HigherCat.IsWeakEquivalence e := by
  refine exists_span_of_homotopy_ladder (F := thomSeq θ) (G := planeSeq θ)
    (fun q ↦ thomLoopsHom (euclideanPlaneMap θ (q + 1)) (isPlaneMap_planeMap θ _) q)
    (fun q ↦ isWeakEquivalence_thomLoopsHom _ (isPlaneMap_planeMap θ _) q) (fun q ↦ ?_)
    (colimit.isColimit _) (colimit.isColimit _)
  simp only [thomSeq, planeSeq]
  rw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
  exact (mk_thomSuspend_thomLoopsHom θ q).symm

end CobordismProgram.Stages
