import Canon.CobordismLow.Structured.Proofs.Continuous.FrameClasses
import Canon.CobordismLow.Structured.Proofs.Frames.Orbits
import Canon.CobordismLow.Structured.Proofs.Local.Basic

/-!
# Frames and framed bordisms in the continuous model

Restriction of structured bordisms to topological simplices carries the structure given by a
simplex of frames to the classes of the frames and the vectors of the framings.  So the map out
of the orbits of frames and framed bordisms is local as soon as the map to bordisms with fields
of classes is, and then restriction along the frames is a weak equivalence.

## Main results

* `CobordismLow.frameOrbitsToBord_comp_strToFieldBord`: the square of the two models.
* `CobordismLow.isLocal_frameOrbitsToBord_iff_frameFieldMap`
-/

open Set Bundle CategoryTheory Canon Canon.Bordism HigherBord

namespace CobordismLow

variable {n : ℕ} {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

variable {E} in
/-- A framed tuple with the structure of a simplex of frames restricts to the restricted tuple
with the classes of the restricted simplex of frames. -/
theorem strToFields_frame {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    (β : C(ExtSimplex a.len, OrthonormalFrameB n E)) (p : FramedTuple n m k a.len) :
    strToFields (p.frame β) = frameFamily (stdRestrict β) (FramedTuple.toOfDim p) := by
  refine StructuredFamily.eq_of_value_eq (bordismFamily_toOfDim_injective ?_) fun q hq hq' ↦ ?_
  · refine (strToFields_family (p.frame β)).trans ?_
    rw [StableStrTuple.forget_frame]
    exact (FramedTuple.toOfDim_family p).symm
  · exact classAt_frame β p ⟨(q.1, stdToExt q.2),
      FramedParamFamily.mem_total_of_mem_pull (g := stdIncl a.len) hq⟩

/-- **The square of the two models**: the map out of the orbits followed by restriction to
topological simplices is the map to the bordisms with fields of classes. -/
theorem frameOrbitsToBord_comp_strToFieldBord :
    frameOrbitsToBord (n := n) E ≫ strToFieldBord E =
      frameFieldMap (OrthonormalFrameB n E) := by
  ext d L ⟨p, β⟩
  exact strToFields_frame (a := L.unop) β p

/-- The map out of the orbits is local exactly when the map to the bordisms with fields of
classes is. -/
theorem isLocal_frameOrbitsToBord_iff_frameFieldMap :
    Local.IsLocal (frameOrbitsToBord (n := n) E) ↔
      Local.IsLocal (frameFieldMap (n := n) (OrthonormalFrameB n E)) := by
  have h := Local.isLocal_of_levelwise (α := strToFieldBord (n := n) E)
    isWeakEquivalence_strToFieldBord
  rw [← frameOrbitsToBord_comp_strToFieldBord]
  exact ⟨fun h' ↦ h'.comp h, fun h' ↦ h.of_comp_right h'⟩

end CobordismLow
