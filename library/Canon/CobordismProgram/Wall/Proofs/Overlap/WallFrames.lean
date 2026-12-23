import Canon.CobordismGeneral.Values.Proofs.Hemispheres.Evaluation
import Canon.CobordismProgram.Wall.Proofs.Halves.HalfTilt
import Canon.CobordismProgram.Wall.Proofs.Overlap.Crossing

/-!
# The crossing interval among the framed bordisms with walls

The framed bordisms with walls are those with the side condition of the wall.  So the crossing
interval is one of them, and when field theories with a domain wall are their values at the
crossing, maps out of the framed bordisms with walls are determined by their value there.

## Main definitions

* `CobordismProgram.Walls.crossingFrames n`: the crossing interval in `wallFrames n`.

## Main results

* `CobordismProgram.Walls.wallFrames_eq_sideSub`
* `CobordismProgram.Walls.isWeakEquivalence_precomp_crossingFrames`: evaluation at the crossing.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow (Local.model Local.Sub Opens.value)
open CobordismLow.Slices (elementMap)
open CobordismProgram.Excision (sideSub)
open CobordismProgram.Wall (wallSide crossingIndex sideCrossing)
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Walls

variable (n : ℕ)

/-- **The framed bordisms with walls are those with the side condition of the wall.** -/
theorem wallFrames_eq_sideSub : wallFrames n = sideSub (wallSide n) := by
  refine Local.Sub.ext fun {d L} z ↦ ?_
  let σ : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) _ _ _ := z
  refine ⟨fun h ↦ ⟨fun p ↦ h.2 p, fun i j p hij h0 c w ↦ ?_⟩,
    fun h ↦ ⟨fun p hp h0 ↦ ⟨?_, fun i j hij ↦ ?_⟩, fun p ↦ h.1 p⟩⟩
  · obtain ⟨e, he, he0, het⟩ := (h.1 p.1 p.2 h0).2 i j hij
    change e.1 0 ≠ 0 at he0
    obtain ⟨v, hv, hvw⟩ := σ.family.isBordismFamily_total.submersive p.1 p.2 i j hij w
    refine ⟨v + ((c - v.1 0) / e.1 0) • e, add_mem hv (Submodule.smul_mem _ _ he), ?_,
      fun i' hi' ↦ by simp [hvw i' hi', het i' hi']⟩
    change v.1 0 + (c - v.1 0) / e.1 0 * e.1 0 = c
    rw [div_mul_cancel₀ _ he0]
    ring
  · exact ⟨_, ((σ.str : TangentField _ σ.family.total).isAdmissible ⟨p, hp⟩).2 (Fin.last n),
      (h.1 ⟨p, hp⟩ h0).ne'⟩
  · obtain ⟨e, he, he0, het⟩ := h.2 i j ⟨p, hp⟩ hij h0 1 0
    exact ⟨e, he, he0.trans_ne one_ne_zero, het⟩

/-- The crossing interval as a framed bordism with a wall. -/
def crossingFrames : ((wallFrames n).toDiagram.obj (crossingIndex n)) _⦋0⦌ :=
  ⟨(sideCrossing n).1, by
    rw [wallFrames_eq_sideSub]
    exact (sideCrossing n).2⟩

/-- **Evaluation at the crossing.** When field theories with a domain wall in a target are their
values at the crossing, maps out of the framed bordisms with walls are determined by their value
at the crossing. -/
theorem isWeakEquivalence_precomp_crossingFrames
    (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) (hD : IsSymmetricMonoidalComplete D)
    (heval : HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing n D)) :
    Canon.IsWeakEquivalence (mapSpace.precomp (elementMap (crossingFrames n)) (Local.model D)) := by
  obtain ⟨E, hE, hEeval⟩ := Powers.exists_coreToCoherentNat (Wall.toWallSide n) D
    (Wall.isWeakEquivalence_toWallSide_app n) hD
  have h : Canon.IsWeakEquivalence
      (mapSpace.precomp (elementMap (sideCrossing n)) (Local.model D)) :=
    (CobordismGeneral.Slices.isWeakEquivalence_coherentNat_precomp_iff _ D).1
      ((CobordismGeneral.Slices.isWeakEquivalence_evalAt_iff_precomp _).1
        (hE.of_comp_left (heval.of_homotopyClass_eq
          (hEeval _ (PBordFrWallGamma.crossing n)))))
  have key : ∀ (s : Local.Sub (CobordismLow.Opens.fieldBord (frameType (n + 1) (n + 1))))
      (e : s = sideSub (wallSide n)) (hmem : s.Mem (sideCrossing n).1),
      Canon.IsWeakEquivalence (mapSpace.precomp (elementMap (F := s.toDiagram)
        (d := crossingIndex n) ⟨(sideCrossing n).1, hmem⟩) (Local.model D)) := by
    rintro s rfl hmem
    exact h
  exact key _ (wallFrames_eq_sideSub n) _

end CobordismProgram.Walls
