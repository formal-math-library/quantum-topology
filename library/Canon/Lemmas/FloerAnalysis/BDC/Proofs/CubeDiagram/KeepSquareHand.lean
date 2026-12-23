import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Mirror
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareLabels
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareStrip
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DiagramMap

/-!
# The handedness of a code read as a square map

A code read as a covered map with one marked face is so read with one handedness: whether a
corner before an upper arc goes to an even or to an odd dart is the same at every crossing. The
mirror of the code has the other handedness. So the right strand of every strip is decided by the
parity of a dart of its first square.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.SamePlaces.parity_eq`;
* `FloerAnalysis.BDC.ReadsAs.parity_eq_iff`, `FloerAnalysis.BDC.ReadsAs.mirror`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

attribute [local implicit_reducible] CurveFrame.toSquareMap

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H H' : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} {F : H.CurveFrame o} {F' : H'.CurveFrame o}

/-- A dart and the dart in its place have one parity. -/
theorem SamePlaces.parity_eq {O : H.Dart → H'.Dart} (hO : F.SamePlaces F' O) (d : H.Dart) :
    F'.toSquareMap.parity (O d) = F.toSquareMap.parity d := by
  obtain ⟨i, t, σ, v, hd⟩ := F.exists_dartAt true d
  show decide ((O d).2.val % 2 = 1) = decide (d.2.val % 2 = 1)
  rw [((hO d).2 i t σ v hd).parity, hd.parity]

end Canon.Floer.Heegaard.CurveSystem.CurveFrame

namespace FloerAnalysis.BDC

open CodeDarts (IsDartCode endColour)
open HeegaardFloer
open Canon.Floer.Heegaard (SquareMap)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {M : SquareMap} {σ : Fin m × ZMod 4 ≃ M.Dart}

namespace ReadsAs

variable (h : ReadsAs M edge P σ)
include h

/-- Whether the colour of a corner is the parity of its dart does not change along the steps of
the map. -/
theorem parity_eq_iff_step (hc : IsDartCode edge circ) (y : M.Dart) :
    ((endColour (σ.symm (M.sA y)) = M.parity (M.sA y)) ↔
        (endColour (σ.symm y) = M.parity y)) ∧
      ((endColour (σ.symm (M.sB y)) = M.parity (M.sB y)) ↔
        (endColour (σ.symm y) = M.parity y)) ∧
      ((endColour (σ.symm (M.fB y)) = M.parity (M.fB y)) ↔
        (endColour (σ.symm y) = M.parity y)) := by
  have hnot : ∀ {a b : Bool}, (!a) = (!b) ↔ a = b := fun {a b} => by cases a <;> cases b <;> decide
  have hf : ∀ y, endColour (σ.symm (M.fA y)) = (!endColour (σ.symm y)) ∧
      endColour (σ.symm (M.fB y)) = !endColour (σ.symm y) := fun y => by
    obtain ⟨⟨p, j⟩, rfl⟩ := σ.surjective y
    rw [h.fA_eq, h.fB_eq, σ.symm_apply_apply, σ.symm_apply_apply, σ.symm_apply_apply]
    cases hd : endColour (p, j)
    · exact ⟨(endColour_add p j).2.trans (by rw [hd]), (endColour_add p j).1.trans (by rw [hd])⟩
    · exact ⟨(endColour_add p j).1.trans (by rw [hd]), (endColour_add p j).2.trans (by rw [hd])⟩
  -- of the two darts on the sides of an edge one is stepped from along it by the code
  have hsA : ∀ y, endColour (σ.symm y) = false → endColour (σ.symm (M.sA y)) = true := fun y hy => by
    rw [← σ.apply_symm_apply y, ← h.lower _ hy, σ.symm_apply_apply, endColour_faceNext hc, hy]
    rfl
  have hsB : ∀ y, endColour (σ.symm y) = true → endColour (σ.symm (M.sB y)) = false := fun y hy => by
    rw [← σ.apply_symm_apply y, ← h.upper _ hy, σ.symm_apply_apply, endColour_faceNext hc, hy]
    rfl
  have hs : ∀ y, endColour (σ.symm (M.sA y)) = !endColour (σ.symm y) ∧
      endColour (σ.symm (M.sB y)) = !endColour (σ.symm y) := fun y => by
    constructor
    · cases hy : endColour (σ.symm y)
      · exact hsA y hy
      · have e := hsA (M.fA y) (by rw [(hf y).1, hy]; rfl)
        rw [M.sA_fA, (hf _).1] at e
        simpa using e
    · cases hy : endColour (σ.symm y)
      · have e := hsB (M.fB y) (by rw [(hf y).2, hy]; rfl)
        rw [M.sB_fB, (hf _).2] at e
        simpa using e
      · exact hsB y hy
  refine ⟨?_, ?_, ?_⟩
  · rw [(hs y).1, M.parity_sA, hnot]
  · rw [(hs y).2, M.parity_sB, hnot]
  · rw [(hf y).2, M.parity_fB, hnot]

/-- In a covered map with one marked face one handedness holds everywhere. -/
theorem parity_eq_iff (hc : IsDartCode edge circ) (hcov : M.IsCovered)
    (hone : ∀ x y, M.marked x → M.marked y → M.SameFace x y) (x y : M.Dart) :
    (endColour (σ.symm x) = M.parity x) ↔ (endColour (σ.symm y) = M.parity y) := by
  set G : M.Dart → Prop := fun z => endColour (σ.symm z) = M.parity z
  have hface : ∀ {a b}, M.SameFace a b → (G b ↔ G a) := fun {a b} hab => by
    induction hab with
    | refl => exact Iff.rfl
    | tail _ hs ih =>
      rcases hs with rfl | rfl
      exacts [(h.parity_eq_iff_step hc _).1.trans ih, (h.parity_eq_iff_step hc _).2.1.trans ih]
  have hreach : ∀ {k z}, M.Reach k z → ∃ b, M.marked b ∧ (G z ↔ G b) := fun {k z} hz => by
    induction hz with
    | @marked z hm => exact ⟨z, hm, Iff.rfl⟩
    | face _ hs ih =>
      obtain ⟨b, hb, hi⟩ := ih
      exact ⟨b, hb, (hface (Relation.ReflTransGen.single hs)).trans hi⟩
    | cross _ ih =>
      obtain ⟨b, hb, hi⟩ := ih
      exact ⟨b, hb, (h.parity_eq_iff_step hc _).2.2.trans hi⟩
  obtain ⟨k, hk⟩ := hcov x
  obtain ⟨k', hk'⟩ := hcov y
  obtain ⟨b, hb, hxb⟩ := hreach hk
  obtain ⟨b', hb', hyb⟩ := hreach hk'
  exact hxb.trans ((hface (hone b' b hb' hb)).trans hyb.symm)

omit h in
/-- The corner of the mirror code with a name, as a renaming of corners. -/
def mirrorEquiv : Fin m × ZMod 4 ≃ Fin m × ZMod 4 :=
  ⟨mirrorCorner, mirrorCorner, mirrorCorner_mirrorCorner, mirrorCorner_mirrorCorner⟩

omit h in
/-- A corner and its mirror have opposite colours. -/
theorem endColour_mirrorCorner (d : Fin m × ZMod 4) :
    endColour (mirrorCorner d) = !endColour d := by
  obtain ⟨p, j⟩ := d
  have : ∀ j : ZMod 4, decide (-j - 1 = 1 ∨ -j - 1 = 3) = !decide (j = 1 ∨ j = 3) := by decide
  exact this j

/-- The mirror code reads as the same map. -/
theorem mirror (hc : IsDartCode edge circ) :
    ReadsAs M (mirrorEdge edge) (mirrorBase P) (mirrorEquiv.trans σ) := by
  have key : ∀ d, ∀ s : M.Dart → M.Dart, (∀ y, s (s y) = y) →
      (∀ u, endColour u = endColour d → σ (faceNext edge u) = s (σ u)) →
      σ (mirrorCorner (faceNext (mirrorEdge edge) d)) = s (σ (mirrorCorner d)) := by
    intro d s hs hstep
    have e1 : mirrorCorner (faceNext (mirrorEdge edge) d) = edge (mirrorEnd d) := by
      refine Prod.ext rfl ?_
      show -(-(edge (mirrorEnd d)).2 - 1) - 1 = (edge (mirrorEnd d)).2
      ring
    have e2 : faceNext edge (edge (mirrorEnd d)) = mirrorCorner d := by
      rw [faceNext, hc.edge_edge]
      rfl
    have e3 := hstep (edge (mirrorEnd d))
      ((hc.colour_edge _).trans (Gadget.endColour_mirrorEnd d))
    rw [e2] at e3
    rw [e1, e3, hs]
  have hfl : ∀ d : Fin m × ZMod 4,
      mirrorCorner (d.1, bif endColour d then d.2 + 1 else d.2 + 3) =
        ((mirrorCorner d).1, bif endColour (mirrorCorner d) then (mirrorCorner d).2 + 1
          else (mirrorCorner d).2 + 3) ∧
      mirrorCorner (d.1, bif endColour d then d.2 + 3 else d.2 + 1) =
        ((mirrorCorner d).1, bif endColour (mirrorCorner d) then (mirrorCorner d).2 + 3
          else (mirrorCorner d).2 + 1) := fun d => by
    rw [endColour_mirrorCorner d]
    cases endColour d <;>
      refine ⟨Prod.ext rfl ?_, Prod.ext rfl ?_⟩ <;>
      simp only [mirrorCorner, cond_true, cond_false, Bool.not_true, Bool.not_false] <;>
      generalize d.2 = j <;> revert j <;> decide
  refine ⟨fun d hd => key d M.sA M.sA_sA fun u hu => h.lower u (hu.trans hd),
    fun d hd => key d M.sB M.sB_sB fun u hu => h.upper u (hu.trans hd), fun d => ?_, fun d => ?_,
    fun d => mem_mirrorBase.trans (h.mem_iff _)⟩
  · show M.fA (σ (mirrorCorner d)) = σ (mirrorCorner _)
    rw [(hfl d).1]
    exact h.fA_eq _
  · show M.fB (σ (mirrorCorner d)) = σ (mirrorCorner _)
    rw [(hfl d).2]
    exact h.fB_eq _

omit h in
/-- The mirror code has the other handedness. -/
theorem mirror_colour (y : M.Dart) :
    endColour ((mirrorEquiv.trans σ).symm y) = !endColour (σ.symm y) :=
  endColour_mirrorCorner _

end ReadsAs

end FloerAnalysis.BDC

end
