/-
Ambient isotopic curve diagrams are homotopic.
-/
import Canon.Lemmas.CurveDiagram.HomotopicTrans
import Canon.Lemmas.CurveDiagram.Reparam
import Mathlib.Topology.UnitInterval

/-!
# Ambient isotopy and homotopy of curve diagrams

An ambient isotopy moves a curve diagram through curve diagrams, so that ambient isotopic
diagrams are homotopic; the converse fails, since a homotopy may create crossings.

* `CurveDiagram.AmbientIsotopic.symm` : ambient isotopy of curve diagrams is symmetric; the
  isotopy is run backwards after the inverse of its last homeomorphism.
* `CurveDiagram.AmbientIsotopic.homotopic` : ambient isotopic diagrams are homotopic, by the
  images of the first diagram under the homeomorphisms of the isotopy.
* `CurveDiagram.homotopic_of_eqvGen` : diagrams joined by a chain of ambient isotopies are
  homotopic, in both directions.
-/

open Set

namespace CurveDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D D' : CurveDiagram I S P}

/-- Ambient isotopy of curve diagrams is symmetric: if the isotopy `h` carries `D` to `D'`, then
the homeomorphisms `h (1 - t) ∘ (h 1)⁻¹` form an isotopy which carries `D'` to `D`. -/
theorem AmbientIsotopic.symm (h : D.AmbientIsotopic D') : D'.AmbientIsotopic D := by
  obtain ⟨h, hc, h0, hP, hr⟩ := h
  have hP1 : ∀ x ∈ P, (h 1).symm x = x := fun x hx ↦ by
    rw [Homeomorph.symm_apply_eq, hP 1 x hx]
  refine ⟨fun t ↦ (h 1).symm.trans (h (unitInterval.symm t)), ?_, ?_, fun t x hx ↦ ?_, ?_⟩
  · exact hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      ((h 1).symm.continuous.comp continuous_snd))
  · ext x
    simp only [unitInterval.symm_zero, Homeomorph.trans_apply, Homeomorph.apply_symm_apply,
      Homeomorph.refl_apply]
    rfl
  · change h (unitInterval.symm t) ((h 1).symm x) = x
    rw [hP1 x hx, hP _ x hx]
  · have h1 := hr.symm_homeomorph (h 1)
    have h2 : (fun (c : Fin D'.nA ⊕ Fin D'.nL) (s : ℝ) ↦
        ((h 1).symm.trans (h (unitInterval.symm 1))) (D'.path c s)) =
        fun c s ↦ (h 1).symm (D'.path c s) := by
      funext c s
      rw [unitInterval.symm_one, h0]
      rfl
    rw [h2]
    exact h1

/-- Ambient isotopic curve diagrams are homotopic: the images of the first diagram under the
homeomorphisms of an ambient isotopy form a deformation. The homeomorphisms fix the marked
points, so that the ends of the arcs stay at their marked points and no other point of a curve
meets a marked point. -/
theorem AmbientIsotopic.homotopic (h : D.AmbientIsotopic D') : D.Homotopic D' := by
  obtain ⟨h, hc, h0, hP, hr⟩ := h
  refine ⟨{ F := fun c q ↦ h (projIcc (0 : ℝ) 1 zero_le_one q.1) (D.path c q.2)
            continuousOn := fun c ↦ ?_
            zero := fun c s _ ↦ ?_
            one := ?_
            periodic := fun j t s ↦ ?_
            end_mem := fun i t _ ↦ ?_
            notMem := fun c t _ s hs hmem ↦ ?_ }⟩
  · refine hc.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · exact ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
        continuous_fst).continuousOn
    · exact (D.contMDiffOn c).continuousOn.comp continuous_snd.continuousOn fun _ hq ↦ hq.2
  · change h (projIcc (0 : ℝ) 1 zero_le_one 0) (D.path c s) = D.path c s
    rw [projIcc_left]
    exact congrArg (fun g : S ≃ₜ S ↦ g (D.path c s)) h0
  · have h1 : (fun (c : Fin D.nA ⊕ Fin D.nL) (s : ℝ) ↦
        h (projIcc (0 : ℝ) 1 zero_le_one ((1 : ℝ), s).1) (D.path c s)) =
        fun c s ↦ h 1 (D.path c s) := by
      funext c s
      change h (projIcc (0 : ℝ) 1 zero_le_one 1) (D.path c s) = _
      rw [projIcc_right]
      rfl
    rw [h1]
    exact hr
  · change h _ (D.path (.inr j) (s + 1)) = h _ (D.path (.inr j) s)
    rw [D.periodic j s]
  · change h _ (D.path (.inl i) 0) ∈ P ∧ h _ (D.path (.inl i) 1) ∈ P
    rw [hP _ _ (D.end_mem i).1, hP _ _ (D.end_mem i).2]
    exact D.end_mem i
  · refine D.notMem c s hs (Or.inr ?_)
    have h1 : h (projIcc (0 : ℝ) 1 zero_le_one t) (D.path c s) ∈ P := hmem
    have h2 := hP (projIcc (0 : ℝ) 1 zero_le_one t) _ h1
    rw [(h (projIcc (0 : ℝ) 1 zero_le_one t)).injective h2] at h1
    exact h1

/-- Diagrams joined by a chain of ambient isotopies, taken in either direction, are homotopic,
the first to the second and the second to the first. -/
theorem homotopic_of_eqvGen (h : Relation.EqvGen AmbientIsotopic D D') :
    D.Homotopic D' ∧ D'.Homotopic D := by
  induction h with
  | rel D D' h => exact ⟨h.homotopic, h.symm.homotopic⟩
  | refl D => exact ⟨homotopic_refl D, homotopic_refl D⟩
  | symm D D' _ ih => exact ⟨ih.2, ih.1⟩
  | trans D D' D'' _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih'.2.trans ih.2⟩

end CurveDiagram
