/-
Isotopic diagrams of smooth curves have ambient isotopic points.
-/
import Canon.Bridge.Proofs.MarkedSkein.IsotopyStrands

/-!
# Isotopy of diagrams and ambient isotopy

A smooth family of diagrams moves, near each time, by ambient isotopies; as the real line is
connected, the diagrams at all times are ambient isotopic.  Hence the points of isotopic diagrams
are ambient isotopic in the surface, relative to the marked points.

## Main results

* `Canon.MarkedSurface.CurveDiagram.IsIsotopic.ambientIsotopic`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {T : Canon.MarkedSurface}

/-- The stages of a smooth family of diagrams are all ambient isotopic. -/
theorem ambientIsotopic_stage {n : ℕ} {isArc : Fin n → Bool} {Φ : Fin n → ℝ → ℝ → T.carrier}
    (hΦ : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => Φ i p.1 p.2)
      (univ ×ˢ paramDomain (isArc i)))
    (hT : ∀ s, IsTransverseMulticurve T isArc fun i => Φ i s) (s s' : ℝ) :
    _root_.MarkedSurface.AmbientIsotopic (T.marked : Set T.carrier) (familyStage isArc Φ s)
      (familyStage isArc Φ s') :=
  (isPreconnected_univ (α := ℝ)).induction₂
    (fun a b => _root_.MarkedSurface.AmbientIsotopic (T.marked : Set T.carrier)
      (familyStage isArc Φ a) (familyStage isArc Φ b))
    (fun a _ => by rw [nhdsWithin_univ]; exact eventually_ambientIsotopic_stage hΦ hT a)
    (fun _ _ _ _ _ _ h h' => _root_.MarkedSurface.exists_isotopy_trans h h')
    (fun _ _ _ _ h => _root_.MarkedSurface.exists_isotopy_symm h) (mem_univ s) (mem_univ s')

/-- Isotopic diagrams have ambient isotopic points. -/
theorem CurveDiagram.IsIsotopic.ambientIsotopic {D D' : CurveDiagram T} (h : D.IsIsotopic D') :
    _root_.MarkedSurface.AmbientIsotopic (T.marked : Set T.carrier) D.image D'.image := by
  induction h with
  | rel D D' hstep =>
    obtain ⟨Φ, ⟨hΦ, hT, h0⟩, h1⟩ := hstep
    have h := ambientIsotopic_stage hΦ hT 0 1
    rwa [show familyStage D.isArc Φ 0 = D.image from
        iUnion_congr fun i => image_congr fun t ht => h0 i ht,
      show familyStage D.isArc Φ 1 = D'.image from h1] at h
  | refl D => exact _root_.MarkedSurface.exists_isotopy_refl _ D.image
  | symm _ _ _ ih => exact _root_.MarkedSurface.exists_isotopy_symm ih
  | trans _ _ _ _ _ ih ih' => exact _root_.MarkedSurface.exists_isotopy_trans ih ih'

end Canon.MarkedSurface
