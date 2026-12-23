/-
Coefficient families that are smooth jointly in centre and point.
-/
import Canon.Lemmas.Analysis.HeatParametrix.Family
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Smooth families from joint smoothness

A function of a centre in a normed space and a point, smooth jointly on an open set, gives on
every compact set of centres a smooth family in the sense of `HeatParametrix.IsSmoothFamily`.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace HeatParametrix

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {d : ℕ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The iterated derivative in the point of a jointly smooth function. -/
theorem iteratedFDeriv_slice {f : P × (Fin d → ℝ) → A} {O : Set (P × (Fin d → ℝ))}
    (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) {x : P} {z : Fin d → ℝ} (hz : (x, z) ∈ O) (m : ℕ) :
    iteratedFDeriv ℝ m (fun y => f (x, y)) z
      = (iteratedFDeriv ℝ m f (x, z)).compContinuousLinearMap
          fun _ => ContinuousLinearMap.inr ℝ P (Fin d → ℝ) := by
  set g := ContinuousLinearMap.inr ℝ P (Fin d → ℝ)
  set O' : Set (P × (Fin d → ℝ)) := (fun p => (x, 0) + p) ⁻¹' O
  have hO' : IsOpen O' := hO.preimage (continuous_const.add continuous_id)
  have hf' : ContDiffOn ℝ ∞ (fun p => f ((x, 0) + p)) O' :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn fun p hp => hp
  have hgz : g z ∈ O' := by simpa [g, O'] using hz
  have hpre : IsOpen (g ⁻¹' O') := hO'.preimage g.continuous
  have h := g.iteratedFDerivWithin_comp_right hf' hO'.uniqueDiffOn hpre.uniqueDiffOn hgz
    (i := m) (mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen m hpre hgz, iteratedFDerivWithin_of_isOpen m hO' hgz,
    iteratedFDeriv_comp_add_left] at h
  simpa [g, Function.comp_def] using h

/-- **Smooth families from joint smoothness.**  On a compact set `K` of centres, a function
smooth on an open set containing `K × closedBall 0 R` gives a smooth family. -/
theorem isSmoothFamily_of_contDiffOn {f : P × (Fin d → ℝ) → A} {O : Set (P × (Fin d → ℝ))}
    (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) {K : Set P} [CompactSpace K] {R : ℝ}
    (hsub : K ×ˢ Metric.closedBall 0 R ⊆ O) :
    IsSmoothFamily R (fun (x : K) z => f (x, z)) := by
  refine ⟨fun x z hz => ?_, fun m => ?_⟩
  · exact (hf.contDiffAt (hO.mem_nhds (hsub ⟨x.2, hz⟩))).comp z
      (contDiffAt_const.prodMk contDiffAt_id)
  have hc : ContinuousOn (fun p => iteratedFDeriv ℝ m f p) O :=
    (hf.continuousOn_iteratedFDerivWithin (mod_cast le_top) hO.uniqueDiffOn).congr
      fun p hp => (iteratedFDerivWithin_of_isOpen m hO hp).symm
  have hc2 : Continuous fun M : ContinuousMultilinearMap ℝ (fun _ : Fin m => P × (Fin d → ℝ)) A =>
      M.compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ P (Fin d → ℝ) :=
    (ContinuousMultilinearMap.compContinuousLinearMapL
      fun _ : Fin m => ContinuousLinearMap.inr ℝ P (Fin d → ℝ)).continuous
  refine (hc2.comp_continuousOn (hc.comp (f := fun q : K × (Fin d → ℝ) => ((q.1 : P), q.2))
    (by fun_prop) fun q hq => hsub ⟨q.1.2, hq.2⟩)).congr fun q hq => ?_
  exact iteratedFDeriv_slice hO hf (hsub ⟨q.1.2, hq.2⟩) m

end HeatParametrix
