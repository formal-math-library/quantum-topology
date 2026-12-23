/-
Framed tubes moved off finitely many circles.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Other.Proofs.Lemmas.Manifold.Loop.Avoidance
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.CurveCovers
import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.IsotopyDifferential

/-!
# Thin tubes off curves

An isotopy of a closed 3-manifold carries the thin tubes of a framed link off a closed set covered
by curves.

## Main results

* `BordismPresentation.Signature.exists_radius_disjoint`: tubes are thin off a closed set.
* `BordismPresentation.Signature.exists_isotopy_thin_disjoint`: moved thin tubes.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Canon

noncomputable section

namespace BordismPresentation.Signature

/-- Finitely many tubes whose cores avoid a closed set avoid it near the cores. -/
theorem exists_radius_disjoint {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {τ : ι → Circle × ℂ → X} (hτ : ∀ i, Continuous (τ i)) {S : Set X} (hS : IsClosed S)
    (hcore : ∀ i (z : Circle), τ i (z, 0) ∉ S) :
    ∃ δ, 0 < δ ∧ ∀ i (q : Circle × ℂ), ‖q.2‖ ≤ δ → τ i q ∉ S := by
  have hev : ∀ i, ∀ᶠ w in 𝓝 (0 : ℂ), ∀ z : Circle, τ i (z, w) ∉ S := fun i => by
    refine Eventually.mono (isCompact_univ.eventually_forall_of_forall_eventually
      fun z (_ : z ∈ univ) => ?_) fun w hw z => hw z (mem_univ z)
    exact (((hτ i).comp continuous_swap).continuousAt (x := ((0 : ℂ), z))).eventually
      (hS.isOpen_compl.eventually_mem (hcore i z))
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (eventually_all.2 hev)
  exact ⟨δ, hδ, fun i q hq => hball (mem_closedBall_zero_iff.2 hq) i q.1⟩

/-- An isotopy of the identity carries thin tubes off a closed set covered by curves. -/
theorem exists_isotopy_thin_disjoint {Y : BordismB.ClosedOrientedManifold 3} {ι : Type*}
    {θ : ι → Circle × ℂ → Y.carrier} (hθ : IsFramedLinkTubes Y.orientation.toOther θ)
    {S : Set Y.carrier} (hS : IsClosed S) (hSc : CoveredByCurves (𝓡 3) S) :
    ∃ Φ : ℝ → Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × Y.carrier => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × Y.carrier => (Φ p.1).symm p.2) ∧
      (∀ y, Φ 0 y = y) ∧ Y.orientation.Preserves Y.orientation (Φ 1) ∧
      ∃ δ, 0 < δ ∧ ∀ i (q : Circle × ℂ), ‖q.2‖ ≤ δ → Φ 1 (θ i q) ∉ S := by
  obtain ⟨C, hCc, hC, hSC⟩ := hSc
  have : Countable C := hCc.to_subtype
  have : Finite ι := hθ.finite
  have hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞
      fun t : ℝ => θ i (Circle.exp (2 * Real.pi * t), 0) := fun i =>
    (hθ.tube i).isLocalDiffeomorph.contMDiff.comp
      ((contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff).prodMk
        contMDiff_const)
  obtain ⟨g, ⟨Φ, h₁, h₂, h0, h1, -⟩, hd⟩ := exists_isIsotopicToIdIn_disjoint_periodic (W := univ) hS
    (k := fun γ : C => (γ : ℝ → Y.carrier)) (fun γ => hC γ γ.2)
    (hSC.trans (by simp [iUnion_subtype])) isOpen_univ (subset_univ _) hc
    (fun i t => by
      show θ i (Circle.exp (2 * Real.pi * (t + 1)), 0) = θ i (Circle.exp (2 * Real.pi * t), 0)
      rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one])
  have hcore : ∀ i (z : Circle), Φ 1 (θ i (z, 0)) ∉ S := fun i z => by
    refine disjoint_left.1 (hd i) ⟨_, ⟨(z : ℂ).arg / (2 * Real.pi), rfl⟩, ?_⟩
    rw [← h1]
    show Φ 1 (θ i (Circle.exp (2 * Real.pi * ((z : ℂ).arg / (2 * Real.pi))), 0)) = _
    rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
  have hpres : Y.orientation.Preserves Y.orientation (Φ 1) := by
    refine (Manifold.Orientation.preserves_toOther_iff _ _ _).1 fun y => ?_
    exact Manifold.preservesOrientation_slice (I := 𝓡 3) Y.orientation.toOther
      (G := fun p : ℝ × Y.carrier => Φ p.1 p.2) (S := univ) isOpen_univ h₁.contMDiffOn
      (fun z _ => h0 z)
      (fun s z _ => (((Φ s).isLocalDiffeomorph z).mfderivToContinuousLinearEquiv
        (by simp)).bijective) 1 (mem_univ y)
  obtain ⟨δ, hδ, h⟩ := exists_radius_disjoint (τ := fun i q => Φ 1 (θ i q))
    (fun i => (Φ 1).continuous.comp (hθ.tube i).isLocalDiffeomorph.contMDiff.continuous) hS hcore
  exact ⟨Φ, h₁, h₂, h0, hpres, δ, hδ, h⟩

end BordismPresentation.Signature

end
