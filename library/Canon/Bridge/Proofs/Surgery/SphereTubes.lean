/-
Every closed connected oriented three-manifold is the result of a surgery along tubes in the sphere.
-/
import Canon.Bridge.Proofs.CGP.SurgeryGluingCurves
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Lemmas.GaugeAnalysis.ContactExistence.TubeSurgery
import Canon.Lemmas.Knot.StereographicEquivalence

/-!
# Surgery along tubes in the three-sphere

## Main results

* `GaugeAnalysis.ContactSurgery.exists_isTubeSurgery`: a closed connected oriented three-manifold is the
  result of a surgery along tubes in the three-sphere.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.ContactSurgery

/-- **Every closed connected oriented three-manifold is the result of a surgery** along tubes in the
three-sphere that avoid a point. -/
theorem exists_isTubeSurgery {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (n : ℕ) (f : Fin n → ℝ × ℂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (σ : Fin n → ℝ × ℂ → M),
      IsTubeSurgery f ψ σ ∧ ∀ i q, f i q ≠ Knot.spherePole := by
  let N : BordismB.ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace N.toOther.carrier := ‹ConnectedSpace M›
  obtain ⟨L, τ, ψ, σ, -, -, h, -⟩ := CGP.exists_surgeryGluing_curves N.toOther
  have hS : ∀ x, Canon.toSphereThree x = Knot.stereoInv x := fun x => Subtype.ext (by
    rw [Knot.stereoInv_apply, Knot.norm_sq_eq_sum_three]
    rfl)
  have hcore : ∀ p, (∀ i t, Knot.stereoInv (τ i (t, 0)) ≠ p) ↔ p ∉ L.toLink.sphereImage := by
    intro p
    simp only [h.tubes.core, ← hS]
    refine ⟨fun hp hmem => ?_, fun hp i t ht => hp ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, ht⟩⟩
    obtain ⟨x, hx, rfl⟩ := hmem
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact hp i t rfl
  refine ⟨L.numComponents, fun i q => Knot.stereoInv (τ i q), ψ, σ, {
    contMDiff i := Knot.contMDiff_stereoInv.comp (h.tubes.smooth i).contMDiff
    periodic i t z := by rw [h.tubes.periodic]
    eq_imp i j p q hpq := h.tubes.eq_imp i j p q (Knot.stereoInv_injective hpq)
    mfderiv_ne_zero i t h0 := ?_
    exterior p hp := h.exterior_localDiffeomorph p ((hcore p).1 hp)
    exterior_injective := h.exterior_injective.mono fun p hp => (hcore p).1 hp
    solid i q := h.solid_localDiffeomorph i q
    solid_periodic := h.solid_periodic
    gluing i x hx := by
      have h1 := h.gluing i x.2.2 x.1 x.2.1 hx
      simp only [Canon.unitPoint, Circle.coe_exp, hS] at h1
      exact h1
    core_eq_imp := h.core_eq_imp
    core_ne i t p hp hpt := h.core_notMem i t ⟨p, (hcore p).1 hp, hpt.symm⟩
    cover y := (h.cover y).imp_left fun ⟨p, hp, hpy⟩ => ⟨p, (hcore p).2 hp, hpy⟩ },
    fun i q => Knot.stereoInv_ne_spherePole _⟩
  have h1 := ((Knot.contMDiff_stereoInv _).mdifferentiableAt (by simp)).hasMFDerivAt.comp
    (t, (0 : ℂ)) ((h.tubes.smooth i).differentiable (by simp) _).hasFDerivAt.hasMFDerivAt
  rw [show (fun q => Knot.stereoInv (τ i q)) = Knot.stereoInv ∘ τ i from rfl, h1.mfderiv] at h0
  have h2 := Knot.mfderiv_stereoInv_injective _ (h0.trans (map_zero _).symm)
  have h3 := (h.tubes.deriv_bijective i (t, 0)).1 (h2.trans (map_zero _).symm)
  simp at h3

end GaugeAnalysis.ContactSurgery
