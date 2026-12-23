/-
Proof of simultaneous uniformisation.
-/
import Canon.Hyperbolic.SimultaneousUniformisation.Proofs.Existence
import Canon.Hyperbolic.SimultaneousUniformisation.Proofs.Orientation
import Canon.Hyperbolic.SimultaneousUniformisation.Proofs.Setting
import Canon.Hyperbolic.SimultaneousUniformisation.Proofs.Solutions
import Canon.Hyperbolic.SimultaneousUniformisation.Proofs.Uniformised
import Canon.Hyperbolic.SimultaneousUniformisation.Statements

/-!
# Simultaneous uniformisation: the proof

A Fuchsian model of the surface is made holomorphic for the first structure by a symmetric solution
of the Beltrami equation; the dilatation of the second structure along the mirrored covering,
extended by zero, then has a solution that conjugates the deck group to the representation.

## Main results

* `Hyperbolic.simultaneous_uniformisation_proved`
-/

open Kleinian.Uniformisation
open scoped Manifold MatrixGroups ContDiff

namespace Hyperbolic

universe u

-- the instances that the statement finds, ahead of those of the larger imports here
attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 2000] ChainCompletePartialOrder.toPartialOrder
attribute [local instance 2000] HeytingAlgebra.toOrderBot

/-- Bers's simultaneous uniformisation, proved by solving the Beltrami equation of the glued
coefficient of the two structures.

Route: the argument of Bers.  The Fuchsian model is `Kleinian.Uniformisation.exists_planeModel`; it
is made holomorphic for `X` by `Kleinian.Uniformisation.exists_uniformised`, a departure from
quoting uniformisation, resting on `Kleinian.Uniformisation.exists_symmetric_lineSolution`.  The
measurable Riemann mapping theorem enters as `Kleinian.Uniformisation.exists_lineSolution` for
coefficients smooth off the real line, and gives `Kleinian.Uniformisation.exists_uniformises`; the
limit set is the curve by `Kleinian.Uniformisation.pslLimitSet_eq_image_realCircle`.  Uniqueness
extends lifts by Carathéodory's theorem, `Kleinian.Uniformisation.exists_riemann_extension`, and
the collapsing dynamics `Kleinian.Uniformisation.exists_collapsesTo`, and ends in
`Hyperbolic.UniformisesPair.exists_conj`; a departure is that the density of fixed points
in the limit set is never used. -/
theorem simultaneous_uniformisation_proved {S : Type u} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    [Fact (Module.finrank ℝ ℂ = 2)]
    {genus : ℕ} (hgenus : Surface.HasGenus S genus) (hgenus_two : 2 ≤ genus)
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) S) (X Y : Surface.ComplexStructure ℂ S)
    (hX : ∀ (s : S) (b : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) s)),
      b 1 = X.J s (b 0) →
        (b.reindex (finCongr Complex.finrank_real_complex.symm)).orientation = o.toFun s)
    (hY : ∀ (s : S) (b : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) s)),
      b 1 = Y.J s (b 0) →
        (b.reindex (finCongr Complex.finrank_real_complex.symm)).orientation = -o.toFun s)
    (s₀ : S) :
    ∃ ρ₀ : FundamentalGroup S s₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      ∀ ρ : FundamentalGroup S s₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
        UniformisesPair X Y ρ ↔
          ∃ a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ, ∀ γ, ρ γ = a * ρ₀ γ * a⁻¹ := by
  obtain ⟨Γ₀, q₀, -, hc₀, hs₀, hl₀, hpres, hfib, -, -⟩ := exists_planeModel o hgenus hgenus_two
  obtain ⟨q, hc, hs, hl, hXq, hdeck⟩ := exists_uniformised hc₀ hs₀ hl₀
    (im_pullTensor_planeMap_pos hl₀ hpres hX) fun z w h => by
      obtain ⟨M, hM, hMz⟩ := (hfib z w).1 h
      exact ⟨M, hMz, fun u => ((hfib u (M • u)).2 ⟨M, hM, rfl⟩).symm⟩
  have hYq := im_pullTensor_mirrorMap_pos hl (im_structureAt_mul_neg hX hY)
    fun z hz => by simp [hXq z hz]
  obtain ⟨Γ, K, hΓ, hK, hcov⟩ := exists_deckGroup hc.isLocalHomeomorph.isOpenMap hs hdeck
  obtain ⟨ρ₀, h₀⟩ := exists_uniformises hl hc hs hΓ hK hcov hXq hYq s₀
  exact ⟨ρ₀, fun ρ => ⟨fun h => h₀.exists_conj h hl hc hs hΓ hK hcov hXq hYq,
    fun ⟨_, ha⟩ => h₀.conj ha⟩⟩

end Hyperbolic
