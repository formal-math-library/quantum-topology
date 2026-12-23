import Canon.Lemmas.FurtherTheorems.TorusSplitting.TorusBand
import Canon.FurtherTheorems.TopologicalOrder.Statements
import Canon.Quantum.TorusTopologicalOrder.Proofs

/-!
# The lowest band of perturbed topologically ordered models: proof

The width of the band is bounded in `FurtherTheorems.TorusSplitting.exists_torus_band_le_exp`.
-/

open Quantum LatticeDynamics

namespace FurtherTheorems.TopologicalOrder

/-- **The lowest band is exponentially narrow** (Bravyi, Hastings, Michalakis).

Route: as in Bravyi, Hastings and Michalakis the perturbed model keeps a gap above its lowest
levels, and there the terms of the perturbed Hamiltonian are scalars up to a small error. The gap is
theirs (`FurtherTheorems.TorusSplitting.exists_torus_gap`, from
`LatticeDynamics.exists_torus_energyLevel_bounds`). Departure: the flow equations and the
quasi-adiabatic evolution of the whole perturbation have tails that decay less than exponentially,
so each term is treated by itself. The part of the perturbation in a large ball about it keeps its
compression to the lowest levels exactly scalar, because of TQO-1 for the ball
(`FurtherTheorems.TorusSplitting.exists_compression_of_near`); the rest is switched on by a flow that
uses the dynamics only up to a time proportional to the radius, and by the Lieb–Robinson bound it
does not reach the term (`FurtherTheorems.TorusSplitting.norm_compression_le_of_far`,
`FurtherTheorems.TorusSplitting.exists_norm_commutator_far_le`). -/
theorem torusModel_groundBand_le_exp_proved (D d r : ℕ) (c J μ : ℝ) (hc : 0 < c) (hJ : 0 < J)
    (hμ : 0 < μ) :
    ∃ ε₀ > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ Q : (Fin D → ZMod L) → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
        ∀ Lstar : ℝ, c * L ≤ Lstar → IsTopologicallyOrdered r Q Lstar (torusBall · r) →
        ∀ V : (Fin D → ZMod L) → ℕ → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
            EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
          (∀ u, ∀ s ∈ Finset.Icc 1 L, IsSelfAdjoint (V u s) ∧
            support (V u s) ⊆ (torusBall u s : Set (Fin D → ZMod L)) ∧
            ‖V u s‖ ≤ J * Real.exp (-(μ * s))) →
          ∀ ε : ℝ, |ε| < ε₀ →
            let g := Module.finrank ℂ (localGroundSpace (torusBall · r) Q Finset.univ)
            let H := (∑ u, Q u) + (ε : ℂ) • ∑ u, ∑ s ∈ Finset.Icc 1 L, V u s
            ∀ i j : Fin (Fintype.card ((Fin D → ZMod L) → Fin d)), (i : ℕ) < g → (j : ℕ) < g →
              energyLevel H j - energyLevel H i ≤ Real.exp (-(κ * L)) := by
  obtain ⟨η, hη, -, κ, hκ, L₀, hband⟩ := TorusSplitting.exists_torus_band_le_exp D r hμ hc
  refine ⟨η / J, div_pos hη hJ, κ, hκ, L₀, ?_⟩
  intro L _ hL Q Lstar hLs hT V hV ε hε g H
  rw [lt_div_iff₀ hJ] at hε
  refine hband L d hL Q Lstar hLs hT
    (fun u s => if s ∈ Finset.Icc 1 L then (ε : ℂ) • V u s else 0) (fun u s _ => ?_) H ?_
  · split_ifs with hs
    · obtain ⟨h1, h2, h3⟩ := hV u s hs
      refine ⟨isSelfAdjoint_ofReal_smul ε h1,
        SMulMemClass.smul_mem _ (mem_operatorNet_iff_support_subset.2 h2), ?_⟩
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      calc |ε| * ‖V u s‖ ≤ |ε| * (J * Real.exp (-(μ * s))) :=
            mul_le_mul_of_nonneg_left h3 (abs_nonneg ε)
        _ = |ε| * J * Real.exp (-(μ * s)) := by ring
        _ ≤ η * Real.exp (-(μ * s)) := mul_le_mul_of_nonneg_right hε.le (Real.exp_pos _).le
    · exact ⟨IsSelfAdjoint.zero (EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
        EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)), zero_mem _, by rw [norm_zero]; positivity⟩
  · simp only [H, Finset.smul_sum, ← Finset.sum_filter]
    refine congrArg _ (Finset.sum_congr rfl fun u _ => Finset.sum_congr ?_ fun s _ => rfl)
    ext s
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    omega

end FurtherTheorems.TopologicalOrder
