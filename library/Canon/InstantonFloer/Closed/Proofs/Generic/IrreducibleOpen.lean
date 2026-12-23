/-
Irreducibility is an open condition for the supremum distance up to gauge.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GaugePoincare
import Canon.InstantonFloer.Closed.Proofs.Grading.Inputs
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallReducible
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeDistance
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovingFrame

/-!
# Irreducible connections are open

At an irreducible connection the gauge action is bounded below in square mean, and the bound moves
with the supremum of the connection.  A reducible connection has a parallel imaginary unit, on
which its gauge action vanishes.  So the connections near an irreducible one up to gauge are
irreducible.

## Main results

* `FarTopology.InstantonClosed.isIrreducible_matForm_iff`: any frame reads irreducibility.
* `FarTopology.InstantonClosed.exists_radius_isIrreducible`: irreducibility is open.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set InstantonFloer.Closed

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **Irreducibility is read in any frame**: a change of components commutes with the gauge
action. -/
theorem isIrreducible_matForm_iff (f : OrientedFrame o) (A : Form M) :
    IsIrreducible e (matForm (f.transition e) A) ↔ IsIrreducible f A := by
  refine forall₂_congr fun g _ => imp_congr_left ?_
  rw [gaugeTransform_matForm]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  simpa only [matForm_transition_symm] using congrArg (matForm (e.transition f)) h

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M]

/-- **Irreducibility is open**: the connections near an irreducible one up to gauge are
irreducible. -/
theorem exists_radius_isIrreducible {A : Form M} (hA : IsConnection A)
    (hirr : IsIrreducible e A) : ∃ ρ > 0, ∀ B (hB : IsConnection B),
      dist (GaugeSpace.point (e := e) B hB) (GaugeSpace.point A hA) < ρ → IsIrreducible e B := by
  obtain ⟨κ, hκ, hbd⟩ := exists_mul_norm_le_gaugeEnd hA hirr
  refine ⟨κ / (2 * ‖hessianBracket‖ + 1), by positivity, fun B hB hd => ?_⟩
  obtain ⟨g, hg, hgB⟩ := GaugeSpace.exists_gauge_of_dist_lt hB hA hd
  have hA' : IsConnection (gaugeTransform e g B) := isConnection_gaugeTransform e hg hB
  suffices h : IsIrreducible e (gaugeTransform e g B) by
    simpa only [gaugeTransform_star_gaugeTransform hg] using
      isIrreducible_gaugeTransform h (star_mem_gaugeGroup hg)
  intro k hk hfix
  by_contra hne
  push Not at hne
  obtain ⟨n, hn, hn1, hnd, -⟩ := exists_parallel_unit e hk hfix hne.1 hne.2
  have hpair : IsSmoothPair ((n, 0) : Pair M) :=
    ⟨hn, fun x => (hn1 x).1, fun _ => ⟨contMDiff_const, fun _ => rfl⟩⟩
  set ψ : functionFields e := ⟨ofPair e (n, 0) hpair, mem_functionFields.2 (by rw [toPair_ofPair])⟩
  have hψ : gaugeEnd hA' ψ = 0 := by
    refine Subtype.ext (toPair_injective (Prod.ext (mem_formFields.1 (gaugeEnd hA' ψ).2) ?_))
    rw [toPair_gaugeEnd, show (toPair ψ.1).1 = n from by rw [toPair_ofPair], Submodule.coe_zero,
      map_zero]
    funext a x
    simp only [covDeriv, hnd, Ring.lie_def, Prod.snd_zero, Pi.zero_apply]
    abel
  have h := norm_gaugeEnd_ge hA hA' (by positivity : (0 : ℝ) ≤ κ / (2 * ‖hessianBracket‖ + 1))
    (fun a x => (hgB a x).le) ψ (hbd ψ)
  rw [hψ, norm_zero] at h
  have hpos : 0 < κ - 2 * ‖hessianBracket‖ * (κ / (2 * ‖hessianBracket‖ + 1)) := by
    rw [sub_pos, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have h0 : toPair ψ.1 = 0 := by
    rw [show ψ = 0 from norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h hpos), Submodule.coe_zero,
      map_zero]
  obtain ⟨x⟩ : Nonempty M := inferInstance
  have hx := (hn1 x).2
  rw [toPair_ofPair] at h0
  rw [show n x = 0 from congrFun (congrArg Prod.fst h0) x, norm_zero] at hx
  exact zero_ne_one hx

end FarTopology.InstantonClosed

end
