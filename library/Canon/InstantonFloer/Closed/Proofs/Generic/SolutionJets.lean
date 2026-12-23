/-
Bounds of all derivatives of solutions, uniform in the sequences of perturbations.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.SolutionPieces
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ContinuationJets

/-!
# Jet bounds uniform in the sequences

The path of a sequence is bounded in every derivative by the norm of the sequence, so for bounded
sequences the data `withPath H q` have extra coefficients with the same bounds, and their
solutions with bounded velocity have the same bounds of all derivatives.

* `FarTopology.InstantonClosed.hasUniformSolutionJetBounds`: the bounds.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

omit [T2Space M] [CompactSpace M] in
/-- The extra coefficients of the data of a bounded sequence have uniform bounds. -/
theorem exists_tsum_iteratedDeriv_coeff_withPath_le (H : Homotopy P π P' π') (R : ℝ) :
    ∃ N : ℕ → ℝ, ∀ q : lp (fun _ : ℕ => P.Element) 1, ‖q‖ ≤ R → ∀ k t,
      ∑' i, P.weight i * |_root_.iteratedDeriv k ((withPath H q).coeff · i) t| ≤ N k := by
  have := P.completeSpace_element
  obtain ⟨hc, hb⟩ := contDiff_coefficientPath (P := P)
  choose C hC0 hC using hb
  choose K hK using H.coeff_bound
  refine ⟨fun k => K k + C k * R, fun q hq k t => ?_⟩
  set d : P.Element := _root_.iteratedDeriv k (coefficientPath P q) t
  have hd : ∀ i, _root_.iteratedDeriv k ((withPath H q).coeff · i) t =
      _root_.iteratedDeriv k (H.coeff · i) t + d.1 i := fun i => by
    obtain ⟨l, hl⟩ := exists_coefficient P i
    rw [show ((withPath H q).coeff · i) = (H.coeff · i) + (l ∘ coefficientPath P q) from
        funext fun s => by simp [withPath, addPath, hl],
      _root_.iteratedDeriv_add ((H.smooth_coeff i).of_le (by exact_mod_cast le_top)).contDiffAt
        ((l.contDiff.comp (hc q)).of_le (by exact_mod_cast le_top)).contDiffAt, ← hl d]
    simp only [d, _root_.iteratedDeriv, l.iteratedFDeriv_comp_left (hc q).contDiffAt (i := k)
      (by exact_mod_cast le_top)]
    rfl
  have hsum := PerturbationFamily.Element.summable P d
  have hle : ∀ i, P.weight i * |_root_.iteratedDeriv k ((withPath H q).coeff · i) t| ≤
      P.weight i * |_root_.iteratedDeriv k (H.coeff · i) t| + P.weight i * |d.1 i| := fun i => by
    rw [hd i, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (P.weight_pos i).le
  refine ((Summable.of_nonneg_of_le (fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)) hle
    ((hK k t).1.add hsum)).tsum_le_tsum hle ((hK k t).1.add hsum)).trans ?_
  rw [(hK k t).1.tsum_add hsum]
  refine add_le_add (hK k t).2 ?_
  show ‖d‖ ≤ C k * R
  rw [show ‖d‖ = ‖iteratedFDeriv ℝ k (coefficientPath P q) t‖ from
    norm_iteratedFDeriv_eq_norm_iteratedDeriv.symm]
  exact (hC k q t).trans (mul_le_mul_of_nonneg_left hq (hC0 k))

/-- **Bounds of all derivatives, uniform in the sequences.** -/
theorem hasUniformSolutionJetBounds [ConnectedSpace M] (H : Homotopy P π P' π') :
    HasUniformSolutionJetBounds H := by
  intro R V L δ hδ
  obtain ⟨N, hN⟩ := exists_tsum_iteratedDeriv_coeff_withPath_le H R
  obtain ⟨C, hC⟩ := exists_continuation_jet_bound H N V L hδ
  exact ⟨C, fun q hq => hC (withPath H q) rfl (hN q hq)⟩

end FarTopology.InstantonClosed
