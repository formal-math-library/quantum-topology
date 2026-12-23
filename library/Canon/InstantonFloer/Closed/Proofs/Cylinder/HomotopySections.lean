/-
Bounded solutions of the equations of interpolating data and of its reversal are decaying sections.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameOrders
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyMoving
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTranspose
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingScale
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingSections
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SectionSubmodules

/-!
# Sections from bounded solutions of the equations of interpolating data

With gaps at both ends a bounded solution of the moving equation of interpolating data is the path
of fields of a decaying section in the kernel of the linearised operator, and a bounded solution of
the reversed equation with any term of order zero with exponential limits is, reversed in time,
that of a decaying section.  The adjoint term is such a term.

## Main results

* `FarTopology.InstantonClosed.Cylinder.linearizedOperator_mem_smoothPaths`: smooth images.
* `FarTopology.InstantonClosed.Cylinder.exists_sections_eq_homotopy`: the equation.
* `FarTopology.InstantonClosed.Cylinder.exists_sections_eq_reversed`: a reversed equation.
* `FarTopology.InstantonClosed.Cylinder.exists_sections_eq_adjoint`: the adjoint one.
-/

open Set Module Filter MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Topology RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') {A : ℝ → Form M}

omit [CompactSpace M] [T2Space M] in
/-- The frame rests outside the times in `[-1, 1]`. -/
theorem frame_eq_clamp (t : ℝ) : H.frame t = H.frame (max (-1) (min 1 t)) := by
  rcases le_total t (-1) with h | h
  · rw [max_eq_left ((min_le_right _ _).trans h), H.frame_left t (by linarith),
      H.frame_left (-1) (by norm_num)]
  rcases le_total 1 t with h1 | h1
  · rw [min_eq_left h1, max_eq_right (by norm_num), H.frame_right t h1, H.frame_right 1 le_rfl]
  · rw [min_eq_right h1, max_eq_right h]

variable [ConnectedSpace M] in
/-- **Bounded solutions in reversed time are decaying sections**, for any term of order zero with
exponential limits and gaps at both ends. -/
theorem exists_sections_eq_reversed {K : ℝ → End ℝ (PairFields e)}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : IsZeroOrderPath isConnection_trivial K B)
    {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {κ C μp μm : ℝ}
    (hκ : 0 < κ) (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
    (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))
    (hp : IsEndGap toCompletion (movingHessian e H.frame (-1)) Bp μp)
    (hm : IsEndGap toCompletion (movingHessian e H.frame 1) Bm μm)
    {x : ℝ →ᵇ Completion (PairFields e)}
    (hx : IsWeakPath toCompletion (fun t => movingHessian e H.frame (-t)) B 0 x) :
    ∃ c : smoothPaths M, (c : PairPath M) ∈ sections e ∧
      ∀ t, (smoothField e c t : Completion (PairFields e)) = x (-t) :=
  exists_sections_eq_reversed_frames H.smooth_frame zero_le_one
    (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) hB hκ hKp hKm hp hm hx

variable [ConnectedSpace M] (hA : ∀ t, IsConnection (A t))
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hB : IsZeroOrderPath isConnection_trivial (fun t => homotopyTerm H t (hA t)) B)
  {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {κ C μp μm : ℝ}
  (hκ : 0 < κ) (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
  (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))
  (hp : IsEndGap toCompletion (movingHessian e H.frame 1) Bp μp)
  (hm : IsEndGap toCompletion (movingHessian e H.frame (-1)) Bm μm)

include hB

/-- The linearised operator maps decaying sections to smooth paths. -/
theorem linearizedOperator_mem_smoothPaths {u : PairPath M} (hu : u ∈ sections e) :
    H.linearizedOperator A u ∈ smoothPaths M := by
  obtain ⟨As, hAs, hAj, -⟩ := exists_orderPaths (e := e) H.frame H.smooth_frame
    (frame_eq_clamp H)
  obtain ⟨δ, -, hb⟩ := mem_sections_iff.1 hu
  obtain ⟨w, hw, -, -⟩ := (isMovingOperator_linearizedOperator H hA).exists_value H.smooth_frame
    (a := 1) (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) hAs hAj hB
    (u := ⟨u, mem_smoothPaths_of_exp_smul hb⟩) hb
  exact hw ▸ w.2

include hκ hKp hKm hp hm

/-- **Bounded solutions are kernel sections.** -/
theorem exists_sections_eq_homotopy {x : ℝ →ᵇ Completion (PairFields e)}
    (hx : IsWeakPath toCompletion (movingHessian e H.frame) B 0 x) :
    ∃ u : smoothPaths M, (u : PairPath M) ∈ sections e ∧
      (∀ t, H.linearizedOperator A (u : PairPath M) t = 0) ∧
        ∀ t, (movingField H u t : Completion (PairFields e)) = x t := by
  obtain ⟨As, hAs, hAj, -⟩ := exists_orderPaths (e := e) H.frame H.smooth_frame
    (frame_eq_clamp H)
  obtain ⟨u, hu, hDu, hux⟩ := (isMovingOperator_linearizedOperator H hA).exists_sections_eq
    H.smooth_frame
    (a := 1) (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) hAs hAj
    (exists_eigenScale_movingHessian H.frame) hB hκ hKp hKm hp hm (g := 0)
    ((Set.ext_iff.1 coe_sectionsSubmodule _).1 (Submodule.zero_mem _)) x (by
      simpa only [map_zero, Pi.zero_apply, Completion.coe_zero, ← Pi.zero_def] using hx)
  exact ⟨u, hu, fun t => congrFun hDu t, hux⟩

/-- **Bounded solutions of the adjoint equation in reversed time are sections.** -/
theorem exists_sections_eq_adjoint
    {B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) {x : ℝ →ᵇ Completion (PairFields e)}
    (hx : IsWeakPath toCompletion (fun t => movingHessian e H.frame (-t)) B' 0 x) :
    ∃ c : smoothPaths M, (c : PairPath M) ∈ sections e ∧
      ∀ t, (smoothField e c t : Completion (PairFields e)) = x (-t) := by
  obtain ⟨D, hD, hDadj, hout⟩ := exists_reversed_adjoint H hA hB
  obtain rfl : B' = D := BoundedContinuousFunction.ext fun t => ContinuousLinearMap.ext fun p =>
    ext_inner_right ℝ fun q => (hadj t p q).trans (hDadj t p q).symm
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hKp 0 le_rfl)
  set C' := C + (‖B'‖ + ‖Bm‖ + ‖Bp‖) * Real.exp κ
  have hle : C ≤ C' := le_add_of_nonneg_right (by positivity)
  have hnear : ∀ (t : ℝ) (D : Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      ‖D‖ ≤ ‖Bm‖ + ‖Bp‖ → |t| ≤ 1 → ‖B' t - D‖ ≤ C' * Real.exp (-κ * |t|) := fun t D hD ht => by
    refine (norm_sub_le _ _).trans ((add_le_add (B'.norm_coe_le_norm t) hD).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (Real.exp_pos _).le)
    rw [mul_assoc, ← Real.exp_add, ← add_assoc]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by nlinarith))
  have hKp' : ∀ t, 0 ≤ t → ‖B' t - Bm‖ ≤ C' * Real.exp (-κ * t) := fun t ht => by
    rcases le_or_gt t 1 with h | h
    · simpa [abs_of_nonneg ht] using hnear t Bm (le_add_of_nonneg_right (norm_nonneg _))
        (by rwa [abs_of_nonneg ht])
    · rw [hout t fun h' => by linarith [h'.1], show -κ * t = κ * -t by ring]
      exact (hKm (-t) (by linarith)).trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)
  have hKm' : ∀ t, t ≤ 0 → ‖B' t - Bp‖ ≤ C' * Real.exp (κ * t) := fun t ht => by
    rcases le_or_gt (-1) t with h | h
    · simpa [abs_of_nonpos ht] using hnear t Bp (le_add_of_nonneg_left (norm_nonneg _))
        (by rw [abs_of_nonpos ht]; linarith)
    · rw [hout t fun h' => by linarith [h'.2], show κ * t = -κ * -t by ring]
      exact (hKp (-t) (by linarith)).trans (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)
  exact exists_sections_eq_reversed H hD hκ hKp' hKm' hm hp hx

end FarTopology.InstantonClosed.Cylinder
