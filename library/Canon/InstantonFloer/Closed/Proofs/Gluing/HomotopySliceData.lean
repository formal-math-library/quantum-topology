/-
Interpolating data as time dependent data on the fields of forms of the first frame.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingDynamics
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.AdjointUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GradientDerivBound
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionComposite

/-!
# Interpolating data on fields

The gradients of interpolating data have a chain rule, are covariant, are orthogonal to the orbits
with the curvature, have a slope continuous along smooth paths and a remainder of second order.
Their frames move only between the times `0` and `1`, so the velocity of the frames is bounded
and the density of the moving volume has positive bounds on both sides.

* `FarTopology.InstantonClosed.exists_isSliceData_homotopy`: the data.
* `FarTopology.InstantonClosed.exists_density_homotopy_mem_Icc`,
  `FarTopology.InstantonClosed.exists_abs_pathVelocity_homotopy_le`: the bounds.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- The derivative of the gradient is continuous along paths of perturbations, connections and
forms. -/
theorem continuous_gradientDeriv_paths (P : PerturbationFamily e) {σ : ℝ → P.Element}
    (hσ : Continuous σ) {A b : ℝ → Form M} (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t))
    (hb : IsSmoothPath b) (hb' : ∀ t, IsConnection (b t)) (a : Fin 3) :
    Continuous fun p : ℝ × M => P.gradientDeriv (σ p.1) (A p.1) (b p.1) a p.2 := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_gradientDeriv_le P
  refine continuous_iff_continuousAt.2 fun p => Metric.tendsto_nhds.2 fun η hη => ?_
  have hfix : ∀ᶠ q in 𝓝 p, dist (P.gradientDeriv (σ q.1) (A q.1) (b p.1) a q.2)
      (P.gradientDeriv (σ p.1) (A p.1) (b p.1) a p.2) < η / 2 :=
    ((continuous_gradientDeriv_path P hσ hA hA' (hb' p.1) a).tendsto p).eventually
      (Metric.ball_mem_nhds _ (half_pos hη))
  set N := ‖σ p.1‖ + 1
  have hN : ∀ᶠ s in 𝓝 p.1, ‖σ s‖ ≤ N :=
    (hσ.norm.tendsto p.1).eventually (Iic_mem_nhds (lt_add_one _))
  set ρ := η / 2 / (K * N + 1)
  have hρ : 0 < ρ := by positivity
  have hsup : ∀ᶠ s in 𝓝 p.1, ∀ i y, ‖b s i y - b p.1 i y‖ ≤ ρ := by
    refine eventually_all.2 fun i => ?_
    have hc : Continuous fun q : ℝ × M => ‖b q.1 i q.2 - b p.1 i q.2‖ :=
      ((hb i).continuous.sub ((hb' p.1 i).1.continuous.comp continuous_snd)).norm
    have h := IsCompact.eventually_forall_of_forall_eventually (x₀ := p.1)
      (P := fun s y => ‖b s i y - b p.1 i y‖ ≤ ρ) (isCompact_univ (X := M)) fun y _ =>
        ((hc.tendsto (p.1, y)).eventually (Iic_mem_nhds (by simpa using hρ)))
    exact h.mono fun s hs y => hs y (mem_univ y)
  filter_upwards [hfix, (continuous_fst.tendsto p).eventually (hN.and hsup)] with q hq hq'
  refine (dist_triangle _ (P.gradientDeriv (σ q.1) (A q.1) (b p.1) a q.2) _).trans_lt ?_
  have hd : IsConnection (b q.1 - b p.1) := by
    simpa [sub_eq_add_neg] using (hb' q.1).add ((hb' p.1).smul (-1))
  have h1 : dist (P.gradientDeriv (σ q.1) (A q.1) (b q.1) a q.2)
      (P.gradientDeriv (σ q.1) (A q.1) (b p.1) a q.2) ≤ η / 2 := by
    rw [dist_eq_norm, show b q.1 = b p.1 + (b q.1 - b p.1) by abel,
      gradientDeriv_add P (σ q.1) (hA' q.1) (hb' p.1) hd, Pi.add_apply, Pi.add_apply,
      add_sub_cancel_left]
    refine (hK (σ q.1) _ _ ρ (hA' q.1) hd hρ (fun i y => hq'.2 i y) a q.2).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq'.1 hK0) hρ.le).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

/-- The derivative of the gradient of interpolating data is continuous along smooth paths of
connections and forms. -/
theorem continuous_baseGradientDeriv_paths {B b : ℝ → Form M} (hB : IsSmoothPath B)
    (hB' : ∀ t, IsConnection (B t)) (hb : IsSmoothPath b) (hb' : ∀ t, IsConnection (b t))
    (a : Fin 3) : Continuous fun p : ℝ × M => baseGradientDeriv H p.1 (B p.1) (b p.1) a p.2 :=
  have hT : ∀ i k, IsSmoothFamily fun _ x => e.transition e' x i k := fun i k =>
    (contMDiff_transition e e' i k).comp contMDiff_snd
  ((((continuous_const.sub Real.smoothTransition.continuous).comp continuous_fst).smul
    (continuous_gradientDeriv_paths P (σ := fun _ => π) continuous_const hB hB' hb hb' a)).add
    ((Real.smoothTransition.continuous.comp continuous_fst).smul
      (continuous_finsetSum _ fun j _ =>
        ((contMDiff_inv_det_transpose e e' a j).continuous.comp continuous_snd).smul
          (continuous_gradientDeriv_paths P' (σ := fun _ => π') continuous_const
            (isSmoothPath_matForm hT hB) (fun t => isConnection_matForm e e' (hB' t))
            (isSmoothPath_matForm hT hb) (fun t => isConnection_matForm e e' (hb' t)) j)))).add
    (continuous_gradientDeriv_paths P (continuous_coeff_path H) hB hB' hb hb' a)

variable [T2Space M]

/-- **Interpolating data are data on fields.** -/
theorem exists_isSliceData_homotopy :
    ∃ K, 0 ≤ K ∧ IsSliceData e H.frame H.baseGradient K := by
  obtain ⟨K, hK, hrem⟩ := exists_norm_pathRemainder_le H
  obtain ⟨L, -, hL⟩ := exists_isBoundedGradient H
  refine ⟨K, hK, H.smooth_frame, hasLinearSlope_homotopy H, hasChainRule_baseGradient H,
    fun _ hg t _ hB => baseGradient_gaugeTransform H hg t hB,
    fun t _ hB => isConnection_baseGradient H t hB, hL.orth, fun Z b hZ hZ' hb hb' i => ?_,
    fun t A b hA hb R hR hbR hN => hrem t A b hA hb R hR hbR hN⟩
  have hT : ∀ j, Continuous fun p : ℝ × M => cofactorField e (H.frame p.1) p.2 i j := fun j => by
    simp only [cofactorField, fun t => congrFun (inv_transition e (H.frame t)),
      Matrix.smul_apply, smul_eq_mul, ← Matrix.transpose_nonsing_inv, Matrix.transpose_apply]
    exact ((contMDiff_det_transition H.smooth_frame).mul
      (contMDiff_transition_path_inv H.smooth_frame j i)).continuous
  refine (continuous_finsetSum (Finset.univ : Finset (Fin 3)) fun j _ =>
    (hT j).smul (continuous_baseGradientDeriv_paths H (isSmoothPath_components H hZ)
      (fun t => isConnection_matForm (H.frame t) e (hZ' t)) (isSmoothPath_components H hb)
      (fun t => isConnection_matForm (H.frame t) e (hb' t)) j)).congr fun p => ?_
  exact ((hasDerivAt_homotopyGradient_zero H p.1 (hZ' p.1) (hb' p.1) i p.2).deriv).symm

omit [T2Space M] in
/-- The velocity of the frames is bounded. -/
theorem exists_abs_pathVelocity_homotopy_le :
    ∃ C, 0 ≤ C ∧ ∀ t x i j, |pathVelocity e H.frame t x i j| ≤ C := by
  have hc : ∀ i j, Continuous fun p : ℝ × M => pathVelocity e H.frame p.1 p.2 i j := fun i j => by
    simp only [pathVelocity, Matrix.mul_apply, Matrix.of_apply,
      fun t : ℝ => congrFun (inv_transition e (H.frame t))]
    have hs : ∀ c, IsSmoothFamily fun t x => e.transition (H.frame t) x i c := H.smooth_frame i
    exact continuous_finsetSum _ fun c _ => (contMDiff_timeDeriv (hs c)).continuous.mul
      (contMDiff_transition_path_inv H.smooth_frame c j).continuous
  choose C hC using fun i j => exists_bound_of_eventually_const (hc i j)
    (f := fun t x => pathVelocity e H.frame t x i j)
    (fun t ht s hs => funext fun x => by
      show H.frameVelocity t x i j = H.frameVelocity s x i j
      rw [frameVelocity_eq_zero_of_notMem_Ioo H fun h => ht.not_gt h.1,
        frameVelocity_eq_zero_of_notMem_Ioo H fun h => hs.not_gt h.1])
    (fun t ht s hs => funext fun x => by
      show H.frameVelocity t x i j = H.frameVelocity s x i j
      rw [frameVelocity_eq_zero_of_notMem_Ioo H fun h => ht.not_gt h.2,
        frameVelocity_eq_zero_of_notMem_Ioo H fun h => hs.not_gt h.2])
  exact ⟨∑ i, ∑ j, |C i j|, by positivity, fun t x i j => (hC i j t x).trans <|
    (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun k => |C i k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun k => ∑ l, |C k l|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)))⟩

omit [T2Space M] in
/-- **The density of the moving volume has positive bounds.** -/
theorem exists_density_homotopy_mem_Icc {K : ℝ} (hD : IsSliceData e H.frame H.baseGradient K) :
    ∃ a C, 0 < a ∧ 0 ≤ C ∧ ∀ t x, density hD t x ∈ Icc a C := by
  have hd := contMDiff_det_transition (e := e) H.smooth_frame
  have hpos := fun t x => det_transition_pos e (H.frame t) x
  have hf : ∀ {f : ℝ → M → ℝ}, (∀ t s, H.frame t = H.frame s → f t = f s) →
      Continuous (fun p : ℝ × M => f p.1 p.2) → ∃ C, ∀ t x, |f t x| ≤ C := fun hcongr hc =>
    exists_bound_of_eventually_const hc
      (fun t ht s hs => hcongr t s (by rw [H.frame_left t ht.le, H.frame_left s hs.le]))
      (fun t ht s hs => hcongr t s (by rw [H.frame_right t ht.le, H.frame_right s hs.le]))
  obtain ⟨D, hDd⟩ := hf (f := fun t x => (e.transition (H.frame t) x).det)
    (fun t s h => by simp only [h]) hd.continuous
  obtain ⟨C, hC⟩ := hf (f := fun t x => ((e.transition (H.frame t) x).det)⁻¹)
    (fun t s h => by simp only [h]) (hd.continuous.inv₀ fun p => (hpos p.1 p.2).ne')
  refine ⟨(|D| + 1)⁻¹, |C|, by positivity, abs_nonneg _, fun t x => ⟨?_, ?_⟩⟩
  · exact inv_anti₀ (hpos t x)
      (by linarith [(le_abs_self _).trans ((hDd t x).trans (le_abs_self D))])
  · exact (le_abs_self _).trans ((hC t x).trans (le_abs_self C))

end FarTopology.InstantonClosed
