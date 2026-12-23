import Canon.Lemmas.CassonGordon.ZeroSurgery.LiftTube

/-!
# Pushing the complement of the lift out of the half tube

The complement of the lift of a knot deforms, inside itself, to a map whose values avoid the half
tube: in the coordinates of a zero-framed tube the disc coordinate is pushed radially to norm at
least one half.  So a self-map of the complement that fixes every point off the half tube induces
the identity on the first homology.

## Main results

* `Knot.IsZeroSurgeryOfLift.IsZeroFramedTube.map_eq_id_of_fixed`: such maps induce the identity.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology Metric Set Topology
open SingularHomology

noncomputable section

namespace Knot.IsZeroSurgeryOfLift.IsZeroFramedTube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞}

open scoped Classical in
/-- The radial push of the disc coordinate of the tube to norm at least `s / 2`. -/
def pushOut (ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞) (s : ℝ)
    (x : M) : M :=
  if x ∈ ν.target then
    ν ((ν.symm x).1, max 1 (s / (2 * ‖(ν.symm x).2‖)) • (ν.symm x).2)
  else x

omit [T2Space M] in
omit [IsManifold (𝓡 3) ∞ M] in
/-- Nothing moves where the disc coordinate has norm at least `s / 2`. -/
theorem pushOut_eq_self {s : ℝ} {x : M}
    (h : x ∈ ν.target → s ≤ 2 * ‖(ν.symm x).2‖) : pushOut ν s x = x := by
  rw [pushOut]
  split_ifs with hx
  · have h' := h hx
    have hmax : max 1 (s / (2 * ‖(ν.symm x).2‖)) = 1 := by
      refine max_eq_left ?_
      rcases (by positivity : 0 ≤ 2 * ‖(ν.symm x).2‖).eq_or_lt with h0 | h0
      · rw [← h0, div_zero]
        exact zero_le_one
      · exact (div_le_one h0).2 h'
    rw [hmax, one_smul]
    exact ν.right_inv hx
  · rfl

omit [T2Space M] in
/-- The disc coordinate of a point of the complement of the lift in the tube. -/
theorem snd_symm_ne_zero (hν : IsZeroFramedTube K o p ν) {x : M} (hxt : x ∈ ν.target)
    (hx : p x ∉ K.carrier) : (ν.symm x).2 ≠ 0 := fun h0 => hx (by
  have e : ν ((ν.symm x).1, (ν.symm x).2) = x := ν.right_inv hxt
  rw [← e, h0, ← Circle.exp_arg (ν.symm x).1, hν.2.1]
  exact K.carrier_fin_one ▸ mem_range_self _)

omit [T2Space M] in
/-- The pushed coordinate stays in the disc. -/
theorem push_mem_source (hν : IsZeroFramedTube K o p ν) {s : ℝ} (hs : s ≤ 1) {x : M}
    (hxt : x ∈ ν.target) :
    ((ν.symm x).1, max 1 (s / (2 * ‖(ν.symm x).2‖)) • (ν.symm x).2) ∈ ν.source := by
  have hsrc : ν.symm x ∈ ν.source := ν.map_target hxt
  rw [hν.1] at hsrc ⊢
  refine ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩
  have hz := mem_ball_zero_iff.1 hsrc.2
  rw [norm_smul, Real.norm_of_nonneg (le_max_of_le_left zero_le_one)]
  rcases (norm_nonneg (ν.symm x).2).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact zero_lt_one
  · rw [max_mul_of_nonneg _ _ h0.le, one_mul]
    refine max_lt hz (lt_of_le_of_lt (le_of_eq ?_) (by linarith : s / 2 < 1))
    field_simp

omit [T2Space M] in
/-- The push keeps the complement of the lift. -/
theorem pushOut_mem (hν : IsZeroFramedTube K o p ν) {s : ℝ} (hs : s ≤ 1) {x : M}
    (hx : p x ∉ K.carrier) : p (pushOut ν s x) ∉ K.carrier := by
  rw [pushOut]
  split_ifs with hxt
  · exact hν.2.2.2.1 (_, _) (hν.push_mem_source hs hxt) (smul_ne_zero
      (zero_lt_one.trans_le (le_max_left _ _)).ne' (hν.snd_symm_ne_zero hxt hx))
  · exact hx

/-- The push is continuous. -/
theorem continuousOn_pushOut (hν : IsZeroFramedTube K o p ν) :
    ContinuousOn (fun q : ℝ × M => pushOut ν q.1 q.2) {q | q.1 ≤ 1 ∧ p q.2 ∉ K.carrier} := by
  rintro ⟨s, x⟩ ⟨hs, hx⟩
  by_cases hxt : x ∈ ν.target
  · -- in the tube the push is given by the formula
    have hev : ∀ᶠ q : ℝ × M in 𝓝[{q | q.1 ≤ 1 ∧ p q.2 ∉ K.carrier}] (s, x),
        q.2 ∈ ν.target :=
      nhdsWithin_le_nhds (continuousAt_snd.preimage_mem_nhds (ν.open_target.mem_nhds hxt))
    have hsy : ContinuousAt (fun q : ℝ × M => ν.symm q.2) (s, x) :=
      (ν.symm.contMDiffOn_toFun.continuousOn.continuousAt
        (ν.open_target.mem_nhds hxt)).comp (f := Prod.snd) continuousAt_snd
    have hz : (ν.symm x).2 ≠ 0 := hν.snd_symm_ne_zero hxt hx
    have hc : ContinuousAt (fun q : ℝ × M =>
        ((ν.symm q.2).1, max 1 (q.1 / (2 * ‖(ν.symm q.2).2‖)) • (ν.symm q.2).2)) (s, x) :=
      hsy.fst.prodMk ((continuousAt_const.max (continuousAt_fst.div
        (continuousAt_const.mul hsy.snd.norm)
          (mul_ne_zero two_ne_zero (norm_ne_zero_iff.2 hz)))).smul hsy.snd)
    have hν' : ContinuousAt ν
        ((ν.symm x).1, max 1 (s / (2 * ‖(ν.symm x).2‖)) • (ν.symm x).2) :=
      ν.contMDiffOn_toFun.continuousOn.continuousAt
        (ν.open_source.mem_nhds (hν.push_mem_source hs hxt))
    refine (ContinuousAt.comp_of_eq hν' hc rfl).continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hev] with q hq
      exact if_pos hq
    · exact if_pos hxt
  · -- away from the closed tube of radius one half nothing moves
    have hC : IsClosed (ν '' (univ ×ˢ closedBall (0 : ℂ) (1 / 2))) := by
      refine ((isCompact_univ.prod (isCompact_closedBall _ _)).image_of_continuousOn
        (ν.contMDiffOn_toFun.continuousOn.mono ?_)).isClosed
      rw [hν.1]
      exact prod_mono_right (closedBall_subset_ball (by norm_num))
    have hnot : ∀ q : ℝ × M, q.1 ≤ 1 → q.2 ∉ ν '' (univ ×ˢ closedBall (0 : ℂ) (1 / 2)) →
        pushOut ν q.1 q.2 = q.2 := fun q hq hq' => pushOut_eq_self fun hqt => by
      by_contra hlt
      exact hq' ⟨ν.symm q.2, ⟨mem_univ _, mem_closedBall_zero_iff.2 (by linarith [not_le.1 hlt])⟩,
        ν.right_inv hqt⟩
    have hxC : x ∉ ν '' (univ ×ˢ closedBall (0 : ℂ) (1 / 2)) := fun ⟨w, hw, hwx⟩ => hxt (hwx ▸
      ν.map_source (hν.1.symm.subset ⟨mem_univ _, closedBall_subset_ball (by norm_num) hw.2⟩))
    refine continuousWithinAt_snd.congr_of_eventuallyEq ?_ (hnot (s, x) hs hxC)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (continuousAt_snd.preimage_mem_nhds (hC.isOpen_compl.mem_nhds hxC))]
      with q hq hq'
    exact hnot q hq.1 hq'

/-- **Maps fixing the outside of the half tube induce the identity** on the first homology of
the complement of the lift. -/
theorem map_eq_id_of_fixed (hν : IsZeroFramedTube K o p ν)
    (g : C(↥((p ⁻¹' K.carrier)ᶜ), ↥((p ⁻¹' K.carrier)ᶜ)))
    (hg : ∀ x : ↥((p ⁻¹' K.carrier)ᶜ), (∀ q, halfTubeMap ν q ≠ (x : M)) → g x = x) :
    integralH1.map g = LinearMap.id := by
  let H : C(unitInterval × ↥((p ⁻¹' K.carrier)ᶜ), ↥((p ⁻¹' K.carrier)ᶜ)) :=
    ⟨fun q => ⟨pushOut ν q.1 q.2, hν.pushOut_mem q.1.2.2 q.2.2⟩,
      (hν.continuousOn_pushOut.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)) fun q => ⟨q.1.2.2, q.2.2⟩).subtype_mk _⟩
  let R : C(↥((p ⁻¹' K.carrier)ᶜ), ↥((p ⁻¹' K.carrier)ᶜ)) :=
    ⟨fun x => H (1, x), by fun_prop⟩
  have hid : integralH1.map R = LinearMap.id := by
    rw [← integralH1.map_id]
    refine (integralH1.map_eq_of_homotopic ⟨⟨H, fun x => Subtype.ext ?_, fun _ => rfl⟩⟩).symm
    exact pushOut_eq_self fun _ => by simp
  have hR : g.comp R = R := ContinuousMap.ext fun x => hg _ fun q hq => by
    change halfTubeMap ν q = pushOut ν (1 : unitInterval) (x : M) at hq
    rw [pushOut, Set.Icc.coe_one] at hq
    split_ifs at hq with hxt
    · have h1 := congrArg Prod.snd
        (ν.injOn (hν.shrink_mem_source _ _) (hν.push_mem_source le_rfl hxt) hq)
      have h2 := mul_normSq_radialShrink_lt (s := 4) (by norm_num) q.2
      have hz : 0 < ‖(ν.symm (x : M)).2‖ := norm_pos_iff.2 (hν.snd_symm_ne_zero hxt x.2)
      rw [Complex.normSq_eq_norm_sq,
        show ‖radialShrink 4 q.2‖ = _ from congrArg norm h1, norm_smul,
        Real.norm_of_nonneg (le_max_of_le_left zero_le_one)] at h2
      have h3 : (1 : ℝ) / 2 ≤
          max 1 (1 / (2 * ‖(ν.symm (x : M)).2‖)) * ‖(ν.symm (x : M)).2‖ := by
        rw [max_mul_of_nonneg _ _ hz.le]
        refine le_max_of_le_right (le_of_eq ?_)
        field_simp
      nlinarith
    · exact hxt (hq ▸ ν.map_source (hν.shrink_mem_source _ _))
  refine LinearMap.ext fun y => ?_
  calc integralH1.map g y = integralH1.map g (integralH1.map R y) := by
        rw [hid, LinearMap.id_apply]
    _ = integralH1.map R y := by rw [← integralH1.map_comp_apply, hR]
    _ = LinearMap.id y := by rw [hid]

end Knot.IsZeroSurgeryOfLift.IsZeroFramedTube
