/-
The velocity of the glued trajectories at a broken pair.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ConstantData
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedVelocity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ChainJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CorrectedHalfLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PhaseVelocity

/-!
# The velocity along glued trajectories

Let trajectories be the transforms to the temporal gauge of the paths spliced from a pair of
trajectories at each length and corrected by small decaying sections, as the glued trajectories at
a broken pair are.  Their vector field at a time depends continuously on the length, uniformly in
the point, and is near the velocity of the first piece on windows about `0` and near that of the
second on windows about twice the length.  If the corrections decay, it lies below a rate whose
primitive takes values in one interval.

## Main results

* `FarTopology.InstantonClosed.eventually_vectorField_pair_sub_le`: continuity in the length.
* `FarTopology.InstantonClosed.exists_bound_vectorField_pair`: local bounds in the length.
* `FarTopology.InstantonClosed.continuousOn_vectorField_pair`: continuity at each point.
* `FarTopology.InstantonClosed.eventually_vectorField_pair_left`,
  `FarTopology.InstantonClosed.eventually_vectorField_pair_right`: the windows.
* `FarTopology.InstantonClosed.exists_rate_pair`: the rate.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}
  {α β γ : Form M} {A A' : ℝ → Form M} {δ T₁ : ℝ} {ρ : ℝ → ℝ} {v : ℝ → PairPath M}
  {u : ℝ → ℝ → M → ℍ[ℝ]} {B : ℝ → ℝ → Form M}
  (hA : IsFlowLine P π α β A) (hA' : IsFlowLine P π β γ A') (hβ : IsConnection β) (hδ : 0 < δ)
  (hρ : Tendsto ρ atTop (𝓝 0)) (hρK : ∃ K, ∀ T, T₁ ≤ T → ρ T ≤ K)
  (hsec : ∀ T, T₁ ≤ T → v T ∈ sections e)
  (hv : ∀ T, T₁ ≤ T → ∀ t x, ‖(v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
    ∀ i, ‖e.deriv i (v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧ ‖(v T t).2 i x‖ ≤ ρ T ∧
      ∀ k, ‖e.deriv k ((v T t).2 i) x‖ ≤ ρ T)
  (hd : ∀ T, T₁ ≤ T → ∀ T' ∈ Icc T (T + 1), ∀ t x,
    ‖(v T t).1 x - (v T' t).1 x‖ ≤ ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
    ∀ i, ‖e.deriv i (v T t).1 x - e.deriv i (v T' t).1 x‖ ≤
        ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
      ‖(v T t).2 i x - (v T' t).2 i x‖ ≤ ρ T * |T - T'| ∧
      ∀ k, ‖e.deriv k ((v T t).2 i) x - e.deriv k ((v T' t).2 i) x‖ ≤ ρ T * |T - T'|)
  (hu : ∀ T, T₁ ≤ T → IsSmoothFamily (fun t => (v T t).1) ∧ (∀ t x, ((v T t).1 x).re = 0) ∧
    IsSmoothFamily (u T) ∧ (∀ t, u T t ∈ gaugeGroup M) ∧
    (∀ t x, HasDerivAt (fun s => u T s x) (-(v T t).1 x * u T t x) t) ∧
    (∀ x, Tendsto (fun t => u T t x) atBot (𝓝 1)) ∧
    ∀ i x, Tendsto (fun t => e.deriv i (u T t) x) atBot (𝓝 0))
  (hB : ∀ T, T₁ ≤ T → ∀ t,
    B T t = gaugeTransform e (u T t) (preglue β A A' T (t - T) + (v T t).2))

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
include hsec in
/-- The forms of the sections are connections. -/
theorem isConnection_snd_section {T : ℝ} (hT : T₁ ≤ T) (t : ℝ) : IsConnection (v T t).2 :=
  fun i => ⟨contMDiff_slice (F := fun s => (v T s).2 i) ((hsec T hT).2.1 i) t,
    fun x => ((hsec T hT).2.2.1 t x).2 i⟩

omit [CompactSpace M] in
include hA hA' hβ hsec in
/-- The corrected spliced paths are smooth paths of connections. -/
theorem isSmoothPath_correctedPair {T : ℝ} (hT : T₁ ≤ T) :
    IsSmoothPath (fun t => preglue β A A' T (t - T) + (v T t).2) ∧
      ∀ t, IsConnection (preglue β A A' T (t - T) + (v T t).2) :=
  ⟨fun i => (((isSmoothPath_preglue hβ hA.2.1 hA'.2.1 T i).comp
    ((contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd))).add ((hsec T hT).2.1 i),
    fun t => (isConnection_preglue hβ hA.1 hA'.1 T _).add (isConnection_snd_section hsec hT t)⟩

omit [CompactSpace M] in
include hA hA' hβ in
/-- The spliced paths at a time are smooth in the length. -/
theorem isSmoothPath_pair_length (t : ℝ) :
    IsSmoothPath fun T => preglue β A A' T (t - T) := by
  simpa [sub_eq_add_neg] using isSmoothPath_preglue_length hβ hA.2.1 hA'.2.1 t (-1)

include hA hA' hβ hδ hρK hsec hv hd hu hB in
/-- **The velocity is continuous in the length**, uniformly in the point. -/
theorem eventually_vectorField_pair_sub_le {T : ℝ} (hT : T ∈ Ici T₁) (t : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ T' in 𝓝[Ici T₁] T, ∀ i x,
      ‖vectorField P π (B T' t) i x - vectorField P π (B T t) i x‖ ≤ ε := by
  classical
  set Q : ℝ → Form M := fun S => preglue β A A' S (t - S) + (v S t).2
  have hQ : ∀ S, T₁ ≤ S → IsConnection (Q S) := fun S hS =>
    (isSmoothPath_correctedPair hA hA' hβ hsec hS).2 t
  choose S₁ hS₁ using fun i => isCompact_univ.exists_bound_of_continuousOn
    ((hQ T hT) i).1.continuous.continuousOn
  choose S₂ hS₂ using fun i => isCompact_univ.exists_bound_of_continuousOn
    ((isConnection_vectorField P π (hQ T hT)) i).1.continuous.continuousOn
  have hsum : ∀ (S : Fin 3 → ℝ) i, S i ≤ ∑ j, |S j| := fun S i => (le_abs_self _).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (S j)) (Finset.mem_univ i))
  set W := ∑ j, |S₂ j|
  have hW : 0 ≤ W := Finset.sum_nonneg fun j _ => abs_nonneg _
  obtain ⟨L, hL, hvf⟩ := exists_norm_vectorField_sub_le_of_bound P π (∑ j, |S₁ j| + 1)
  set η := min 1 (ε / (2 * (L + 1)))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hLη : L * η ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hL).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  set η' := ε * δ / (16 * (W + 1))
  have hη' : 0 < η' := by positivity
  filter_upwards [self_mem_nhdsWithin, eventually_timeComponent_sub_le hd hρK hT hη',
    eventually_corrected_sub_le (f := e) (A := fun S s => preglue β A A' S (s - S)) hd hρK
      (isSmoothPath_pair_length hA hA' hβ) (fun S hS => isConnection_snd_section hsec hS)
      hT t hη] with T' hT' hclose hnear i x
  obtain ⟨hs, hre, hus, hg, hud, h1, h2⟩ := hu T hT
  obtain ⟨hs', hre', hus', hg', hud', h1', h2'⟩ := hu T' hT'
  have hw := hvf (Q T') (Q T) η (hQ T' hT') (hQ T hT) hη (fun j y => (hnear j y).1)
    (fun c j y => (hnear j y).2 c)
    (fun j y => by
      linarith [norm_le_norm_add_norm_sub' (Q T' j y) (Q T j y), hS₁ j y (mem_univ y),
        hsum S₁ j, (hnear j y).1, min_le_left 1 (ε / (2 * (L + 1)))])
    (fun j y => by linarith [hS₁ j y (mem_univ y), hsum S₁ j]) i x
  have hp := (norm_temporalGauge_sub_le (K := |ρ T|) hδ (abs_nonneg _) hs' hs hus' hus hre' hre hg'
    hg hud' hud i x (h1' x) (h1 x) (h2' i x) (h2 i x)
    (fun s => ((hv T hT s x).2 i).1.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le))
    (fun s => (hclose s x).1) (fun s => (hclose s x).2 i) t).1
  have hWx : ‖vectorField P π (Q T) i x‖ ≤ W := (hS₂ i x (mem_univ x)).trans (hsum S₂ i)
  rw [hB T' hT', hB T hT, vectorField_gaugeTransform_apply P π (hQ T' hT') (hg' t) i x,
    vectorField_gaugeTransform_apply P π (hQ T hT) (hg t) i x]
  have hn : ‖u T t x‖ = 1 := (hg t).2 x
  have hn' : ‖u T' t x‖ = 1 := (hg' t).2 x
  set p := u T t x
  set p' := u T' t x
  set w := vectorField P π (Q T) i x
  set w' := vectorField P π (Q T') i x
  rw [show star p' * w' * p' - star p * w * p =
    star p' * (w' - w) * p' + (star (p' - p) * w * p' + star p * w * (p' - p)) by
      simp only [star_sub]; noncomm_ring]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_add_le _ _)).trans ?_)
  simp only [norm_mul, norm_star, hn, hn', one_mul, mul_one]
  have hb := mul_le_mul hp hWx (norm_nonneg _) (by positivity)
  have hfin : 4 * (η' / δ) * W ≤ ε / 4 := by
    simp only [η']
    rw [div_div, ← mul_div_assoc, div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  nlinarith

include hA hA' hβ hδ hρK hsec hv hd hu hB in
/-- **The velocity is bounded near each length.** -/
theorem exists_bound_vectorField_pair {T : ℝ} (hT : T ∈ Ici T₁) (t : ℝ) :
    ∃ V : ℝ, ∀ᶠ T' in 𝓝[Ici T₁] T, ∀ i x, ‖vectorField P π (B T' t) i x‖ ≤ V := by
  have hc : IsConnection (B T t) := hB T hT t ▸
    isConnection_gaugeTransform e ((hu T hT).2.2.2.1 t)
      ((isSmoothPath_correctedPair hA hA' hβ hsec hT).2 t)
  obtain ⟨S, -, hS⟩ := (isConnection_vectorField P π hc).exists_norm_le
  exact ⟨S + 1, (eventually_vectorField_pair_sub_le hA hA' hβ hδ hρK hsec hv hd hu hB hT t
    one_pos).mono fun T' h i x => by
      linarith [norm_le_norm_add_norm_sub' (vectorField P π (B T' t) i x)
        (vectorField P π (B T t) i x), h i x, hS i x]⟩

include hA hA' hβ hδ hρK hsec hv hd hu hB in
/-- **The velocity at a point is continuous in the length.** -/
theorem continuousOn_vectorField_pair (t : ℝ) (i : Fin 3) (x : M) :
    ContinuousOn (fun T => vectorField P π (B T t) i x) (Ici T₁) := fun T hT =>
  Metric.tendsto_nhds.2 fun ε hε => (eventually_vectorField_pair_sub_le hA hA' hβ hδ hρK hsec hv
    hd hu hB hT t (half_pos hε)).mono fun T' h => by
      rw [dist_eq_norm]
      exact (h i x).trans_lt (half_lt_self hε)

include hA hA' hβ hδ hρ hρK hsec hv hd hu hB in
/-- The velocity is near that of a piece on windows on which the spliced paths are the piece. -/
theorem eventually_vectorField_pair_window {L : ℝ → Form M} {κ K : ℝ} (hL : IsSmoothPath L)
    (hL' : ∀ s, IsConnection (L s))
    (hPL : ∀ᶠ T in atTop, ∀ s ∈ Icc (-K) K, preglue β A A' T (κ * T + s - T) = L s)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T in atTop, ∀ s ∈ Icc (-K) K, ∀ i x,
      ‖vectorField P π (B T (κ * T + s)) i x - vectorField P π (L s) i x‖ ≤ ε := by
  obtain ⟨V, T₂, C, hT₂, -, -, -, -, hV, hVeq⟩ := exists_phaseField (κ := κ) (R := K) (f := e)
    (γ := fun T t => (v T t).1) (B := fun T t => preglue β A A' T (t - T) + (v T t).2) P π
    hδ hu (eventually_timeComponent_le hv) hρ
    (fun T hT ε hε => eventually_timeComponent_sub_le hd hρK hT hε)
    (fun T hT => isSmoothPath_correctedPair hA hA' hβ hsec hT)
    (fun T hT t ε hε => eventually_corrected_sub_le (A := fun S s => preglue β A A' S (s - S))
      hd hρK (isSmoothPath_pair_length hA hA' hβ)
      (fun S hS => isConnection_snd_section hsec hS) hT t hε)
    hL hL' (fun ε hε => eventually_corrected_window_sub_le
      (A := fun S s => preglue β A A' S (s - S)) hv hρ hPL hL'
      (fun S hS => isConnection_snd_section hsec hS) hε)
  filter_upwards [hV ε hε, eventually_ge_atTop T₂] with T h hT s hs i x
  have h' := h s hs i x
  rwa [hVeq T hT, ← hB T (hT₂.trans hT)] at h'

include hA hA' hβ hδ hρ hρK hsec hv hd hu hB in
/-- **About `0` the velocity is near that of the first trajectory.** -/
theorem eventually_vectorField_pair_left (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ t ∈ Icc (-K) K, ∀ i x,
      ‖vectorField P π (B T t) i x - vectorField P π (A t) i x‖ ≤ ε := by
  have h := eventually_vectorField_pair_window hA hA' hβ hδ hρ hρK hsec hv hd hu hB (κ := 0)
    (K := K) hA.2.1 hA.1 ((eventually_ge_atTop (K + 1)).mono fun T hT s hs => by
      rw [zero_mul, zero_add, preglue_of_le β A A' T (by linarith [hs.2]), sub_add_cancel]) hε
  simpa using h

include hA hA' hβ hδ hρ hρK hsec hv hd hu hB in
/-- **About twice the length the velocity is near that of the second trajectory.** -/
theorem eventually_vectorField_pair_right (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ t ∈ Icc (-K) K, ∀ i x,
      ‖vectorField P π (B T (2 * T + t)) i x - vectorField P π (A' t) i x‖ ≤ ε :=
  eventually_vectorField_pair_window hA hA' hβ hδ hρ hρK hsec hv hd hu hB (κ := 2)
    hA'.2.1 hA'.1 ((eventually_ge_atTop (K + 1)).mono fun T hT s hs => by
      rw [preglue_of_ge β A A' T (by linarith [hs.1]), show 2 * T + s - T - T = s by ring]) hε

include hA hA' hsec hu hB in
/-- **The rate along glued trajectories.**  If the corrections decay with their derivatives, the
velocity lies below a rate whose primitive takes values in one interval. -/
theorem exists_rate_pair [T2Space M] (hα : IsConnection α) (hγ : IsConnection γ)
    (hβc : β ∈ criticalSet P π)
    {δ₀ R : ℝ} (hδ₀ : 0 < δ₀)
    (hb : ∀ T, T₁ ≤ T → ∀ t i x, ‖(v T t).2 i x‖ ≤ R * Real.exp (-δ₀ * |t|) ∧
      ∀ k, ‖e.deriv k ((v T t).2 i) x‖ ≤ R * Real.exp (-δ₀ * |t|)) :
    ∃ K : ℝ, ∀ᶠ T in atTop, ∃ ν n : ℝ → ℝ, Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧
      (∀ t, HasDerivAt n (ν t) t) ∧ (∀ t, n t ∈ Icc 0 K) ∧
      ∀ t i x, ‖vectorField P π (B T t) i x‖ ≤ ν t := by
  obtain ⟨H, hf, hc⟩ := exists_constantData P π
  obtain ⟨K, hK⟩ := exists_rate_corrected_after H hα hβc hγ
    ((isFlowLine_constantData_iff hf hc α β A).2 hA) hA' hδ₀ R
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop T₁, eventually_ge_atTop 3] with T hT hT3
  obtain ⟨ν, n, hν, hν0, hn, hnK, -, hm⟩ := hK T hT3
  refine ⟨ν, n, hν, hν0, hn, hnK, fun t i x => ?_⟩
  have h := hm (fun s => (v T s).2) (u T) (isConnection_snd_section hsec hT) (hu T hT).2.2.2.1
    (hb T hT) t i x
  rw [hB T hT]
  simpa [moverForm, vectorField, pathGradient, Homotopy.baseGradient, hf, hc,
    transition_self_eq_one, matForm_one, ← add_smul] using h

end FarTopology.InstantonClosed

end
