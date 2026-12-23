/-
Small corrections of a path of constant data as trajectories.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedPairPoints
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PointMap

/-!
# Corrections as trajectories

For constant data let small decaying corrections of a path from `α` to a critical point, indexed
by a set in a normed space, solve the equation near it, Lipschitz in the parameter.  Their
transforms to the temporal gauge are trajectories from `α` to gauge images of the late end, with
the value of that end for small parameters, Lipschitz in the parameter, and forms orthogonal to
the orbit of the path read them to first order as they read the corrections.  No assumption on
the kernels is made, so these are the points of the local curves of trajectories of index two
before their normalisation.

* `FarTopology.InstantonClosed.exists_trajectoryPointMap`: the trajectories.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {H : Homotopy P π P π}
  {X : Type*} [NormedAddCommGroup X]

/-- **Corrections as trajectories**: Lipschitz on bounded sets, with the value of the late end for
small parameters, and read to first order by a form orthogonal to the orbit of the path. -/
theorem exists_trajectoryPointMap (hf : ∀ t, H.frame t = e) (hc : ∀ t, H.coeff t = 0)
    {α γ : Form M} (hα : IsConnection α) (hγ : γ ∈ criticalSet P π) {A : ℝ → Form M}
    (hA : IsEndPath e α γ A) {Ha : ℝ} (hAb : ∀ t i x, ‖A t i x‖ ≤ Ha) {W : Set X}
    (v : X → PairPath M) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hsec : ∀ w ∈ W, v w ∈ sections e)
    (heq : ∀ w ∈ W, ∀ t i x, deriv (fun s => A s i x) t -
      pathField e H.frame H.baseGradient t (A t) i x + (H.linearizedOperator A (v w) t).2 i x -
        (pathRemainder e H.frame H.baseGradient t (A t) (v w t)).2 i x = 0)
    (hsize : ∀ w ∈ W, ∀ t x, ‖(v w t).1 x‖ ≤ C * ‖w‖ * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v w t).1 x‖ ≤ C * ‖w‖ * Real.exp (-δ * |t|) ∧
        ‖(v w t).2 i x‖ ≤ C * ‖w‖)
    (hdiff : ∀ w ∈ W, ∀ w' ∈ W, ∀ t x,
      ‖(v w t).1 x - (v w' t).1 x‖ ≤ C * ‖w - w'‖ * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v w t).1 x - e.deriv i (v w' t).1 x‖ ≤
          C * ‖w - w'‖ * Real.exp (-δ * |t|) ∧
        ‖(v w t).2 i x - (v w' t).2 i x‖ ≤ C * ‖w - w'‖) :
    ∃ (Θ : X → C(ℝ × M, Fin 3 → ℍ[ℝ])) (r : ℝ), 0 < r ∧
      (∀ w ∈ W, ∃ (B : ℝ → Form M) (g : M → ℍ[ℝ]) (u : ℝ → M → ℍ[ℝ]),
        g ∈ gaugeGroup M ∧ IsFlowLine P π α (gaugeTransform e g γ) B ∧
        (‖w‖ ≤ r →
          perturbedChernSimons P π (gaugeTransform e g γ) = perturbedChernSimons P π γ) ∧
        (∀ t x i, Θ w (t, x) i = B t i x) ∧
        (∀ t, B t = gaugeTransform e (u t) (A t + (v w t).2)) ∧
        IsSmoothFamily u ∧ (∀ t, u t ∈ gaugeGroup M) ∧
        (∀ t x, HasDerivAt (fun s => u s x) (-(v w t).1 x * u t x) t) ∧
        ∀ x, Tendsto (fun t => u t x) atBot (𝓝 1)) ∧
      (∀ R, ∃ L, ∀ w ∈ W, ∀ w' ∈ W, ‖w‖ ≤ R → ‖w'‖ ≤ R → ∀ p i,
        ‖Θ w p i - Θ w' p i‖ ≤ L * ‖w - w'‖) ∧
      ContinuousOn Θ W ∧
      ∀ t (h : Form M), IsConnection h →
        (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
          l2Inner e (covDeriv e (A t) ψ) h = 0) →
        ∃ C' ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ w ∈ W, ∀ w' ∈ W, ‖w‖ ≤ ρ₀ → ‖w'‖ ≤ ρ₀ →
          |l2Inner e (pathForm (Θ w) t) h - l2Inner e (pathForm (Θ w') t) h -
              l2Inner e ((v w t).2 - (v w' t).2) h| ≤ C' * max ‖w‖ ‖w'‖ * ‖w - w'‖ := by
  classical
  have key : ∀ w ∈ W, ∃ (u : ℝ → M → ℍ[ℝ]) (g : M → ℍ[ℝ]), IsSmoothFamily u ∧
      (∀ t, u t ∈ gaugeGroup M) ∧ g ∈ gaugeGroup M ∧
      (∀ t x, HasDerivAt (fun s => u s x) (-(v w t).1 x * u t x) t) ∧
      (∀ x, Tendsto (fun t => u t x) atBot (𝓝 1)) ∧
      IsFlowLine P π α (gaugeTransform e g γ)
        fun t => gaugeTransform e (u t) (A t + (v w t).2) := fun w hw => by
    obtain ⟨u, g, h1, h2, h3, h4, h5, h6⟩ := exists_homotopy_isFlowLine_of_section H hα hγ.1
      hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 (hsec w hw) (heq w hw)
    refine ⟨u, g, h1, h2, h3, h4, h5, ?_⟩
    simpa only [hf] using (isFlowLine_constantData_iff hf hc _ _ _).1 h6
  choose u g hu hug hg hud hlim hflow using key
  let U : X → ℝ → M → ℍ[ℝ] := fun w => if hw : w ∈ W then u w hw else 1
  let Θ : X → C(ℝ × M, Fin 3 → ℍ[ℝ]) := fun w => if hw : w ∈ W then
    ⟨fun p i => gaugeTransform e (u w hw p.1) (A p.1 + (v w p.1).2) i p.2,
      continuous_pi fun i => ((hflow w hw).2.1 i).continuous⟩ else 0
  have hΘ : ∀ w ∈ W, ∀ t x i,
      Θ w (t, x) i = gaugeTransform e (U w t) (A t + (v w t).2) i x := fun w hw t x i => by
    simp only [Θ, U, dif_pos hw, ContinuousMap.coe_mk]
  have hU : ∀ w ∈ W, IsSmoothFamily (U w) ∧ (∀ t, U w t ∈ gaugeGroup M) ∧
      (∀ t x, HasDerivAt (fun s => U w s x) (-(v w t).1 x * U w t x) t) ∧
      ∀ x, Tendsto (fun t => U w t x) atBot (𝓝 1) := fun w hw => by
    simp only [U, dif_pos hw]
    exact ⟨hu w hw, hug w hw, hud w hw, hlim w hw⟩
  have hΛ : ∀ (_ : ℝ) (a c : Fin 3) (x : M), |e.transition e x a c| ≤ (1 : ℝ) := fun _ a c x => by
    rw [transition_self_eq_one]
    rcases eq_or_ne a c with rfl | h <;> simp [*]
  have hlip : ∀ R, ∃ L, ∀ w ∈ W, ∀ w' ∈ W, ‖w‖ ≤ R → ‖w'‖ ≤ R → ∀ p i,
      ‖Θ w p i - Θ w' p i‖ ≤ L * ‖w - w'‖ := fun R => by
    obtain ⟨L, hL⟩ := exists_norm_temporalPoint_sub_le (e := e) (F := fun _ => e) hΛ hAb hδ hC
      hsec hsize hdiff hU R
    refine ⟨L, fun w hw w' hw' hR hR' ⟨t, x⟩ i => ?_⟩
    rw [hΘ w hw, hΘ w' hw']
    exact hL w hw w' hw' hR hR' t x i
  have hread : ∀ t (h : Form M), IsConnection h →
      (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
        l2Inner e (covDeriv e (A t) ψ) h = 0) →
      ∃ C' ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ w ∈ W, ∀ w' ∈ W, ‖w‖ ≤ ρ₀ → ‖w'‖ ≤ ρ₀ →
        |l2Inner e (pathForm (Θ w) t) h - l2Inner e (pathForm (Θ w') t) h -
            l2Inner e ((v w t).2 - (v w' t).2) h| ≤ C' * max ‖w‖ ‖w'‖ * ‖w - w'‖ := by
    intro t h hh horth
    choose Hh hHh using fun i : Fin 3 =>
      (isCompact_univ (X := M)).exists_bound_of_continuousOn (hh i).1.continuous.continuousOn
    obtain ⟨C', ρ₀, hρ₀, hr⟩ := exists_abs_temporalPoint_reading_sub_le (F := fun _ => e) hΛ hAb
      hδ hC hsec hsize hdiff hU zero_le_one hA.1 (∑ i, |Hh i|)
    refine ⟨C', ρ₀, hρ₀, fun w hw w' hw' hρ hρ' => ?_⟩
    rw [l2Inner_pathForm_sub _ _ t fun i => (hh i).1.continuous]
    simp only [pathForm, hΘ w hw, hΘ w' hw']
    exact hr t h hh (fun i x => ((hHh i x (mem_univ x)).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |Hh i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))
      horth w hw w' hw' hρ hρ'
  obtain ⟨r, hr, hsame⟩ := exists_radius_perturbedChernSimons_transform (e := e) hγ hδ Ha
  refine ⟨Θ, r / (C + 1), by positivity, fun w hw => ?_, hlip,
    continuousOn_of_norm_sub_le hlip, hread⟩
  refine ⟨_, g w hw, u w hw, hg w hw, hflow w hw, fun hwr => ?_,
    fun t x i => by simp only [Θ, dif_pos hw, ContinuousMap.coe_mk], fun t => rfl, hu w hw,
    hug w hw, hud w hw, hlim w hw⟩
  obtain ⟨hs, hs', hre, hdec⟩ := hsec w hw
  obtain ⟨δ', hδ', hvb⟩ := (isExpSmall_iff_isFamilyBounded hs hs').1 hdec
  refine hsame hA hAb (hg w hw) (hflow w hw) (fun t => rfl) hs (fun t x => (hre t x).1) (hu w hw)
    (hug w hw) (hud w hw) (hlim w hw) (fun i x => tendsto_deriv_of_temporalGauge hs
      (fun t x => (hre t x).1) hδ' (fun n => (hvb n).1) (hud w hw) (hlim w hw) i x)
    (C * ‖w‖) ?_ fun t x => hsize w hw t x
  rw [le_div_iff₀ (by positivity)] at hwr
  nlinarith [norm_nonneg w]

end FarTopology.InstantonClosed

end
