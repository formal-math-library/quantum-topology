/-
Near a rigid solution the data at a nearby parameter have at most one rigid solution.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CoefficientSliceData
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedUniqueness
import Canon.InstantonFloer.Closed.Proofs.Gluing.IsolatedSolutions
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearGluedGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.RigidCount
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MovingMeanValue

/-!
# Uniqueness of rigid solutions at nearby parameters

In a family of paths of frames which are the first frame outside an interval, the frames near a
parameter have common bounds and are uniformly near those at it, so the gauge action is bounded
below near an irreducible solution and decaying solutions near it move at one integrable rate.
Where the adjoint equation along the rigid solutions near it has solutions of bounded integral,
two of them at one parameter are equal.

## Main results

* `FarTopology.InstantonClosed.eventually_norm_matForm_frames_sub_le`: the frames are uniformly
  near.
* `FarTopology.InstantonClosed.exists_radius_eventually_rigid_unique`: uniqueness.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {R : ℝ} {F : ℝ → ℝ → OrientedFrame o}
  (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
  (hFe : ∀ s t, R ≤ |t| → F s t = e) {s₀ : ℝ}

omit [MeasurableSpace M] [BorelSpace M] in
include hF hFe in
/-- **The components in nearby frames of one path are uniformly near.** -/
theorem eventually_norm_matForm_frames_sub_le {A : ℝ → Form M} (hA : IsSmoothPath A) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ s in 𝓝 s₀, ∀ t a x, ‖matForm ((F s t).transition e) (A t) a x -
      matForm ((F s₀ t).transition e) (A t) a x‖ ≤ ε := by
  have hsym : ∀ a b, Continuous fun p : (ℝ × ℝ) × M =>
      (F p.1.1 p.1.2).transition e p.2 a b := fun a b =>
    ((SeibergWitten.contMDiff_inv_frameMatrix_family (e' := fun q : ℝ × ℝ => (F q.1 q.2).toFun)
      e.isFrame (fun q => (F q.1 q.2).isFrame) hF a b).congr fun p =>
        (congrFun (congrFun (congrFun (inv_transition e (F p.1.1 p.1.2)) p.2) a) b).symm).continuous
  refine (eventually_all.2 fun a => IsCompact.eventually_forall_of_forall_eventually
    ((isCompact_Icc (a := -|R|) (b := |R|)).prod (isCompact_univ (X := M)))
    (P := fun s q => ‖matForm ((F s q.1).transition e) (A q.1) a q.2 -
      matForm ((F s₀ q.1).transition e) (A q.1) a q.2‖ ≤ ε) fun q _ => ?_).mono
      fun s hs t a x => ?_
  · have hA' : ∀ k, Continuous fun z : ℝ × ℝ × M => A z.2.1 k z.2.2 := fun k =>
      (hA k).continuous.comp continuous_snd
    have hc : Continuous fun z : ℝ × ℝ × M => ‖matForm ((F z.1 z.2.1).transition e) (A z.2.1) a
        z.2.2 - matForm ((F s₀ z.2.1).transition e) (A z.2.1) a z.2.2‖ :=
      ((continuous_finsetSum _ fun k _ =>
        (((hsym a k).comp ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))).smul (hA' k))).sub
        (continuous_finsetSum _ fun k _ =>
          (((hsym a k).comp (((continuous_const (y := s₀)).prodMk
            (continuous_fst.comp continuous_snd)).prodMk
              (continuous_snd.comp continuous_snd))).smul (hA' k)))).norm
    exact (hc.tendsto (s₀, q)).eventually (Iic_mem_nhds (by simpa using hε))
  · by_cases ht : t ∈ Icc (-|R|) |R|
    · exact hs a (t, x) ⟨ht, trivial⟩
    · have hR : R ≤ |t| := by
        rw [mem_Icc, ← abs_le, not_le] at ht
        exact (le_abs_self R).trans ht.le
      rw [hFe s t hR, hFe s₀ t hR, sub_self, norm_zero]
      exact hε.le

/-- The density of bounded frames lies between bounds of the bound alone. -/
theorem density_mem_Icc_of_isFramePathBounded
    {F : ℝ → OrientedFrame o} {D : ℝ} (hFb : IsFramePathBounded e F D)
    {G : ℝ → Form M → Form M} {K₂ : ℝ} (hDu : IsSliceData e F G K₂) (t : ℝ) (x : M) :
    density hDu t x ∈ Icc (6 * D ^ 3 + 1)⁻¹ (6 * D ^ 3) := by
  have hpos := det_transition_pos e (F t) x
  have hle : ∀ {f g : OrientedFrame o}, (∀ i j, |f.transition g x i j| ≤ D) →
      |(f.transition g x).det| ≤ 6 * D ^ 3 := fun h =>
    (Matrix.det_le (abv := AbsoluteValue.abs) fun i j => h i j).trans_eq
      (by simp [Nat.factorial])
  refine ⟨inv_anti₀ hpos ((le_abs_self _).trans ((hle fun i j =>
    (hFb.entries t x i j).1).trans (by simp))), ?_⟩
  have h := hle fun i j => (hFb.entries t x i j).2.1
  rw [← congrFun (inv_transition e (F t)) x, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv'] at h
  exact (le_abs_self _).trans h

variable [T2Space M] [ConnectedSpace M] {d : OrientationData P π}
  {a b : IrreducibleCriticalClass P π} {σ : ℝ → P.Element} {N : ℝ}

include hF hFe in
/-- **Two rigid solutions near a rigid one at a nearby parameter are equal**, where their
velocities decay uniformly and the adjoint equation along them has solutions of bounded
integral. -/
theorem exists_radius_eventually_rigid_unique (hR : 0 ≤ R) (hσ : Continuous σ) (hN : 0 ≤ N)
    (hσN : ∀ t, P.norm (σ t) ≤ N) {u₀ : ℝ → Form M}
    (hu₀ : u₀ ∈ rigidSolutions (F s₀) (fun t => P.gradient (σ t)) d a b)
    (hirr : ∀ t, IsIrreducible (F s₀ t) (u₀ t))
    (hdec : ∀ (s : ℕ → ℝ) (A : ℕ → ℝ → Form M), Tendsto s atTop (𝓝 s₀) →
      (∀ n, A n ∈ rigidSolutions (F (s n)) (fun t => P.gradient (σ t)) d a b) →
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x, ‖A n t i x - u₀ t i x‖ ≤ ε) →
      ∃ δ > 0, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ t i x,
        ‖formVelocity (A n) t i x‖ ≤ C * Real.exp (-δ * |t|))
    (hadj : ∃ c, 0 ≤ c ∧ ∃ r > 0, ∀ᶠ s in 𝓝 s₀,
      ∀ u ∈ rigidSolutions (F s) (fun t => P.gradient (σ t)) d a b,
        (∀ t i x, ‖u t i x - u₀ t i x‖ ≤ r) → ∀ (hu : ∀ t, IsConnection (u t)) (K₂ : ℝ)
          (hDu : IsSliceData e (F s) (fun t => P.gradient (σ t)) K₂),
          HasTestAdjoint hDu hu 0 c) :
    ∃ r > 0, ∀ᶠ s in 𝓝 s₀, ∀ u ∈ rigidSolutions (F s) (fun t => P.gradient (σ t)) d a b,
      ∀ u' ∈ rigidSolutions (F s) (fun t => P.gradient (σ t)) d a b,
        (∀ t i x, ‖u t i x - u₀ t i x‖ ≤ r) → (∀ t i x, ‖u' t i x - u₀ t i x‖ ≤ r) → u = u' := by
  by_contra hne
  push Not at hne
  have hev : ∀ n : ℕ, ∃ s, dist s s₀ < 1 / (n + 1 : ℝ) ∧
      ∃ u ∈ rigidSolutions (F s) (fun t => P.gradient (σ t)) d a b,
      ∃ u' ∈ rigidSolutions (F s) (fun t => P.gradient (σ t)) d a b,
        (∀ t i x, ‖u t i x - u₀ t i x‖ ≤ 1 / (n + 1 : ℝ)) ∧
        (∀ t i x, ‖u' t i x - u₀ t i x‖ ≤ 1 / (n + 1 : ℝ)) ∧ u ≠ u' := fun n =>
    (((hne (1 / (n + 1 : ℝ)) (by positivity))).and_eventually
      (Metric.ball_mem_nhds s₀ (show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity))).exists.imp
        fun s hs => ⟨hs.2, hs.1⟩
  choose s hs u hu u' hu' hn hn' hne' using hev
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hst : Tendsto s atTop (𝓝 s₀) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hs n).le) h0)
  have hclose : ∀ {v : ℕ → ℝ → Form M}, (∀ n t i x, ‖v n t i x - u₀ t i x‖ ≤ 1 / (n + 1 : ℝ)) →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x, ‖v n t i x - u₀ t i x‖ ≤ ε := fun {v} hv ε hε => by
    filter_upwards [h0.eventually (Iic_mem_nhds hε)] with n hn t i x
    exact (hv n t i x).trans hn
  obtain ⟨δ₁, hδ₁, C₁, hC₁⟩ := hdec s u hst hu (hclose hn)
  obtain ⟨δ₂, hδ₂, C₂, hC₂⟩ := hdec s u' hst hu' (hclose hn')
  set δ := min δ₁ δ₂
  set C := max |C₁| |C₂|
  have hexp : ∀ {δ' C' : ℝ}, δ ≤ δ' → |C'| ≤ C → ∀ t : ℝ,
      C' * Real.exp (-δ' * |t|) ≤ C * Real.exp (-δ * |t|) := fun {δ' C'} hδ' hC' t =>
    mul_le_mul ((le_abs_self C').trans hC') (Real.exp_le_exp.2
      (by nlinarith [abs_nonneg t])) (Real.exp_pos _).le ((abs_nonneg C').trans hC')
  -- common bounds of the frames
  obtain ⟨D, hD, hDb⟩ := exists_isFramePathBounded_family (e₀ := e) (e₁ := e) hF
    (isCompact_Icc (a := s₀ - 1) (b := s₀ + 1)) (c := -R) (d := R)
    (fun r _ t ht => hFe r t (by linarith [neg_le_abs t]))
    fun r _ t ht => hFe r t (by linarith [le_abs_self t])
  obtain ⟨K₂, hK₂, hslice⟩ := exists_isSliceData_of_entries (e := e) (P := P) hD hN
  have hwin : ∀ s t, t ∉ Icc (-R) R → pathVelocity e (F s) t = 0 := fun s t ht => by
    have hRt : R < |t| := lt_of_not_ge fun h => ht (abs_le.1 h)
    exact (pathVelocity_congr (((continuous_abs.tendsto t).eventually (eventually_gt_nhds hRt)).mono
      fun r hr => hFe s r hr.le)).trans (pathVelocity_const t)
  -- the gauge action near the solution
  obtain ⟨g₀, hg₀, hsol₀, -⟩ := id hu₀
  have hF₀ := isSmoothFramePath_member hF s₀
  have hD₀ := hDb s₀ ⟨by linarith, by linarith⟩
  obtain ⟨κ, hκ, r₁, hr₁, hgauge⟩ := exists_mul_norm_le_frameGauge_near (F := F s₀) hF₀.smooth hD
    (fun t x i k => (hD₀.entries t x i k).2.1)
    ((eventually_le_atBot (-R)).mono fun t ht => hFe s₀ t (by linarith [neg_le_abs t]))
    ((eventually_ge_atTop R).mono fun t ht => hFe s₀ t (by linarith [le_abs_self t]))
    ⟨hsol₀.1, hsol₀.2.1, hsol₀.2.2.2.1, hsol₀.2.2.2.2⟩ (isConnection_rep d a)
    (isConnection_gaugeTransform e hg₀ (isConnection_rep d b)) hirr (isIrreducible_rep d a)
    (isIrreducible_gaugeTransform (isIrreducible_rep d b) hg₀)
  -- one rate and one radius
  choose Sb hSb using fun i => ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn
      (f := fun p : ℝ × M => u₀ p.1 i p.2) (hsol₀.2.1 i).continuous.continuousOn
  set S₀ := ∑ i, |Sb i| + 1
  have hLb : ∀ t ∈ Icc (-R) R, ∀ i x, ‖u₀ t i x‖ ≤ S₀ - 1 := fun t ht i x =>
    ((hSb i (t, x) ⟨ht, trivial⟩).trans (le_abs_self _)).trans <| by
      simpa [S₀] using Finset.single_le_sum (f := fun k => |Sb k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
  obtain ⟨ν, Nn, K, hν, hν0, hNd, hNK, hrate⟩ := exists_uniform_rate_of_decay e (lo := -R)
    (hi := R) (Cv := D) (S₀ := S₀) hD (by positivity) (lt_min hδ₁ hδ₂) C
  obtain ⟨c, hc, r₀, hr₀, hA⟩ := hadj
  obtain ⟨r, hr, huniq⟩ := exists_uniform_radius_eq_of_phases_path (e := e) (K₂ := K₂) (K := K)
    (a := (6 * D ^ 3 + 1)⁻¹) (C := 6 * D ^ 3) hK₂ (by positivity) hκ hc (by positivity)
  have hnear := eventually_norm_matForm_frames_sub_le hF hFe (s₀ := s₀) hsol₀.2.1 (half_pos hr₁)
  obtain ⟨n, hJ, hnr, hnA, hv, hv', hd, hd'⟩ := ((hst.eventually (Icc_mem_nhds (sub_one_lt s₀)
    (lt_add_one s₀))).and <| (hst.eventually hnear).and <| (hst.eventually hA).and <|
      hC₁.and <| hC₂.and <| (hclose hn (min (r / 2) (min r₀ (min 1 (r₁ / 2 / (3 * D + 1)))))
        (by positivity)).and
      (hclose hn' (min (r / 2) (min r₀ (min 1 (r₁ / 2 / (3 * D + 1))))) (by positivity))).exists
  have hDn := hDb _ hJ
  have hFn := (isSmoothFramePath_member hF (s n)).smooth
  have hsl := hslice (F (s n)) hFn
    (fun t x i j => ⟨(hDn.entries t x i j).2.1, (hDn.entries t x i j).2.2.1⟩) σ hσ hσN
  obtain ⟨hVν, hmov⟩ := hrate (F (s n)) (hwin _) fun t x i j => by
    rw [pathVelocity_eq_neg hDn.toIsSmoothFramePath, Matrix.neg_apply, abs_neg]
    exact (hDn.velocity t x i j).1
  have hbd : ∀ v : ℝ → Form M, (∀ t i x, ‖v t i x - u₀ t i x‖ ≤
      min (r / 2) (min r₀ (min 1 (r₁ / 2 / (3 * D + 1))))) →
      ∀ t ∈ Icc (-R) R, ∀ i x, ‖v t i x‖ ≤ S₀ := fun v hv t ht i x => by
    have h1 := (hv t i x).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
    linarith [norm_le_norm_add_norm_sub' (v t i x) (u₀ t i x), hLb t ht i x]
  obtain ⟨g, -, hsol, -⟩ := id (hu n)
  obtain ⟨g', -, hsol', -⟩ := id (hu' n)
  have hadj := hnA (u n) (hu n)
    (fun t i x => (hd t i x).trans ((min_le_right _ _).trans (min_le_left _ _))) hsol.1 K₂ hsl
  refine hne' n (huniq hsl (show -R ≤ R by linarith) (hwin _)
    (density_mem_Icc_of_isFramePathBounded hDn hsl) hsol hsol'
    (fun t ψ => hgauge t (F (s n) t) (u n t) (hsol.1 t)
      (fun x i k => (hDn.entries t x i k).2.1) (fun i x => ?_) ψ)
    (ι := Fin 0) Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
    (fun ρ f l r' hlr hρ hρs => ?_) ν Nn hν hν0 hNd hNK hVν
    (fun t i x => ⟨hmov hsol (fun t i x => (hv t i x).trans
        (hexp (min_le_left _ _) (le_max_left _ _) t)) (hbd _ hd) t i x,
      hmov hsol' (fun t i x => (hv' t i x).trans
        (hexp (min_le_right _ _) (le_max_right _ _) t)) (hbd _ hd') t i x⟩)
    (fun t i x => ?_) fun i => i.elim0).symm
  · refine (norm_sub_le_norm_sub_add_norm_sub _
      (matForm ((F (s n) t).transition e) (u₀ t) i x) _).trans ?_
    have h1 := hnr t i x
    have h2 : ‖matForm ((F (s n) t).transition e) (u n t) i x -
        matForm ((F (s n) t).transition e) (u₀ t) i x‖ ≤ r₁ / 2 := by
      rw [← Pi.sub_apply, ← Pi.sub_apply, ← matForm_sub]
      refine (norm_matForm_apply_le hD (fun x a k => (hDn.entries t x a k).2.1)
        (fun a x => (hd t a x).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_right _ _)))) i x).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · obtain ⟨v, hv, m, e1, e2, e3, e4, e5⟩ := hadj ρ f l r' hlr hρ hρs
    exact ⟨v, hv, 0, e1, e2, e3, fun t x => by simpa using e4 t x, e5⟩
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (u₀ t i x) _).trans ?_
    rw [norm_sub_rev _ (u n t i x)]
    linarith [(hd t i x).trans (min_le_left _ _), (hd' t i x).trans (min_le_left _ _)]

end FarTopology.InstantonClosed

end
