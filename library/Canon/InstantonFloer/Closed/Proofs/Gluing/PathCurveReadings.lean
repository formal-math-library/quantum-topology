/-
The derivatives of readings and of phases along curves of weighted paths in given frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.SectionPoint
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ModuliReading

/-!
# Curves of weighted paths along frames resting at both ends

The forms of weighted paths of pairs, read in frames which rest before and after two times, are
bounded by the paths.  So where points are transforms to the temporal gauge of a path moved by
sections which depend Lipschitz on a parameter, with forms differentiable in it in the supremum,
the readings by forms orthogonal to the orbit and the phases are differentiable in the parameter,
against every frame.

## Main results

* `FarTopology.InstantonClosed.exists_pathFormGraph`: the forms of weighted paths.
* `FarTopology.InstantonClosed.hasDerivAt_readings_of_pathSections`: the derivatives along a curve.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {F : ℝ → OrientedFrame o} (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  {R₀ : ℝ} (hFl : ∀ t, t ≤ -R₀ → F t = F (-R₀)) (hFr : ∀ t, R₀ ≤ t → F t = F R₀)
include hF hFl hFr


/-- **The forms of weighted paths of fields**: the pairs of a weighted path of fields and their
forms are a subspace on which the forms are bounded by the path. -/
theorem exists_pathFormGraph {n : ℕ} (hn : 3 ≤ n) {φ : ℝ → ℝ} {δ c : ℝ} (hδ : 0 ≤ δ)
    (hφ : ∀ t, δ * |t| - c ≤ φ t) :
    ∃ (W : Submodule ℝ ((ℝ →ᵇ Completion (PairFields e)) × (ℝ × M →ᵇ (Fin 3 → ℍ[ℝ])))) (C : ℝ),
      0 ≤ C ∧ (∀ z ∈ W, ‖z.2‖ ≤ C * ‖z.1‖) ∧
      ∀ (u : smoothPaths M) (w : ℝ →ᵇ Completion (PairFields e)),
        (∀ t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (pathPairFields e F u t) = Real.exp (-φ t) • w t) →
        ∃ b : ℝ × M →ᵇ (Fin 3 → ℍ[ℝ]),
          (w, b) ∈ W ∧ ∀ t x a, b (t, x) a = ((u : PairPath M) t).2 a x := by
  obtain ⟨C, hC, hb⟩ := exists_norm_le_weighted_pathPairFields hF hFl hFr hn hδ hφ
  let W : Submodule ℝ ((ℝ →ᵇ Completion (PairFields e)) × (ℝ × M →ᵇ (Fin 3 → ℍ[ℝ]))) :=
    { carrier := {z | ∃ u : smoothPaths M,
        (∀ t, (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (pathPairFields e F u t) = Real.exp (-φ t) • z.1 t) ∧
        ∀ t x a, z.2 (t, x) a = ((u : PairPath M) t).2 a x}
      zero_mem' := ⟨0, fun t => by simp, fun t x a => by simp⟩
      add_mem' := fun {z z'} hz hz' => by
        obtain ⟨u, hu, hu'⟩ := hz
        obtain ⟨v, hv, hv'⟩ := hz'
        exact ⟨u + v, fun t => by
          simp only [Prod.fst_add, BoundedContinuousFunction.coe_add, Pi.add_apply, smul_add]
          rw [← hu, ← hv]
          simp [map_add], fun t x a => by simp [hu', hv']⟩
      smul_mem' := fun r {z} hz => by
        obtain ⟨u, hu, hu'⟩ := hz
        exact ⟨r • u, fun t => by
          simp only [Prod.smul_fst, BoundedContinuousFunction.coe_smul]
          rw [smul_comm, ← hu]
          simp [map_smul], fun t x a => by simp [hu']⟩ }
  refine ⟨W, C, hC, fun z ⟨u, hu, hu'⟩ => ?_, fun u w hu => ?_⟩
  · refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun q =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    rw [hu' q.1 q.2 a]
    exact ((hb u u z.1 z.1 hu hu q.1 q.2).1.2 a).2.1
  · refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup
      (fun q : ℝ × M => fun a => ((u : PairPath M) q.1).2 a q.2)
      (continuous_pi fun a => (u.2.1.2 a).continuous) (C * ‖w‖) fun q =>
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a =>
          ((hb u u w w hu hu q.1 q.2).1.2 a).2.1, ⟨u, hu, fun t x a => rfl⟩, fun t x a => rfl⟩

omit [ConnectedSpace M] in

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M] in
/-- A frame rates against frames resting at both ends and against the first frame. -/
theorem exists_pathFrameRates (f : OrientedFrame o) :
    ∃ Λ, 0 ≤ Λ ∧ (∀ t a c x, |f.transition (F t) x a c| ≤ Λ) ∧
      ∀ (g : M → ℍ[ℝ]) x a, ‖f.deriv a g x‖ ≤ Λ * ∑ c, ‖e.deriv c g x‖ := by
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_abs_transition_le (e := e) hF hFl hFr
  obtain ⟨Λ', hΛ0', hΛ'⟩ := exists_abs_transition_le (e := f) (F := fun _ => e) (a₀ := 0) (b₀ := 1)
    (fun a b => (contMDiff_transition f e a b).comp contMDiff_snd) (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨Λe, hΛe0, hΛe⟩ := exists_abs_transition_le (e := e) (F := fun _ => f) (a₀ := 0) (b₀ := 1)
    (fun a b => (contMDiff_transition e f a b).comp contMDiff_snd) (fun _ _ => rfl) fun _ _ => rfl
  refine ⟨max (3 * (Λ * Λ')) Λe, le_max_of_le_right hΛe0, fun t a c x => ?_, fun g x a => ?_⟩
  · rw [transition_apply_eq_sum e f (F t) x a c]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_card_nsmul _ _ (Λ * Λ') fun b _ => ?_)).trans
        (le_of_eq_of_le (by simp) (le_max_left _ _))
    rw [abs_mul]
    exact mul_le_mul (hΛ t a b x) (hΛ' 0 b c x) (abs_nonneg _) hΛ0
  · rw [deriv_eq_sum_transition e f, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right ((hΛe 0 a c x).trans (le_max_right _ _)) (norm_nonneg _))

omit [T2Space M] [ConnectedSpace M] in
/-- **The derivatives of the readings and of the phases along a curve of corrections.**  Where the
points are transforms to the temporal gauge of the solution moved by sections which depend
Lipschitz on the parameter, with forms differentiable in the parameter in the supremum. -/
theorem hasDerivAt_readings_of_pathSections {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    {G : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} {v : ℝ → PairPath M} {u : ℝ → ℝ → M → ℍ[ℝ]}
    {b : ℝ → ℝ × M →ᵇ (Fin 3 → ℍ[ℝ])} {L' : ℝ × M →ᵇ (Fin 3 → ℍ[ℝ])} {r δ K : ℝ} (hδ : 0 < δ)
    (hK : 0 ≤ K)
    (hu : ∀ᶠ s in 𝓝 r, v s ∈ sections e ∧ IsSmoothFamily (u s) ∧ (∀ t, u s t ∈ gaugeGroup M) ∧
      (∀ t x, HasDerivAt (fun q => u s q x) (-(v s t).1 x * u s t x) t) ∧
      (∀ x, Tendsto (fun t => u s t x) atBot (𝓝 1)) ∧
      (∀ t x i, G s (t, x) i = gaugeTransform (F t) (u s t) (A t + (v s t).2) i x) ∧
      (∀ t x i, b s (t, x) i = (v s t).2 i x))
    (hsize : ∀ t x, ‖(v r t).1 x‖ ≤ K * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v r t).1 x‖ ≤ K * Real.exp (-δ * |t|))
    (hdiff : ∀ᶠ s in 𝓝 r, ∀ t x,
      ‖(v s t).1 x - (v r t).1 x‖ ≤ K * |s - r| * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v s t).1 x - e.deriv i (v r t).1 x‖ ≤ K * |s - r| * Real.exp (-δ * |t|) ∧
        ‖(v s t).2 i x - (v r t).2 i x‖ ≤ K * |s - r|)
    (hb : HasDerivAt b L' r) :
    (∀ (f : OrientedFrame o) t (h : Form M), IsConnection h →
      (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
        l2Inner f (fun i x => covDeriv (F t) (pathForm (G r) t) ψ i x) h = 0) →
      HasDerivAt (fun s => l2Inner f (pathForm (G s) t) h)
        (l2Inner f (fun i x => star (u r t x) * L' (t, x) i * u r t x) h) r) ∧
    ∀ (f : OrientedFrame o) (ρ : ℝ → ℝ) (R κ : ℝ) (V : ℝ → ℝ → Form M) (T : ℝ), Continuous ρ →
      (∀ s, R < |s| → ρ s = 0) → (∀ i, Continuous fun q : ℝ × M => V T q.1 i q.2) →
      (∀ s, |s| ≤ R → IsConnection (V T (κ * T + s)) ∧
        ∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → l2Inner f (fun i y =>
          covDeriv (F (κ * T + s)) (pathForm (G r) (κ * T + s)) ψ i y)
            (V T (κ * T + s)) = 0) →
      HasDerivAt (fun s => neckPhase f ρ κ V T (G s))
        (-κ * ∫ s, ρ s * l2Inner f (fun i y => star (u r (κ * T + s) y) * L' (κ * T + s, y) i *
          u r (κ * T + s) y) (V T (κ * T + s))) r := by
  have hfr : ∀ f : OrientedFrame o, ∃ Λ K' : ℝ, 0 ≤ Λ ∧ 0 ≤ K' ∧
      (∀ t a c x, |f.transition (F t) x a c| ≤ Λ) ∧
      (∀ᶠ s in 𝓝 r, (∀ t, IsConnection (A t + (v s t).2)) ∧ IsSmoothFamily (fun t => (v s t).1) ∧
        (∀ t x, ((v s t).1 x).re = 0) ∧ IsSmoothFamily (u s) ∧ (∀ t, u s t ∈ gaugeGroup M) ∧
        (∀ t x, HasDerivAt (fun q => u s q x) (-(v s t).1 x * u s t x) t) ∧
        (∀ x, Tendsto (fun t => u s t x) atBot (𝓝 1)) ∧
        ∀ a x, Tendsto (fun t => f.deriv a (u s t) x) atBot (𝓝 0)) ∧
      (∀ t x, ‖(v r t).1 x‖ ≤ K' * Real.exp (-δ * |t|) ∧
        ∀ a, ‖f.deriv a (v r t).1 x‖ ≤ K' * Real.exp (-δ * |t|)) ∧
      (∀ᶠ s in 𝓝 r, ∀ t x,
        ‖(v s t).1 x - (v r t).1 x‖ ≤ K' * |s - r| * Real.exp (-δ * |t|) ∧
        ∀ a, ‖f.deriv a (v s t).1 x - f.deriv a (v r t).1 x‖ ≤
            K' * |s - r| * Real.exp (-δ * |t|) ∧
          ‖(A t + (v s t).2) a x - (A t + (v r t).2) a x‖ ≤ K' * |s - r|) := fun f => by
    obtain ⟨Λ, hΛ, hT, hd⟩ := exists_pathFrameRates hF hFl hFr f
    refine ⟨Λ, (3 * Λ + 1) * K, hΛ, by positivity, hT, hu.mono fun s hs => ?_, fun t x => ?_,
      ((hdiff.and hu).mono fun s hs t x => ?_)⟩
    · obtain ⟨hv, hus, hug, hud, hlim, -, -⟩ := hs
      refine ⟨fun t a => ⟨(hA t a).1.add (contMDiff_slice (F := fun t x => (v s t).2 a x)
        (hv.2.1 a) t), fun x => by simp [(hA t a).2 x, (hv.2.2.1 t x).2 a]⟩, hv.1,
        fun t x => (hv.2.2.1 t x).1, hus, hug, hud, hlim, fun a x => ?_⟩
      obtain ⟨δ', hδ', hvb⟩ := (isExpSmall_iff_isFamilyBounded hv.1 hv.2.1).1 hv.2.2.2
      simp only [deriv_eq_sum_transition e f]
      simpa using tendsto_finsetSum Finset.univ fun c _ =>
        (tendsto_deriv_of_temporalGauge hv.1 (fun t x => (hv.2.2.1 t x).1) hδ'
          (fun n => (hvb n).1) hud hlim c x).const_smul (e.transition f x a c)
    · obtain ⟨h1, h2⟩ := hsize t x
      have hE := Real.exp_pos (-δ * |t|)
      refine ⟨h1.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hK (by linarith)) hE.le),
        fun a => (hd _ x a).trans ((mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun c _ => h2 c) hΛ).trans ?_)⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      nlinarith [mul_nonneg hK hE.le]
    · obtain ⟨h1, h2⟩ := hs.1 t x
      have hE := Real.exp_pos (-δ * |t|)
      have h0 : 0 ≤ K * |s - r| := by positivity
      refine ⟨h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hK (by linarith)) (abs_nonneg _)) hE.le), fun a => ⟨?_, ?_⟩⟩
      · rw [← deriv_fun_sub_apply
          ((contMDiff_slice (F := fun t x => (v s t).1 x) hs.2.1.1 t x).mdifferentiableAt (by simp))
          ((contMDiff_slice (F := fun t x => (v r t).1 x) hu.self_of_nhds.1.1 t x).mdifferentiableAt
            (by simp)) a]
        refine (hd _ x a).trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_)
          hΛ).trans (show Λ * ∑ _c : Fin 3, K * |s - r| * Real.exp (-δ * |t|) ≤ _ from ?_))
        · rw [deriv_fun_sub_apply
            ((contMDiff_slice (F := fun t x => (v s t).1 x) hs.2.1.1 t x).mdifferentiableAt
              (by simp))
            ((contMDiff_slice (F := fun t x => (v r t).1 x) hu.self_of_nhds.1.1 t
              x).mdifferentiableAt (by simp)) c]
          exact (h2 c).1
        · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]
          nlinarith [mul_nonneg h0 hE.le]
      · simp only [Pi.add_apply, add_sub_add_left_eq_sub]
        exact ((h2 a).2).trans (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hK (by linarith)) (abs_nonneg _))
  have hF : ∀ᶠ s in 𝓝 r, ∀ t x i,
      G s (t, x) i = gaugeTransform (F t) (u s t) (A t + (v s t).2) i x :=
    hu.mono fun s hs => hs.2.2.2.2.2.1
  have hβ : ∀ ε > 0, ∀ᶠ s in 𝓝 r, ∀ t a x, ‖(A t + (v s t).2) a x - (A t + (v r t).2) a x -
      (s - r) • L' (t, x) a‖ ≤ ε * |s - r| := fun ε hε => by
    filter_upwards [(hasDerivAt_iff_isLittleO.1 hb).def hε, hu] with s hs hus t a x
    rw [Real.norm_eq_abs] at hs
    refine le_trans (le_of_eq_of_le (congrArg norm ?_)
      (norm_le_pi_norm ((b s - b r - (s - r) • L') (t, x)) a))
      (((b s - b r - (s - r) • L').norm_coe_le_norm (t, x)).trans hs)
    simp [hus.2.2.2.2.2.2, hu.self_of_nhds.2.2.2.2.2.2]
  have hc : ∀ t a, Continuous fun x => L' (t, x) a := fun t a =>
    (continuous_apply a).comp (L'.continuous.comp (Continuous.prodMk_right t))
  refine ⟨fun f t h hh horth => ?_, fun f ρ R κ V T hρ hρs hV horth => ?_⟩
  · obtain ⟨Λ, K', hΛ, hK', hT, hreg, hsz, hlip⟩ := hfr f
    exact hasDerivAt_pathReading (β := fun t a x => L' (t, x) a) hδ hΛ hK' hK' hT hF hreg hsz
      hlip hc hβ t hh horth
  · obtain ⟨Λ, K', hΛ, hK', hT, hreg, hsz, hlip⟩ := hfr f
    exact hasDerivAt_neckPhase (β := fun t a x => L' (t, x) a) hδ hΛ hK' hK' hT hF hreg hsz
      hlip hc (fun a => (continuous_apply a).comp L'.continuous) hβ T hρ hρs hV horth

end FarTopology.InstantonClosed

end
