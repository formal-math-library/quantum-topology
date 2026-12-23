/-
Regular flow lines persist when maps of paths replace the terms of the equation.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyTerm
import Canon.Lemmas.Analysis.SemilinearFlow.Persistence
import Canon.Lemmas.Analysis.SemilinearFlow.PersistentOrbits
import Canon.Lemmas.Analysis.SemilinearFlow.RadialFlow
import Canon.Lemmas.Analysis.SemilinearFlow.SlowAngle

/-!
# Flow lines persist for maps of paths

The terms of an equation may change much near a flow line, while its solutions solve an equation
whose term, a map of paths, changes little.  Then regular flow lines persist.

## Main results

* `SemilinearFlow.eq_of_isSolution`: a path solves one equation only.
* `SemilinearFlow.ReplacesTerm.exists_persistent`: regular flow lines persist.
-/

open Filter Metric Set Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι ι' H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ}

/-- The right hand side is determined by the solution. -/
theorem eq_of_isSolution {f g v : ℝ → H} (hf : IsSolution b lam f v) (hg : IsSolution b lam g v) :
    f = g := by
  funext t
  refine b.repr.injective ?_
  ext k
  have h1 := (hf k t).unique (hg k t)
  simpa [b.repr_apply_apply] using h1

variable [CompleteSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {J : H →L[ℝ] H} {U : Set H} {N : H → H} {x x' : H} {y : ℝ →ᵇ H} {l : Filter ι'} {W : ι' → H → H}
  {Q : ι' → (ℝ →ᵇ H) → Prop} {r : ℝ} {M : ι' → (ℝ →ᵇ H) → ℝ →ᵇ H}

/-- **Regular flow lines persist** when maps of paths replace the terms of the equation, and up to
rotations there are no others near them. -/
theorem ReplacesTerm.exists_persistent (hM : ReplacesTerm b lam J N y l W Q r M)
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) (hJ : IsCircleAction b lam J)
    (hU : IsOpen U) (hN : ContDiffOn ℝ ∞ N U) (hUJ : ∀ x ∈ U, J x ≠ 0)
    (hNJ : ∀ θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N (rotate J θ x) = rotate J θ (N x))
    (hW : ∀ i, ContinuousOn (W i) U)
    (hWJ : ∀ i θ, ∀ x ∈ U, W i (rotate J θ x) = rotate J θ (W i x))
    (hQ : ∀ i (z w : ℝ →ᵇ H) (θ : ℝ → ℝ), (∀ t, w t = rotate J (θ t) (z t)) → Q i z → Q i w)
    (hy : IsFlowLine b lam N x x' y) (hyU : ∀ t, y t ∈ U) (hx : x ∈ U) (hx' : x' ∈ U)
    {κ : ι' → (ℝ →ᵇ H) → V} {ℓ : (ℝ →ᵇ H) →L[ℝ] V}
    (hκ : ∀ η > 0, ∃ s > 0, ∀ᶠ i in l, ∀ z ∈ closedBall y s, ∀ z' ∈ closedBall y s,
      ‖κ i z - κ i z' - ℓ (z - z')‖ ≤ η * ‖z - z'‖)
    (hκy : Tendsto (fun i => κ i y) l (𝓝 0))
    (hκJ : ∀ i (z w : ℝ →ᵇ H) (θ : ℝ → ℝ), (∀ t, w t = rotate J (θ t) (z t)) → κ i z = 0 →
      κ i w = 0)
    (hs : ∀ (g : ℝ →ᵇ H) c, ∃! v : ℝ →ᵇ H, IsLinearSolution b lam J N y g v ∧ ℓ v = c) :
    ∃ δ > 0, (∀ᶠ i in l, ∀ y₁ y₂ : ℝ →ᵇ H,
        (∀ t, ∃ α, ‖rotate J α (y₁ t) - y t‖ ≤ δ) → (∀ t, ∃ α, ‖rotate J α (y₂ t) - y t‖ ≤ δ) →
        IsSolution b lam (fun t => -W i (y₁ t)) y₁ → Q i y₁ → κ i y₁ = 0 →
        IsSolution b lam (fun t => -W i (y₂ t)) y₂ → Q i y₂ → κ i y₂ = 0 →
          ∃ θ, ∀ t, y₂ t = rotate J θ (y₁ t)) ∧
      ∀ s > 0, ∀ᶠ i in l, ∃ (y₁ : ℝ →ᵇ H) (θ : ℝ → ℝ), Continuous θ ∧
        (∀ t, y₁ t ∈ U ∧ ‖rotate J (θ t) (y₁ t) - y t‖ ≤ s) ∧
        IsSolution b lam (fun t => -W i (y₁ t)) y₁ ∧ Q i y₁ ∧ κ i y₁ = 0 := by
  obtain ⟨K, hKU, hK, hyK⟩ := hy.exists_isCompact hyU hx hx'
  have hKJ (x : H) (hx : x ∈ K) := hUJ x (hKU hx)
  obtain ⟨c, hc, hcK⟩ := exists_le_norm_apply (J := J) hK hKJ
  -- the terms near the path, with the directions of the circles made stable
  obtain ⟨R, hR, hR0, hRq⟩ := exists_nearbyTerm (P := ℝ) J hU (N := fun _ => N)
    (hN.comp (f := Prod.snd) contDiff_snd.contDiffOn fun p hp => hp.2) hK hKU hyK 0
  set A : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) := fderiv ℝ R (0, 0) ∘L .inl ℝ _ ℝ
  have hA (g v : ℝ →ᵇ H) : (g - A v : ℝ → H) = fun t => g t - linearTerm J N (y t) (v t) := by
    funext t
    refine congrArg (g t - ·) ((hRq.self_of_nhds.2.2 v 0 t).trans ?_)
    simp [linearTerm]
  have hNy : Continuous fun t => N (y t) := hN.continuousOn.comp_continuous y.continuous hyU
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hN.continuousOn.mono hKU)
  set g₀ : ℝ →ᵇ H := .ofNormedAddCommGroup (fun t => N (y t)) hNy C fun t => hC _ (hyK t)
  have hT (z : ℝ →ᵇ H) : ∃ w : ℝ →ᵇ H, ∀ t, w t = ⟪J (y t), z t - y t⟫ • J (z t) :=
    ⟨.ofNormedAddCommGroup (fun t => ⟪J (y t), z t - y t⟫ • J (z t)) (by fun_prop)
      (‖J‖ * ‖y‖ * ‖z - y‖ * (‖J‖ * ‖z‖)) fun t => by
        rw [norm_smul]
        exact mul_le_mul ((norm_inner_le_norm _ _).trans (mul_le_mul
          (J.le_opNorm_of_le (y.norm_coe_le_norm t)) ((z - y).norm_coe_le_norm t) (norm_nonneg _)
            (by positivity))) (J.le_opNorm_of_le (z.norm_coe_le_norm t)) (norm_nonneg _)
              (by positivity), fun _ => rfl⟩
  choose T hT using hT
  have hTy : T y = 0 := by
    ext t
    simp [hT]
  have hMy : Tendsto (fun i => M i y + T y) l (𝓝 g₀) := by
    rw [hTy]
    simp only [add_zero]
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [hM.eventually_norm_le (η / 2) (half_pos hη)] with i hi
    refine (BoundedContinuousFunction.dist_le (half_pos hη).le).2 (fun t => ?_) |>.trans_lt
      (half_lt_self hη)
    rw [dist_eq_norm]
    exact (hi y (mem_closedBall_self hM.pos.le) y (mem_closedBall_self hM.pos.le) t).1
  have hMA (η : ℝ) (hη : 0 < η) : ∃ s > 0, ∀ᶠ i in l, ∀ z ∈ closedBall y s, ∀ z' ∈ closedBall y s,
      ‖M i z + T z - (M i z' + T z') - A (z - z')‖ ≤ η * ‖z - z'‖ ∧
        ‖κ i z - κ i z' - ℓ (z - z')‖ ≤ η * ‖z - z'‖ := by
    obtain ⟨s₁, hs₁, h1⟩ := hκ η hη
    obtain ⟨S, hS, h2⟩ := (hR.hasStrictFDerivAt (by simp)).approximates_deriv_on_nhds
      (c := ⟨η / 2, (half_pos hη).le⟩) (.inr (half_pos hη))
    obtain ⟨s₂, hs₂, h3⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hS hRq)
    refine ⟨min r (min s₁ s₂), lt_min hM.pos (lt_min hs₁ hs₂), ?_⟩
    have hq {z : ℝ →ᵇ H} (hz : z ∈ closedBall y (min r (min s₁ s₂))) :
        (z - y, (0 : ℝ)) ∈ closedBall ((0 : ℝ →ᵇ H), (0 : ℝ)) s₂ := by
      rw [← closedBall_prod_same]
      exact ⟨mem_closedBall_zero_iff.2 ((mem_closedBall_iff_norm.1 hz).trans
        ((min_le_right _ _).trans (min_le_right _ _))), mem_closedBall_self hs₂.le⟩
    filter_upwards [h1, hM.eventually_norm_le (η / 2) (half_pos hη)] with i hi hi' z hz z' hz'
    have h4 := closedBall_subset_closedBall (x := y) (min_le_left r (min s₁ s₂))
    have h5 := closedBall_subset_closedBall (x := y) ((min_le_right r (min s₁ s₂)).trans
      (min_le_left _ _))
    refine ⟨?_, hi z (h5 hz) z' (h5 hz')⟩
    have h6 := h2 _ (h3 (hq hz)).1 _ (h3 (hq hz')).1
    have h7 : ((z - y, 0) - (z' - y, 0) : (ℝ →ᵇ H) × ℝ) = (z - z', 0) := by simp
    rw [h7, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)] at h6
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
    have h8 (w : ℝ →ᵇ H) (hw : w ∈ closedBall y (min r (min s₁ s₂))) :
        R (w - y, 0) t = N (w t) + T w t - N (y t) := by
      rw [((h3 (hq hw)).2.1 t).2, hT]
      simp
    have h9 := ((R (z - y, 0) - R (z' - y, 0) - A (z - z')).norm_coe_le_norm t).trans h6
    simp only [BoundedContinuousFunction.sub_apply, h8 z hz, h8 z' hz'] at h9
    have h10 := (norm_add_le _ _).trans (add_le_add (hi' z (h4 hz) z' (h4 hz') t).2 h9)
    refine (congrArg norm ?_).trans_le (h10.trans_eq ?_)
    · simp only [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.add_apply]
      abel
    · show η / 2 * _ + η / 2 * _ = _
      ring
  obtain ⟨r₁, hr₁, h₁⟩ := exists_forall_eventually_existsUnique hfin (A := A) (ℓ := ℓ) (l := l)
    (M := fun i z => M i z + T z) (κ := κ) (y := y) (g := g₀) (by simp only [hA]; exact hs)
      hy.isSolution hMy hκy hMA
  -- neighbourhoods of the path
  obtain ⟨r₂, hr₂, h₂⟩ := hK.exists_cthickening_subset_open hU hKU
  have hzU {v w : H} {t : ℝ} (h : ‖w - y t‖ ≤ r₂) (α : ℝ) (hv : rotate J α v = w) : v ∈ U := by
    have h3 : w ∈ U := h₂ (mem_cthickening_of_dist_le _ (y t) _ _ (hyK t)
      ((dist_eq_norm _ _).trans_le h))
    rw [← hv] at h3
    simpa only [hJ.rotate_neg_rotate] using (hNJ (-α) _ h3).1
  have hturn {i : ι'} {v w : ℝ →ᵇ H} {α β g : ℝ → ℝ} (hv : ∀ t, v t ∈ U)
      (h : ∀ t, w t = rotate J (α t) (v t)) (hα : ∀ t, HasDerivAt α (β t) t)
      (hvi : IsSolution b lam (fun t => -(W i (v t) + g t • J (v t))) v) :
      IsSolution b lam (fun t => -(W i (w t) + (g t - β t) • J (w t))) w := by
    simpa using hJ.isSolution_rotate_sub hfin (hWJ i) (f := 0) (fun _ => map_zero J) hv h hα
      (by simpa using hvi)
  obtain ⟨⟨δ, hδ, hunique⟩, hexists⟩ := hJ.exists_persistent (l := l) hc (fun t => hcK _ (hyK t))
    (S := fun i w => IsSolution b lam (fun t => -W i (w t)) w ∧ Q i w ∧ κ i w = 0)
    (P := fun i z => IsSolution b lam (-(M i z + T z)) z ∧ κ i z = 0) (r := min r (min r₁ r₂))
    (lt_min hM.pos (lt_min hr₁ hr₂))
    (fun s hs hsr => h₁ s hs (hsr.trans ((min_le_right _ _).trans (min_le_left _ _)))) (by
      filter_upwards [hM.eventually_iff] with i hi z hz w θ hw hθ
      have hz' (t : ℝ) : ‖z t - y t‖ ≤ r₂ := ((z - y).norm_coe_le_norm t).trans
        ((mem_closedBall_iff_norm.1 hz).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h3 := hi z (closedBall_subset_closedBall (min_le_left _ _) hz)
        (fun t => ⟪J (y t), z t - y t⟫) (by fun_prop)
      have h4 : (-(M i z + T z) : ℝ → H) = fun t => -(M i z t + ⟪J (y t), z t - y t⟫ • J (z t)) :=
        funext fun t => congrArg (fun v => -(M i z t + v)) (hT z t)
      rw [h4, h3]
      have hw' (t : ℝ) : w t = rotate J (-θ t) (z t) := by rw [← hw, hJ.rotate_neg_rotate]
      refine ⟨fun ⟨h5, h6, h7⟩ => ⟨⟨?_, hQ i w z θ (fun t => (hw t).symm) h6⟩,
        hκJ i w z θ (fun t => (hw t).symm) h7⟩, fun ⟨⟨h5, h6⟩, h7⟩ => ⟨?_, hQ i z w _ hw' h6,
          hκJ i z w _ hw' h7⟩⟩
      · simpa using hturn (g := fun _ => 0) (fun t => hzU (hz' t) _ (hw t)) (fun t => (hw t).symm)
          hθ (by simpa using h5)
      · simpa using hturn (fun t => hzU (hz' t) 0 (by simp)) hw' (fun t => (hθ t).fun_neg) h5) (by
      intro η hη
      obtain ⟨δ, hδ, h3⟩ := hJ.exists_slow_angle hfin hK (hN.continuousOn.mono hKU) hKJ (f := 0)
        (fun _ => map_zero J) hyK (by simpa using hy.isSolution) hη
      obtain ⟨δ₁, hδ₁, h4⟩ := mem_uniformity_dist.1 (hK.uniformContinuousAt_of_continuousAt N
        (fun x hx => hN.continuousOn.continuousAt (hU.mem_nhds (hKU hx)))
          (dist_mem_uniformity (half_pos hδ)))
      obtain ⟨δ₂, hδ₂, h5⟩ := h3 (min (min η r) (min (δ₁ / 2) r₂)) (by have := hM.pos; positivity)
      refine ⟨min δ₂ r₂, lt_min hδ₂ hr₂, ?_⟩
      filter_upwards [hM.eventually_iff, hM.eventually_norm_le _ (half_pos hδ)] with i hi hi' z
        ⟨hz, hzQ, _⟩ hzy
      have hzU' (t : ℝ) : z t ∈ U := by
        obtain ⟨α, hα⟩ := hzy t
        exact hzU (hα.trans (min_le_right _ _)) α rfl
      obtain ⟨α, β, hβ, hα⟩ := h5 z (fun t => W i (z t))
        ((hW i).comp_continuous z.continuous hzU')
        (fun t => (hzy t).imp fun α hα => hα.trans (min_le_left _ _)) (by simpa using hz)
      -- after the rotation the equation is given by the map of paths
      obtain ⟨w, hw⟩ := hJ.exists_rotatePath (continuous_iff_continuousAt.2 fun t =>
        (hα t).1.continuousAt) z
      have hwy (t : ℝ) : ‖w t - y t‖ ≤ min (min η r) (min (δ₁ / 2) r₂) := by
        rw [hw]
        exact (hα t).2.1
      have hwr : w ∈ closedBall y r := mem_closedBall_iff_norm.2
        ((BoundedContinuousFunction.norm_le hM.pos.le).2 fun t => (hwy t).trans
          ((min_le_left _ _).trans (min_le_right _ _)))
      have h6 := hturn (g := fun _ => 0) hzU' hw (fun t => (hα t).1) (by simpa using hz)
      have h7 (t : ℝ) : M i w t = W i (w t) := by
        have h8 := congrFun (eq_of_isSolution h6
          ((hi w hwr (fun t => 0 - β t) (by fun_prop)).2 ⟨h6, hQ i z w α hw hzQ⟩)) t
        exact (add_right_cancel (neg_injective h8)).symm
      refine ⟨α, β, hβ, fun t => ⟨(hα t).1, (hα t).2.1.trans ((min_le_left _ _).trans
        (min_le_left _ _)), (hα t).2.2 ?_⟩⟩
      have h8 : ‖N (w t) - N (y t)‖ ≤ δ / 2 := by
        have h9 := h4 (a := y t) (b := w t) (by
          rw [dist_comm, dist_eq_norm]
          exact ((hwy t).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
            (half_lt_self hδ₁)) (hyK t)
        rw [mem_ofPred_eq, dist_comm, dist_eq_norm] at h9
        exact h9.le
      rw [← hWJ i _ _ (hzU' t), ← hw, ← h7]
      linarith [norm_sub_le_norm_sub_add_norm_sub (M i w t) (N (w t)) (N (y t)),
        (hi' w hwr w hwr t).1])
  refine ⟨δ, hδ, hunique.mono fun i hi y₁ y₂ h3 h4 h5 h6 h7 h8 h9 h10 =>
    hi y₁ y₂ h3 h4 ⟨h5, h6, h7⟩ ⟨h8, h9, h10⟩, fun s hs => ?_⟩
  filter_upwards [hexists (min s r₂) (lt_min hs hr₂)] with i ⟨z, hz, y₁, θ, _, hy₁, hθ⟩
  have h3 (t : ℝ) : ‖z t - y t‖ ≤ min s r₂ :=
    ((z - y).norm_coe_le_norm t).trans (mem_closedBall_iff_norm.1 hz)
  refine ⟨y₁, θ, continuous_iff_continuousAt.2 fun t => (hθ t).2.continuousAt, fun t =>
    ⟨hzU ((h3 t).trans (min_le_right _ _)) _ (hθ t).1, ?_⟩, hy₁⟩
  rw [(hθ t).1]
  exact (h3 t).trans (min_le_left _ _)

end SemilinearFlow
