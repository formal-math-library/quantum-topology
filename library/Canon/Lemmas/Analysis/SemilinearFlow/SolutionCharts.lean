/-
The solutions of a semilinear equation near a regular flow line.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.ReplacedFamilies
import Canon.Lemmas.Analysis.SemilinearFlow.ReplacedTerm

/-!
# Charts for the solutions near a flow line

The circle acts on the solutions of a semilinear equation.  Let functions be given which do not see
rotations, such that the linearised equation along a flow line has exactly one solution for all
values of their derivatives.  Then near the flow line there is exactly one solution, up to
rotations, for all values of the functions, and it depends continuously on these.

## Main result

* `SemilinearFlow.IsFlowLine.exists_invariant_chart`
-/

open Filter Metric Set Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ}
  {J : H →L[ℝ] H} {U : Set H} {N : H → H} {x x' : H} {y : ℝ →ᵇ H}

/-- **The solutions near a regular flow line** are given by the values of `κ`, up to rotations. -/
theorem IsFlowLine.exists_invariant_chart (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    (hJ : IsCircleAction b lam J) (hU : IsOpen U) (hN : ContDiffOn ℝ ∞ N U)
    (hUJ : ∀ x ∈ U, J x ≠ 0)
    (hNJ : ∀ θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N (rotate J θ x) = rotate J θ (N x))
    (hy : IsFlowLine b lam N x x' y) (hyU : ∀ t, y t ∈ U) (hx : x ∈ U) (hx' : x' ∈ U)
    {κ : (ℝ →ᵇ H) → V} {ℓ : (ℝ →ᵇ H) →L[ℝ] V} (hκ : HasStrictFDerivAt κ ℓ y)
    (hκJ : ∀ z w : ℝ →ᵇ H, (∀ t, ∃ α, rotate J α (w t) = z t) → κ w = κ z)
    (hs : ∀ (g : ℝ →ᵇ H) c, ∃! v : ℝ →ᵇ H, IsLinearSolution b lam J N y g v ∧ ℓ v = c) :
    ∃ δ > 0, ∃ ρ > 0, ∃ Z : V → ℝ →ᵇ H,
      (∀ a ∈ ball (κ y) ρ, IsSolution b lam (fun t => -N (Z a t)) (Z a) ∧ κ (Z a) = a ∧
        ∀ t, Z a t ∈ U ∧ ∃ α, ‖rotate J α (Z a t) - y t‖ ≤ δ) ∧
      (∀ a ∈ ball (κ y) ρ, ∃ α : V → ℝ → ℝ, ∀ r > 0, ∀ᶠ a' in 𝓝 a,
        (∀ s t, |α a' s - α a' t| ≤ r * |s - t|) ∧
          ∀ t, ‖rotate J (α a' t) (Z a' t) - Z a t‖ ≤ r) ∧
      ∀ z : ℝ →ᵇ H, IsSolution b lam (fun t => -N (z t)) z →
        (∀ t, ∃ α, ‖rotate J α (z t) - y t‖ ≤ 2 * δ) → κ z ∈ ball (κ y) ρ →
          ∃ θ, ∀ t, z t = rotate J θ (Z (κ z) t) := by
  obtain ⟨K, hKU, hK, hyK⟩ := hy.exists_isCompact hyU hx hx'
  have hN' : ContDiffOn ℝ ∞ (fun p : ℝ × H => N p.2) (univ ×ˢ U) :=
    hN.comp (f := Prod.snd) contDiff_snd.contDiffOn fun p hp => hp.2
  have hκ' (η : ℝ) (hη : 0 < η) : ∃ s > 0, ∀ z ∈ closedBall y s, ∀ z' ∈ closedBall y s,
      ‖κ z - κ z' - ℓ (z - z')‖ ≤ η * ‖z - z'‖ := by
    obtain ⟨S, hS, h1⟩ := hκ.approximates_deriv_on_nhds (c := ⟨η, hη.le⟩) (.inr hη)
    obtain ⟨s, hs, h2⟩ := nhds_basis_closedBall.mem_iff.1 hS
    exact ⟨s, hs, fun z hz z' hz' => h1 _ (h2 hz) _ (h2 hz')⟩
  -- up to rotations there is at most one solution
  obtain ⟨_, M, hM⟩ := hy.exists_replacesTerm (J := J) hU (N := fun _ : ℝ => N) hN' hyU hx hx'
    (l := 𝓝 (κ y)) (ε := fun _ => 0) tendsto_const_nhds
  obtain ⟨δ, hδ, huniq, -⟩ := hM.exists_persistent hfin hJ hU hN hUJ hNJ (fun _ => hN.continuousOn)
    (fun _ θ x hx => (hNJ θ x hx).2) (fun _ _ _ _ _ h => h) hy hyU hx hx' (κ := fun a z => κ z - a)
    (ℓ := ℓ) (fun η hη => (hκ' η hη).imp fun s ⟨hs, h⟩ => ⟨hs, .of_forall fun a => by
      simpa only [sub_sub_sub_cancel_right] using h⟩)
    ((tendsto_const_nhds.sub tendsto_id).trans_eq (by rw [sub_self]))
    (fun a z w θ h h0 => by
      rwa [← hκJ w z fun t => ⟨θ t, (h t).symm⟩]) hs
  obtain ⟨ρ₁, hρ₁, huniq⟩ := Metric.eventually_nhds_iff_ball.1 huniq
  -- the equation of the paths near `y`, with the directions of the circles made stable
  obtain ⟨R, hR, hR0, hRq⟩ := exists_nearbyTerm (P := ℝ) J hU (N := fun _ => N) hN' hK hKU hyK 0
  set A : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) := fderiv ℝ R (0, 0) ∘L .inl ℝ _ ℝ
  have hA (g v : ℝ →ᵇ H) : (g - A v : ℝ → H) = fun t => g t - linearTerm J N (y t) (v t) := by
    funext t
    refine congrArg (g t - ·) ((hRq.self_of_nhds.2.2 v 0 t).trans ?_)
    simp [linearTerm]
  have hNy : Continuous fun t => N (y t) := hN.continuousOn.comp_continuous y.continuous hyU
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hN.continuousOn.mono hKU)
  set g₀ : ℝ →ᵇ H := .ofNormedAddCommGroup (fun t => N (y t)) hNy C fun t => hC _ (hyK t)
  obtain ⟨η, hη, hex⟩ := exists_forall_existsUnique_solution hfin (A := A) (ℓ := ℓ)
    (by simp only [hA]; exact hs)
  set F : (ℝ →ᵇ H) → (ℝ →ᵇ H) := fun z => R (z - y, 0) + g₀
  obtain ⟨s, hs0, hF⟩ : ∃ s > 0, ∀ z ∈ closedBall y s,
      (∀ t, z t ∈ U ∧ F z t = N (z t) + ⟪J (y t), z t - y t⟫ • J (z t)) ∧
      ∀ z' ∈ closedBall y s, ‖F z - F z' - A (z - z')‖ ≤ η * ‖z - z'‖ ∧
        ‖κ z - κ z' - ℓ (z - z')‖ ≤ η * ‖z - z'‖ := by
    obtain ⟨s₁, hs₁, h1⟩ := hκ' η hη
    obtain ⟨S, hS, h2⟩ := (hR.hasStrictFDerivAt (by simp)).approximates_deriv_on_nhds
      (c := ⟨η, hη.le⟩) (.inr hη)
    obtain ⟨s₂, hs₂, h3⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hS hRq)
    have hq {z : ℝ →ᵇ H} (hz : z ∈ closedBall y (min s₁ s₂)) :
        (z - y, (0 : ℝ)) ∈ closedBall ((0 : ℝ →ᵇ H), (0 : ℝ)) s₂ := by
      rw [← closedBall_prod_same]
      exact ⟨mem_closedBall_zero_iff.2 ((mem_closedBall_iff_norm.1 hz).trans (min_le_right _ _)),
        mem_closedBall_self hs₂.le⟩
    have h4 := closedBall_subset_closedBall (x := y) (min_le_left s₁ s₂)
    refine ⟨min s₁ s₂, lt_min hs₁ hs₂, fun z hz => ⟨fun t => ?_, fun z' hz' =>
      ⟨?_, h1 z (h4 hz) z' (h4 hz')⟩⟩⟩
    · have h5 := (h3 (hq hz)).2.1 t
      have h6 : y t + (z - y) t = z t := add_sub_cancel _ _
      rw [h6] at h5
      refine ⟨h5.1, ?_⟩
      show R (z - y, 0) t + N (y t) = _
      rw [h5.2]
      exact sub_add_cancel _ _
    · have h5 := h2 _ (h3 (hq hz)).1 _ (h3 (hq hz')).1
      have h6 : ((z - y, 0) - (z' - y, 0) : (ℝ →ᵇ H) × ℝ) = (z - z', 0) := by simp
      rw [h6, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)] at h5
      rw [add_sub_add_right_eq_sub]
      exact h5
  have hFy : F y = g₀ := by simp [F, hR0]
  have hy₀ : IsSolution b lam (-g₀) y := hy.isSolution
  have hex' {r : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) {a : V} (ha : ‖κ y - a‖ ≤ η * r) :
      ∃! z, z ∈ closedBall y r ∧ IsSolution b lam (-F z) z ∧ κ z - a = 0 := by
    have h1 := closedBall_subset_closedBall (x := y) hrs
    refine hex y g₀ r F (fun z => κ z - a) hr hy₀ (fun z hz z' hz' => ?_)
      (by rw [hFy, sub_self, norm_zero]; positivity) ha
    simpa only [sub_sub_sub_cancel_right] using (hF z (h1 hz)).2 z' (h1 hz')
  -- the turned solutions
  set s' := min (δ / 2) (s / 2)
  have hs' : 0 < s' := by positivity
  have hs's : s' ≤ s / 2 := min_le_right _ _
  have hball : closedBall y s' ⊆ closedBall y s :=
    closedBall_subset_closedBall (hs's.trans (half_le_self hs0.le))
  have hζ (a : V) (ha : a ∈ ball (κ y) (η * s')) : ∃ z ∈ closedBall y s',
      IsSolution b lam (-F z) z ∧ κ z - a = 0 :=
    (hex' hs'.le (hs's.trans (half_le_self hs0.le)) (by
      rw [norm_sub_rev]; exact (mem_ball_iff_norm.1 ha).le)).exists
  choose! ζ hζ hζF using hζ
  have hlip {a : V} (ha : a ∈ ball (κ y) (η * s')) {a' : V} (ha' : a' ∈ ball (κ y) (η * s'))
      (haa : ‖a - a'‖ ≤ η * (s / 2)) : ‖ζ a' - ζ a‖ ≤ ‖a - a'‖ / η := by
    have h1 : closedBall (ζ a) (‖a - a'‖ / η) ⊆ closedBall y s := by
      refine closedBall_subset_closedBall' ?_
      have h2 : ‖a - a'‖ / η ≤ s / 2 := (div_le_iff₀' hη).2 haa
      linarith [mem_closedBall.1 (hζ a ha)]
    obtain ⟨z, ⟨hz, hz1, hz2⟩, -⟩ := hex (ζ a) (F (ζ a)) (‖a - a'‖ / η) F (fun z => κ z - a')
      (by positivity) (hζF a ha).1 (fun z hz z' hz' => by
        simpa only [sub_sub_sub_cancel_right] using (hF z (h1 hz)).2 z' (h1 hz'))
      (by rw [sub_self, norm_zero]; positivity)
      (by rw [sub_eq_zero.1 (hζF a ha).2, mul_div_cancel₀ _ hη.ne'])
    have h2 : ‖κ y - a'‖ ≤ η * s := by
      rw [norm_sub_rev]
      exact (mem_ball_iff_norm.1 ha').le.trans (mul_le_mul_of_nonneg_left (by linarith) hη.le)
    rw [(hex' hs0.le le_rfl h2).unique ⟨hball (hζ a' ha'), hζF a' ha'⟩ ⟨h1 hz, hz1, hz2⟩]
    exact mem_closedBall_iff_norm.1 hz
  have hc (a : V) : Continuous fun t => ⟪J (y t), ζ a t - y t⟫ := by fun_prop
  set θ : V → ℝ → ℝ := fun a t => ∫ r in 0..t, ⟪J (y r), ζ a r - y r⟫
  have hθ (a : V) (t : ℝ) : HasDerivAt (θ a) ⟪J (y t), ζ a t - y t⟫ t :=
    ((hc a).integral_hasStrictDerivAt 0 t).hasDerivAt
  choose Z hZ using fun a => hJ.exists_rotatePath
    (continuous_iff_continuousAt.2 fun t => (hθ a t).continuousAt) (ζ a)
  have hZ' (a : V) (t : ℝ) : rotate J (-θ a t) (Z a t) = ζ a t := by rw [hZ, hJ.rotate_neg_rotate]
  have hζU {a : V} (ha : a ∈ ball (κ y) (η * s')) (t : ℝ) := (hF _ (hball (hζ a ha))).1 t
  have hZ1 (a : V) (ha : a ∈ ball (κ y) (η * s')) : IsSolution b lam (fun t => -N (Z a t)) (Z a) ∧
      κ (Z a) = a ∧ ∀ t, Z a t ∈ U ∧ ∃ α, ‖rotate J α (Z a t) - y t‖ ≤ δ / 2 := by
    refine ⟨?_, (hκJ _ _ fun t => ⟨_, hZ' a t⟩).trans (sub_eq_zero.1 (hζF a ha).2), fun t =>
      ⟨hZ a t ▸ (hNJ _ _ (hζU ha t).1).1, -θ a t, ?_⟩⟩
    · have h1 := hJ.isSolution_rotate_sub hfin (fun θ x hx => (hNJ θ x hx).2) (f := 0)
        (fun _ => map_zero J) (g := fun t => ⟪J (y t), ζ a t - y t⟫) (fun t => (hζU ha t).1) (hZ a)
        (hθ a) (by
          convert (hζF a ha).1 using 1
          funext t
          simp [(hζU ha t).2])
      simpa using h1
    · rw [hZ']
      exact ((ζ a - y).norm_coe_le_norm t).trans
        ((mem_closedBall_iff_norm.1 (hζ a ha)).trans (min_le_left _ _))
  have hρ : ball (κ y) (min ρ₁ (η * s')) ⊆ ball (κ y) (η * s') :=
    ball_subset_ball (min_le_right _ _)
  refine ⟨δ / 2, half_pos hδ, min ρ₁ (η * s'), by positivity, Z, fun a ha => hZ1 a (hρ ha),
    fun a ha => ⟨fun a' => θ a - θ a', fun r hr => ?_⟩, fun z hz hzy hκz => ?_⟩
  · have hC : 0 < ‖J‖ * ‖y‖ + 1 := by positivity
    filter_upwards [isOpen_ball.mem_nhds (hρ ha), closedBall_mem_nhds a
      (ε := η * min (s / 2) (r / (‖J‖ * ‖y‖ + 1))) (by positivity)] with a' ha' haa
    rw [mem_closedBall_iff_norm'] at haa
    have h1 := (hlip (hρ ha) ha' (haa.trans (mul_le_mul_of_nonneg_left (min_le_left _ _)
      hη.le))).trans ((div_le_iff₀' hη).2 (haa.trans (mul_le_mul_of_nonneg_left (min_le_right _ _)
        hη.le)))
    have h2 (t : ℝ) : ‖ζ a' t - ζ a t‖ ≤ r / (‖J‖ * ‖y‖ + 1) :=
      ((ζ a' - ζ a).norm_coe_le_norm t).trans h1
    have h3 : r / (‖J‖ * ‖y‖ + 1) * (‖J‖ * ‖y‖ + 1) = r := div_mul_cancel₀ _ hC.ne'
    have h4 : 0 ≤ ‖J‖ * ‖y‖ := by positivity
    have h5 : 0 < r / (‖J‖ * ‖y‖ + 1) := by positivity
    refine ⟨fun s t => ?_, fun t => ?_⟩
    · refine convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := θ a - θ a')
        (fun t _ => ((hθ a t).sub (hθ a' t)).hasDerivWithinAt) (fun t _ => ?_) (mem_univ t)
          (mem_univ s)
      rw [← inner_sub_right, sub_sub_sub_cancel_right]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [norm_sub_rev]
      have h6 := mul_le_mul (J.le_opNorm_of_le (y.norm_coe_le_norm t)) (h2 t) (norm_nonneg _) h4
      nlinarith
    · rw [hZ, hZ, Pi.sub_apply, hJ.rotate_rotate, sub_add_cancel, ← map_sub, hJ.norm_rotate]
      nlinarith [h2 t]
  · obtain ⟨h1, h2, h3⟩ := hZ1 (κ z) (hρ hκz)
    exact huniq (κ z) (ball_subset_ball (min_le_left _ _) hκz) (Z (κ z)) z
      (fun t => (h3 t).2.imp fun α hα => hα.trans (half_le_self hδ.le))
      (fun t => (hzy t).imp fun α hα => hα.trans_eq (mul_div_cancel₀ _ two_ne_zero)) h1 trivial
      (sub_eq_zero.2 h2) hz trivial (sub_self _)

end SemilinearFlow
