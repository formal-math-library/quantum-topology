/-
Regular flow lines persist when the equation depends on parameters.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyTerm
import Canon.Lemmas.Analysis.SemilinearFlow.Persistence
import Canon.Lemmas.Analysis.SemilinearFlow.PersistentOrbits
import Canon.Lemmas.Analysis.SemilinearFlow.SlowAngle

/-!
# Regular flow lines persist

The circle acts on the solutions of the semilinear equations `y' + D y + N ε y = f` with a
parameter `ε`.  Let the linearised equation along a solution `y` for the parameter `ε₀`, together
with conditions which do not see the rotations, have exactly one solution for all data.  Then for
`ε` near `ε₀` there is exactly one solution near `y` which satisfies the conditions, up to
rotations, and the linearised equation along it is onto.  Near means at each time after a rotation,
which may depend on the time.

## Main results

* `SemilinearFlow.exists_persistent`: regular solutions persist.
-/

open Filter Metric Set Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H P V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {J : H →L[ℝ] H} {U K : Set H}
  {N : P → H → H}

/-- **Regular solutions persist**, and up to rotations there are no others near them. -/
theorem exists_persistent (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    (hJ : IsCircleAction b lam J) (hU : IsOpen U)
    (hN : ContDiffOn ℝ ∞ (fun p : P × H => N p.1 p.2) (univ ×ˢ U))
    (hNJ : ∀ ε θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N ε (rotate J θ x) = rotate J θ (N ε x))
    (hK : IsCompact K) (hKU : K ⊆ U) (hKJ : ∀ x ∈ K, J x ≠ 0) {ε₀ : P} {f y : ℝ →ᵇ H}
    (hf : ∀ t, J (f t) = 0) (hyK : ∀ t, y t ∈ K)
    (hy : IsSolution b lam (fun t => f t - N ε₀ (y t)) y) {κ : (ℝ →ᵇ H) → V}
    {ℓ : (ℝ →ᵇ H) →L[ℝ] V} (hκ : HasStrictFDerivAt κ ℓ y) (hκy : κ y = 0)
    (hκJ : ∀ (z w : ℝ →ᵇ H) (θ : ℝ → ℝ), (∀ t, w t = rotate J (θ t) (z t)) → κ w = κ z)
    (hs : ∀ (g : ℝ →ᵇ H) c, ∃! v : ℝ →ᵇ H, IsLinearSolution b lam J (N ε₀) y g v ∧ ℓ v = c) :
    ∃ δ > 0, (∀ᶠ ε in 𝓝 ε₀, ∀ y₁ y₂ : ℝ →ᵇ H, (∀ t, ∃ α, ‖rotate J α (y₁ t) - y t‖ ≤ δ) →
        (∀ t, ∃ α, ‖rotate J α (y₂ t) - y t‖ ≤ δ) →
        IsSolution b lam (fun t => f t - N ε (y₁ t)) y₁ → κ y₁ = 0 →
        IsSolution b lam (fun t => f t - N ε (y₂ t)) y₂ → κ y₂ = 0 →
          ∃ θ, ∀ t, y₂ t = rotate J θ (y₁ t)) ∧
      ∀ r > 0, ∀ᶠ ε in 𝓝 ε₀, ∃ (y₁ : ℝ →ᵇ H) (θ : ℝ → ℝ), Continuous θ ∧
        (∀ t, y₁ t ∈ U ∧ ‖rotate J (θ t) (y₁ t) - y t‖ ≤ r) ∧
        IsSolution b lam (fun t => f t - N ε (y₁ t)) y₁ ∧ κ y₁ = 0 ∧
        ∀ g : ℝ →ᵇ H, ∃ u : ℝ →ᵇ H, IsLinearSolution b lam J (N ε) y₁ g u := by
  obtain ⟨c, hc, hcK⟩ := exists_le_norm_apply (J := J) hK hKJ
  obtain ⟨R, hR, hR0, hRq⟩ := exists_nearbyTerm J hU hN hK hKU hyK ε₀
  have hNε (ε : P) : ContDiffOn ℝ ∞ (N ε) U := hN.comp (f := fun x => (ε, x))
    (contDiffOn_const.prodMk contDiffOn_id) fun x hx => ⟨mem_univ _, hx⟩
  -- the linearised equation
  set A : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) := fderiv ℝ R (0, ε₀) ∘L .inl ℝ _ P
  have hA (g v : ℝ →ᵇ H) : (g - A v : ℝ → H) = fun t => g t - linearTerm J (N ε₀) (y t) (v t) := by
    funext t
    refine congrArg (g t - ·) ((hRq.self_of_nhds.2.2 v 0 t).trans ?_)
    simp [linearTerm]
  have hs' (g : ℝ →ᵇ H) (c : V) : ∃! v : ℝ →ᵇ H, IsSolution b lam (g - A v) v ∧ ℓ v = c := by
    simp only [hA]
    exact hs g c
  obtain ⟨η', hη', hlin⟩ := exists_forall_existsUnique_linear hfin hs'
  -- the terms of the equation
  have hNy : Continuous fun t => N ε₀ (y t) :=
    (hNε ε₀).continuousOn.comp_continuous y.continuous fun t => hKU (hyK t)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((hNε ε₀).continuousOn.mono hKU)
  set g₁ : ℝ →ᵇ H := .ofNormedAddCommGroup (fun t => N ε₀ (y t)) hNy C fun t => hC _ (hyK t)
  have hRy : ContinuousAt (fun ε => R (0, ε)) ε₀ :=
    hR.continuousAt.comp (f := fun ε => ((0 : ℝ →ᵇ H), ε)) (by fun_prop)
  have hq {s s' : ℝ} (h : s' ≤ s) {z : ℝ →ᵇ H} {ε : P} (hz : z ∈ closedBall y s')
      (hε : ε ∈ closedBall ε₀ s) : (z - y, ε) ∈ closedBall ((0 : ℝ →ᵇ H), ε₀) s := by
    rw [← closedBall_prod_same]
    exact ⟨mem_closedBall_zero_iff.2 ((mem_closedBall_iff_norm.1 hz).trans h), hε⟩
  obtain ⟨r₁, hr₁, h₁⟩ := exists_forall_eventually_existsUnique hfin hs' (l := 𝓝 ε₀)
    (M := fun ε z => R (z - y, ε) + (g₁ - f)) (κ := fun _ => κ) (y := y) (g := g₁ - f) (by
      convert hy using 1
      funext t
      exact neg_sub (N ε₀ (y t)) (f t)) (by
      simpa [hR0] using hRy.tendsto.add_const (g₁ - f)) (by
      simp [hκy]) (fun η hη => by
      obtain ⟨S₁, hS₁, h₁⟩ := (hR.hasStrictFDerivAt (by simp)).approximates_deriv_on_nhds
        (c := ⟨η, hη.le⟩) (.inr hη)
      obtain ⟨S₂, hS₂, h₂⟩ := hκ.approximates_deriv_on_nhds (c := ⟨η, hη.le⟩) (.inr hη)
      obtain ⟨δ₁, hδ₁, hδS₁⟩ := nhds_basis_closedBall.mem_iff.1 hS₁
      obtain ⟨δ₂, hδ₂, hδS₂⟩ := nhds_basis_closedBall.mem_iff.1 hS₂
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
      filter_upwards [closedBall_mem_nhds ε₀ hδ₁] with ε hε z hz z' hz'
      have h3 := closedBall_subset_closedBall (x := y) (min_le_right δ₁ δ₂)
      refine ⟨?_, h₂ _ (hδS₂ (h3 hz)) _ (hδS₂ (h3 hz'))⟩
      have h4 := h₁ _ (hδS₁ (hq (min_le_left _ _) hz hε)) _ (hδS₁ (hq (min_le_left _ _) hz' hε))
      have h5 : ((z - y, ε) - (z' - y, ε) : (ℝ →ᵇ H) × P) = (z - z', 0) := by simp
      rw [h5, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)] at h4
      rw [add_sub_add_right_eq_sub]
      exact h4)
  -- the neighbourhood of the path
  have h₂ : ∀ᶠ q in 𝓝 ((0 : ℝ →ᵇ H), ε₀), ‖fderiv ℝ R q ∘L .inl ℝ _ P - A‖ < η' := by
    have h1 : ContinuousAt (fun q => fderiv ℝ R q ∘L .inl ℝ (ℝ →ᵇ H) P) (0, ε₀) :=
      (hR.fderiv_right (m := 0) (by simp)).continuousAt.clm_comp continuousAt_const
    filter_upwards [h1.eventually (ball_mem_nhds A hη')] with q hq
    exact (dist_eq_norm _ A).symm.trans_lt hq
  obtain ⟨r₂, hr₂, h₃⟩ := nhds_basis_closedBall.mem_iff.1 (hRq.and h₂)
  have hz {z : ℝ →ᵇ H} {ε : P} (hz : z ∈ closedBall y r₂) (hε : ε ∈ closedBall ε₀ r₂) (t : ℝ) :
      z t ∈ U ∧ (-(R (z - y, ε) + (g₁ - f))) t =
        f t - (N ε (z t) + ⟪J (y t), z t - y t⟫ • J (z t)) := by
    have h1 := (h₃ (hq le_rfl hz hε)).1.1 t
    have h2 : y t + (z - y) t = z t := add_sub_cancel _ _
    rw [h2] at h1
    refine ⟨h1.1, ?_⟩
    show -(R (z - y, ε) t + (N ε₀ (y t) - f t)) = _
    rw [h1.2]
    show -(_ + ⟪J (y t), z t - y t⟫ • J (z t) - _ + _) = _
    abel
  have hrot {ε : P} {v w : ℝ →ᵇ H} {θ : ℝ → ℝ} (hv : ∀ t, v t ∈ U)
      (h : ∀ t, rotate J (θ t) (w t) = v t) (t : ℝ) : w t = rotate J (-θ t) (v t) ∧ w t ∈ U := by
    have h1 : w t = rotate J (-θ t) (v t) := by rw [← h, hJ.rotate_neg_rotate]
    exact ⟨h1, h1 ▸ (hNJ ε _ _ (hv t)).1⟩
  obtain ⟨⟨δ, hδ, hunique⟩, hexists⟩ := hJ.exists_persistent (l := 𝓝 ε₀) hc (fun t => hcK _ (hyK t))
    (S := fun ε w => IsSolution b lam (fun t => f t - N ε (w t)) w ∧ κ w = 0)
    (P := fun ε z => IsSolution b lam (-(R (z - y, ε) + (g₁ - f))) z ∧ κ z = 0) (r := min r₁ r₂)
    (lt_min hr₁ hr₂) (fun s hs hsr => h₁ s hs (hsr.trans (min_le_left _ _))) (by
      filter_upwards [closedBall_mem_nhds ε₀ hr₂] with ε hε z hz₁ w θ hw hθ
      have h4 := hz (closedBall_subset_closedBall (min_le_right _ _) hz₁) hε
      have h5 := hrot (ε := ε) (fun t => (h4 t).1) hw
      rw [hκJ w z θ fun t => (hw t).symm, show (-(R (z - y, ε) + (g₁ - f)) : ℝ → H) = _ from
        funext fun t => (h4 t).2]
      refine and_congr_left fun _ => ⟨fun h6 => ?_, fun h6 => ?_⟩
      · simpa using hJ.isSolution_rotate_sub hfin (fun θ x hx => (hNJ ε θ x hx).2) hf
          (g := fun _ => 0) (fun t => (h5 t).2) (fun t => (hw t).symm) hθ (by simpa using h6)
      · simpa using hJ.isSolution_rotate_sub hfin (fun θ x hx => (hNJ ε θ x hx).2) hf
          (fun t => (h4 t).1) (fun t => (h5 t).1) (fun t => (hθ t).fun_neg) h6) (by
      intro η hη
      obtain ⟨δ, hδ, h4⟩ := hJ.exists_slow_angle hfin hK ((hNε ε₀).continuousOn.mono hKU) hKJ hf
        hyK hy hη
      obtain ⟨δ₁, hδ₁, h5⟩ := mem_uniformity_dist.1 ((isCompact_singleton (x := ε₀).prod
        hK).uniformContinuousAt_of_continuousAt (fun p : P × H => N p.1 p.2) (fun p hp =>
          hN.continuousOn.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hKU hp.2⟩))
            (dist_mem_uniformity hδ))
      obtain ⟨ρ, hρ, h6⟩ := hK.exists_cthickening_subset_open hU hKU
      obtain ⟨δ₂, hδ₂, h7⟩ := h4 (min η (δ₁ / 2)) (by positivity)
      refine ⟨min δ₂ ρ, lt_min hδ₂ hρ, ?_⟩
      filter_upwards [ball_mem_nhds ε₀ hδ₁] with ε hε w ⟨hw, _⟩ hwy
      have hwU (t : ℝ) : w t ∈ U := by
        obtain ⟨α, hα⟩ := hwy t
        have h8 := (hNJ ε (-α) _ (h6 (mem_cthickening_of_dist_le _ (y t) _ _ (hyK t)
          ((dist_eq_norm _ _).trans_le (hα.trans (min_le_right _ _)))))).1
        rwa [hJ.rotate_neg_rotate] at h8
      obtain ⟨α, β, hβ, hα⟩ := h7 w (fun t => N ε (w t))
        ((hNε ε).continuousOn.comp_continuous w.continuous hwU)
        (fun t => (hwy t).imp fun α hα => hα.trans (min_le_left _ _)) hw
      refine ⟨α, β, hβ, fun t => ⟨(hα t).1, (hα t).2.1.trans (min_le_left _ _), (hα t).2.2 ?_⟩⟩
      have h8 := h5 (a := (ε₀, y t)) (b := (ε, rotate J (α t) (w t))) (by
        rw [Prod.dist_eq, dist_comm, dist_comm (y t), dist_eq_norm (rotate J _ _)]
        exact max_lt hε (((hα t).2.1.trans (min_le_right _ _)).trans_lt (half_lt_self hδ₁)))
          ⟨rfl, hyK t⟩
      rw [mem_ofPred_eq, dist_comm, dist_eq_norm, (hNJ ε _ _ (hwU t)).2] at h8
      exact h8.le)
  refine ⟨δ, hδ, hunique.mono fun ε hε y₁ y₂ h4 h5 h6 h7 h8 h9 =>
    hε y₁ y₂ h4 h5 ⟨h6, h7⟩ ⟨h8, h9⟩, fun s hs => ?_⟩
  set s' := min s (min r₂ (c / 2 / (‖J‖ + 1)))
  have hs' : 0 < s' := by positivity
  have hsc : ‖J‖ * s' ≤ c / 2 := by
    have h1 := (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _) :
      s' ≤ c / 2 / (‖J‖ + 1))
    nlinarith
  filter_upwards [hexists s' hs', closedBall_mem_nhds ε₀ hr₂] with ε
    ⟨z, hz₁, y₁, θ, _, ⟨hy₁, hκ₁⟩, hθ⟩ hε
  have hsr : s' ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hzr := closedBall_subset_closedBall hsr hz₁
  have hzy (t : ℝ) : ‖z t - y t‖ ≤ s' :=
    ((z - y).norm_coe_le_norm t).trans (mem_closedBall_iff_norm.1 hz₁)
  have hy₁U := hrot (ε := ε) (fun t => (hz hzr hε t).1) fun t => (hθ t).1
  refine ⟨y₁, θ, continuous_iff_continuousAt.2 fun t => (hθ t).2.continuousAt, fun t =>
    ⟨(hy₁U t).2, ?_⟩, hy₁, hκ₁, exists_isLinearSolution_of_rotated hJ hfin hU
      ((hNε ε).differentiableOn (by simp)) (hNJ ε) hf hy₁ (fun t => (hy₁U t).2) (half_pos hc)
        (fun t => ?_) (y := y) (v := z - y) (θ := θ) (fun t => ?_) (fun t => (hθ t).2) fun g => ?_⟩
  · rw [(hθ t).1]
    exact (hzy t).trans (min_le_left _ _)
  · have h2 : ‖J (y₁ t)‖ = ‖J (z t)‖ := by rw [← (hθ t).1, ← hJ.rotate_comm, hJ.norm_rotate]
    have h3 : ‖J (y t - z t)‖ ≤ c / 2 := (J.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left ((norm_sub_rev _ _).trans_le (hzy t)) (norm_nonneg J)).trans hsc)
    have h4 := norm_sub_norm_le (J (y t)) (J (z t))
    rw [← map_sub] at h4
    linarith [hcK _ (hyK t)]
  · exact (hθ t).1.trans (add_sub_cancel _ _).symm
  · have h1 := (h₃ (hq le_rfl hzr hε))
    obtain ⟨u, ⟨hu, -⟩, -⟩ := hlin (fderiv ℝ R (z - y, ε) ∘L .inl ℝ _ P) ℓ h1.2.le
      (((congrArg norm (sub_self ℓ)).trans ContinuousLinearMap.opNorm_zero).trans_le hη'.le) g 0
    refine ⟨u, ?_⟩
    convert hu using 1
    funext t
    refine congrArg (g t - ·) (Eq.trans ?_ (h1.1.2.2 u 0 t).symm)
    simp

end SemilinearFlow
