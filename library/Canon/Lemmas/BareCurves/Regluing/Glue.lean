/-
Lemmas only: Riemann surfaces that contain another one without small discs are diffeomorphic to it.
-/
import Canon.Lemmas.BareCurves.Regluing.Fillings
import Canon.Lemmas.BareCurves.Regluing.Plane

/-!
# Riemann surfaces that contain another one without small discs

When the Laurent tails are cut off near the centres of the discs, the coordinates of the parts that
fill the discs give a diffeomorphism of both surfaces.

## Main result

* `BareCurves.IsFilled.exists_diffeomorph`
-/

open Function Manifold Metric Set
open StableMappingClass.Moduli (ring)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {T D : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
  [TopologicalSpace D] [ChartedSpace ℂ D] [RiemannSurface D] {P : Type} {r : ℝ} {φ : P → ℂ → T}
  {ψ : T → D} {C : P → Set D} {F : P → D → ℂ} {k : P → ℂ → ℂ}

/-- An injective holomorphic map is a local diffeomorphism of real surfaces. -/
theorem isLocalDiffeomorphAt_real_of_injOn {f : T → D} {U : Set T} (hU : IsOpen U)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) (hi : InjOn f U) {x : T} (hx : x ∈ U) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f x := by
  obtain ⟨Φ, hx, hΦ⟩ := StableMappingClass.Moduli.isLocalDiffeomorphAt_of_injOn hU hf hi hx
  exact ⟨⟨Φ.toPartialEquiv, Φ.open_source, Φ.open_target,
    StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn Φ.open_source
      (Φ.contMDiffOn_toFun.mdifferentiableOn (by simp)),
    StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn Φ.open_target
      (Φ.contMDiffOn_invFun.mdifferentiableOn (by simp))⟩, hx, hΦ⟩

/-- **The surfaces are diffeomorphic.** -/
theorem IsFilled.exists_diffeomorph [Finite P] (h : IsFilled r φ ψ C F k)
    (hφ : IsDiscs φ) (hψ : IsMost r φ ψ) (hr : 0 < r) (hr1 : r < 7 / 8)
    (H : P → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (hH : ∀ p z, H p z = z + tailCutoff z • k p (r / z)) :
    ∃ θ : T ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D, (∀ x ∉ ⋃ p, φ p '' ball 0 (7 / 8), θ x = ψ x) ∧
      ∀ p, ∀ z ∈ ball (0 : ℂ) 1, θ (φ p z) ∈ C p ∧ F p (θ (φ p z)) = H p z := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hsub : ring r 1 ⊆ ball (0 : ℂ) 1 := fun u hu => mem_ball_zero_iff.2 hu.2
  set O : Set T := ⋃ p, φ p '' ball 0 1
  have hOA {x : T} (hx : x ∉ O) : x ∈ (⋃ p, φ p '' closedBall 0 r)ᶜ := fun h1 =>
    hx (iUnion_mono (fun p => image_mono (closedBall_subset_ball (by linarith))) h1)
  have hHf (p : P) {z : ℂ} (hz : 7 / 8 ≤ ‖z‖) : H p z = r / (r / z) + k p (r / z) := by
    rw [hH, tailCutoff_of_ge hz, one_smul, div_div_cancel₀ hr0]
  have hHC (p : P) (z : ℂ) : H p z ∈ F p '' C p ↔ z ∈ ball (0 : ℂ) 1 := by
    rw [h.mem_image_iff]
    refine ⟨fun h1 => ?_, fun hz u hu hur h1 => ?_⟩
    · by_contra hz
      rw [mem_ball_zero_iff, not_lt] at hz
      have h2 : ‖(r : ℂ) / z‖ = r / ‖z‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact h1 _ (h2 ▸ div_pos hr (by linarith)) (h2 ▸ div_le_self hr.le hz) (hHf p (by linarith))
    · have h2 : ‖(r : ℂ) / u‖ = r / ‖u‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
      have h3 : 1 ≤ ‖(r : ℂ) / u‖ := h2 ▸ (one_le_div hu).2 hur
      have h4 := hHf p (show 7 / 8 ≤ ‖(r : ℂ) / u‖ by linarith)
      rw [div_div_cancel₀ hr0, div_div_cancel₀ hr0, ← h1] at h4
      rw [(H p).injective h4.symm, mem_ball_zero_iff] at hz
      linarith
  have key (x : T) : ∃ y, (x ∉ O → y = ψ x) ∧
      ∀ p, ∀ z ∈ ball (0 : ℂ) 1, φ p z = x → y ∈ C p ∧ F p y = H p z := by
    by_cases hx : x ∈ O
    · obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨y, hy, hyz⟩ := (hHC p z).2 hz
      refine ⟨y, fun h1 => absurd hx h1, fun q w hw h1 => ?_⟩
      obtain ⟨rfl, rfl⟩ := hφ.eq hw hz h1
      exact ⟨hy, hyz⟩
    · exact ⟨ψ x, fun _ => rfl, fun p z hz h1 => (hx (mem_iUnion.2 ⟨p, z, hz, h1⟩)).elim⟩
  choose θ hθ hθ' using key
  replace hθ' (p : P) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) := hθ' _ p z hz rfl
  have hout {x : T} (hx : x ∉ O) (p : P) : θ x ∉ C p := fun h1 =>
    h.iUnion_eq.le (mem_iUnion.2 ⟨p, h1⟩) ⟨x, hx, (hθ x hx).symm⟩
  have hinj : Injective θ := fun x x' hxx => by
    by_cases hx : x ∈ O <;> by_cases hx' : x' ∈ O
    · obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨q, w, hw, rfl⟩ := mem_iUnion.1 hx'
      obtain rfl : p = q := by_contra fun h1 => disjoint_left.1 (h.disjoint h1) (hθ' p hz).1
        (hxx ▸ (hθ' q hw).1)
      rw [(H p).injective ((hθ' p hz).2.symm.trans ((congrArg (F p) hxx).trans (hθ' p hw).2))]
    · obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hx
      exact absurd (hxx ▸ (hθ' p hz).1) (hout hx' p)
    · obtain ⟨q, w, hw, rfl⟩ := mem_iUnion.1 hx'
      exact absurd (hxx ▸ (hθ' q hw).1) (hout hx q)
    · rw [hθ x hx, hθ x' hx'] at hxx
      exact hψ.injOn (hOA hx) (hOA hx') hxx
  have hsurj : Surjective θ := fun y => by
    by_cases hy : y ∈ ⋃ p, C p
    · obtain ⟨p, hp⟩ := mem_iUnion.1 hy
      have h1 := (H p).apply_symm_apply (F p y)
      have h2 := (hHC p ((H p).symm (F p y))).1 (h1.symm ▸ mem_image_of_mem _ hp)
      exact ⟨_, h.injOn p (hθ' p h2).1 hp ((hθ' p h2).2.trans h1)⟩
    · rw [h.iUnion_eq, mem_compl_iff, not_not] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hθ x hx⟩
  have hθψ (x : T) (hx : x ∉ ⋃ p, φ p '' ball 0 (7 / 8)) : θ x = ψ x := by
    by_cases hxO : x ∈ O
    · obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hxO
      have h1 : 7 / 8 ≤ ‖z‖ := not_lt.1 fun h1 => hx
        (mem_iUnion.2 ⟨p, z, mem_ball_zero_iff.2 h1, rfl⟩)
      have h2 : z ∈ ring r 1 := ⟨by linarith, mem_ball_zero_iff.1 hz⟩
      have h3 := (h.isEndCoordinate p).apply_end _ (div_mem_ring hr h2)
      rw [← hHf p h1, div_div_cancel₀ hr0] at h3
      exact h.injOn p (hθ' p hz).1 (h.apply_mem p z h2) ((hθ' p hz).2.trans h3.symm)
    · exact hθ x hxO
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ θ := fun x => by
    by_cases hx : x ∈ O
    · obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hx
      have h1 := isLocalDiffeomorphAt_real_of_injOn isOpen_ball (hφ.mdifferentiableOn p)
        (hφ.injOn p) hz
      have h2 := isLocalDiffeomorphAt_real_of_injOn (h.isOpen p) (fun y hy =>
        ((h.isEndCoordinate p).mdifferentiableAt y hy).mdifferentiableWithinAt) (h.injOn p)
        (hθ' p hz).1
      have h3 : h2.localInverse (H p z) = θ (φ p z) := by
        rw [← (hθ' p hz).2]
        exact h2.localInverse_left_inv h2.localInverse_mem_target
      have h4 := h2.localInverse_isLocalDiffeomorphAt
      have h5 := h2.localInverse_eventuallyEq_right
      rw [(hθ' p hz).2] at h4 h5
      refine isLocalDiffeomorphAt_of_eventually_comp_eq h1 (((H p).isLocalDiffeomorph z).comp _ _
        h4) ?_
      have h6 := (H p).continuous.continuousAt (x := z)
      filter_upwards [isOpen_ball.mem_nhds hz, h6.eventually h5, h6.eventually
        (h4.contMDiffAt.continuousAt.preimage_mem_nhds ((h.isOpen p).mem_nhds
          (h3.symm ▸ (hθ' p hz).1 : h2.localInverse (H p z) ∈ C p)))] with w hw h7 h8
      exact h.injOn p (hθ' p hw).1 h8 ((hθ' p hw).2.trans h7.symm)
    · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (isLocalDiffeomorphAt_real_of_injOn
        (hφ.isClosed (by linarith)).isOpen_compl hψ.mdifferentiableOn hψ.injOn (hOA hx)) ?_
      have h1 : x ∈ (⋃ p, φ p '' closedBall 0 (7 / 8))ᶜ := fun h1 =>
        hx (iUnion_mono (fun p => image_mono (closedBall_subset_ball (by norm_num))) h1)
      filter_upwards [(hφ.isClosed (by norm_num)).isOpen_compl.mem_nhds h1] with y hy
      exact (hθψ y fun h1 => hy (iUnion_mono (fun p => image_mono ball_subset_closedBall) h1)).symm
  exact ⟨hloc.diffeomorphOfBijective ⟨hinj, hsurj⟩, hθψ, fun p z hz => hθ' p hz⟩

end BareCurves
