import Canon.Lemmas.DiscEmbedding.Grope.LocalHomeomorph
import Canon.Lemmas.DiscEmbedding.Grope.TorusSources

/-!
# Moving a manifold along a framed circle

A homeomorphism of the parameters of a framed circle which commutes with the turns and has compact
support up to them moves the manifold, fixing everything away from the circle.

## Main results

* `DiscEmbedding.IsTube.exists_homeomorph`: the motion of the manifold.
-/

open Set Metric Function Complex Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace IsTube

variable {C : ℂ × ℂ → M}

/-- The image of the points of a framed circle with bounded coordinates across it is compact. -/
theorem isCompact_image_box (h : IsTube J circlePeriods C) (K : ℝ) :
    IsCompact (C '' {p | |p.1.im| ≤ K ∧ ‖p.2‖ ≤ K}) := by
  have heq : C '' {p | |p.1.im| ≤ K ∧ ‖p.2‖ ≤ K} =
      C '' ((fun q : (ℝ × ℝ) × ℂ => ((q.1.1 : ℂ) + q.1.2 * I, q.2)) ''
        ((Icc 0 1 ×ˢ Icc (-K) K) ×ˢ closedBall 0 K)) := by
    ext y
    constructor
    · rintro ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      refine ⟨_, ⟨((Int.fract z.re, z.im), w),
        ⟨⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.1 hz⟩,
          mem_closedBall_zero_iff.2 hw⟩, rfl⟩, ?_⟩
      rw [← h.apply_add (mem_circlePeriods.2 ⟨⌊z.re⌋, rfl⟩)]
      exact congrArg (fun x => C (x, w)) (Complex.ext (by simp) (by simp))
    · rintro ⟨_, ⟨⟨⟨a, b⟩, w⟩, ⟨⟨-, hb⟩, hw⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨by simpa using abs_le.2 hb, mem_closedBall_zero_iff.1 hw⟩, rfl⟩
  rw [heq]
  exact (((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)).image
    (by fun_prop)).image h.contMDiff.continuous

variable [T2Space M] [IsManifold J ∞ M]

omit [T2Space M] [IsManifold J ∞ M] in
/-- A map of the parameters commuting with the turns, read along the circle. -/
theorem apply_eq_of_apply_eq (h : IsTube J circlePeriods C) {W : ℂ × ℂ → ℂ × ℂ}
    (hper : ∀ (p : ℂ × ℂ) (n : ℤ), W (p.1 + n, p.2) = ((W p).1 + n, (W p).2)) {p q : ℂ × ℂ}
    (he : C p = C q) : C (W p) = C (W q) := by
  obtain ⟨h1, h2⟩ := (h.eq_iff p q).1 he
  obtain ⟨n, hn⟩ := mem_circlePeriods.1 h2
  have hq : q = (p.1 + n, p.2) := Prod.ext (by simp [hn]) h1.symm
  rw [hq, hper, h.apply_add (mem_circlePeriods.2 ⟨n, rfl⟩)]

/-- **Motions along a framed circle.** A homeomorphism of the parameters which commutes with the
turns and fixes the points with a coordinate across the circle of size at least `K` extends to a
homeomorphism of the manifold fixing the rest. -/
theorem exists_homeomorph (h : IsTube J circlePeriods C) (W : ℂ × ℂ ≃ₜ ℂ × ℂ)
    (hper : ∀ (p : ℂ × ℂ) (n : ℤ), W (p.1 + n, p.2) = ((W p).1 + n, (W p).2)) {K : ℝ}
    (hsupp : ∀ p : ℂ × ℂ, K < |p.1.im| ∨ K < ‖p.2‖ → W p = p) :
    ∃ f : M ≃ₜ M, (∀ p, f (C p) = C (W p)) ∧
      ∀ y, y ∉ C '' {p | |p.1.im| ≤ K ∧ ‖p.2‖ ≤ K} → f y = y := by
  classical
  have hper' : ∀ (p : ℂ × ℂ) (n : ℤ),
      W.symm (p.1 + n, p.2) = ((W.symm p).1 + n, (W.symm p).2) := fun p n =>
    W.injective (by rw [W.apply_symm_apply, hper, W.apply_symm_apply])
  have hsupp' : ∀ p : ℂ × ℂ, K < |p.1.im| ∨ K < ‖p.2‖ → W.symm p = p := fun p hp =>
    W.injective (by rw [W.apply_symm_apply, hsupp p hp])
  let F : (ℂ × ℂ ≃ₜ ℂ × ℂ) → M → M := fun V y =>
    if hy : y ∈ range C then C (V hy.choose) else y
  have hF : ∀ V : ℂ × ℂ ≃ₜ ℂ × ℂ, (∀ (p : ℂ × ℂ) (n : ℤ), V (p.1 + n, p.2) =
      ((V p).1 + n, (V p).2)) → ∀ p, F V (C p) = C (V p) := fun V hV p => by
    show (if hy : C p ∈ range C then C (V hy.choose) else C p) = C (V p)
    rw [dif_pos (mem_range_self p)]
    exact h.apply_eq_of_apply_eq hV (mem_range_self (f := C) p).choose_spec
  have hfix : ∀ V : ℂ × ℂ ≃ₜ ℂ × ℂ, (∀ (p : ℂ × ℂ) (n : ℤ), V (p.1 + n, p.2) =
      ((V p).1 + n, (V p).2)) → (∀ p : ℂ × ℂ, K < |p.1.im| ∨ K < ‖p.2‖ → V p = p) →
      ∀ y, y ∉ C '' {p | |p.1.im| ≤ K ∧ ‖p.2‖ ≤ K} → F V y = y := fun V hV hVs y hy => by
    by_cases hr : y ∈ range C
    · obtain ⟨p, rfl⟩ := hr
      rw [hF V hV, hVs p]
      by_contra hcon
      push Not at hcon
      exact hy ⟨p, hcon, rfl⟩
    · exact dif_neg hr
  have hcont : ∀ V : ℂ × ℂ ≃ₜ ℂ × ℂ, (∀ (p : ℂ × ℂ) (n : ℤ), V (p.1 + n, p.2) =
      ((V p).1 + n, (V p).2)) → (∀ p : ℂ × ℂ, K < |p.1.im| ∨ K < ‖p.2‖ → V p = p) →
      Continuous (F V) := fun V hV hVs => by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hr : y ∈ range C
    · obtain ⟨p, rfl⟩ := hr
      obtain ⟨e, hp, -, he⟩ := exists_openPartialHomeomorph isOpen_univ h.contMDiff.contMDiffOn
        (mem_univ p) (h.bijective_mfderiv p) (h.mem_interior p)
      have hy : C p ∈ e.target := he hp ▸ e.map_source hp
      have hev : F V =ᶠ[𝓝 (C p)] fun y => C (V (e.symm y)) := by
        filter_upwards [e.open_target.mem_nhds hy] with z hz
        have h1 : C (e.symm z) = z := by rw [← he (e.map_target hz), e.right_inv hz]
        conv_lhs => rw [← h1]
        exact hF V hV _
      exact ((h.contMDiff.continuous.comp V.continuous).continuousAt.comp
        (e.continuousAt_symm hy)).congr hev.symm
    · have hev : F V =ᶠ[𝓝 y] id := by
        filter_upwards [(h.isCompact_image_box K).isClosed.isOpen_compl.mem_nhds
          (fun hy => hr (image_subset_range _ _ hy))] with z hz
        exact hfix V hV hVs z hz
      exact continuousAt_id.congr hev.symm
  have hinv : ∀ V : ℂ × ℂ ≃ₜ ℂ × ℂ, (∀ (p : ℂ × ℂ) (n : ℤ), V (p.1 + n, p.2) =
      ((V p).1 + n, (V p).2)) → (∀ (p : ℂ × ℂ) (n : ℤ), V.symm (p.1 + n, p.2) =
      ((V.symm p).1 + n, (V.symm p).2)) → ∀ y, F V.symm (F V y) = y := fun V hV hV' y => by
    by_cases hr : y ∈ range C
    · obtain ⟨p, rfl⟩ := hr
      rw [hF V hV, hF V.symm hV', V.symm_apply_apply]
    · show F V.symm (if hy : y ∈ range C then C (V hy.choose) else y) = y
      rw [dif_neg hr]
      exact dif_neg hr
  refine ⟨⟨⟨F W, F W.symm, hinv W hper hper', fun y => ?_⟩, hcont W hper hsupp,
    hcont W.symm hper' hsupp'⟩, hF W hper, hfix W hper hsupp⟩
  simpa using hinv W.symm hper' (by simpa using hper) y

end IsTube

end DiscEmbedding
