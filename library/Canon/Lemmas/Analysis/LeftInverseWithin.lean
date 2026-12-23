/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Left inverses of smooth maps of sets with boundary

The inverse function theorem for maps which are smooth *within* a set, for instance a closed
rectangle or a closed half-space: such a map need not extend to a smooth map of a neighbourhood
by any result at hand, so the usual inverse function theorem does not apply at the boundary
points of the set.

## Main results

* `ContDiffOn.leftInverse`: a continuous left inverse of a map which is `C^n` within a set with
  unique differentials, with invertible derivative within the set at each of its points, is
  `C^n` within the image.
* `Convex.nonempty_interior_inter_closedBall`: the part of a convex set with nonempty interior
  in a closed ball around one of its points has nonempty interior.
* `exists_contDiffOn_leftInverse`: a map of a finite-dimensional space to itself which is smooth
  within a convex set with nonempty interior and has injective derivative within the set at a
  point `p₀` of the set has, on the part of the set in a small closed ball around `p₀`, a left
  inverse which is smooth within the image.
-/

open Set Filter Topology Metric
open scoped ContDiff

/-- The part of a convex set with nonempty interior in a closed ball around one of its points
has nonempty interior. -/
theorem Convex.nonempty_interior_inter_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : Convex ℝ K) (hKi : (interior K).Nonempty) {p₀ : E}
    (hp₀ : p₀ ∈ K) {r : ℝ} (hr : 0 < r) : (interior (K ∩ closedBall p₀ r)).Nonempty := by
  have h1 : p₀ ∈ closure (interior K) := by
    rw [hK.closure_interior_eq_closure_of_nonempty_interior hKi]
    exact subset_closure hp₀
  obtain ⟨x, hxb, hxi⟩ := mem_closure_iff_nhds.1 h1 (ball p₀ r) (ball_mem_nhds p₀ hr)
  refine ⟨x, interior_maximal ?_ (isOpen_ball.inter isOpen_interior) ⟨hxb, hxi⟩⟩
  exact fun z hz => ⟨interior_subset hz.2, ball_subset_closedBall hz.1⟩

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous left inverse `g` of a map `f` which is `C^n` within `K`, with invertible
derivative within `K` at every point of `K`, is `C^n` within the image of `K`: the case of a
finite order. -/
theorem ContDiffOn.leftInverse_nat {f : E → F} {g : F → E} {K : Set E} (hK : UniqueDiffOn ℝ K)
    (hequiv : ∀ x ∈ K, ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = fderivWithin ℝ f K x)
    (hg : ∀ x ∈ K, g (f x) = x) (hgc : ContinuousOn g (f '' K)) (n : ℕ)
    (hf : ContDiffOn ℝ n f K) (hfd : DifferentiableOn ℝ f K) : ContDiffOn ℝ n g (f '' K) := by
  have hmaps : MapsTo g (f '' K) K := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hg x hx]
    exact hx
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact hgc
  | succ n IH =>
    have hfn : ContDiffOn ℝ n f K := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have IH' := IH hfn
    rw [Nat.cast_succ] at hf ⊢
    rw [contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro y hy
    refine ⟨f '' K, by rw [insert_eq_of_mem hy]; exact self_mem_nhdsWithin, by simp,
      fun y => ContinuousLinearMap.inverse (fderivWithin ℝ f K (g y)), ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨e, he⟩ := hequiv x hx
      show HasFDerivWithinAt g (ContinuousLinearMap.inverse (fderivWithin ℝ f K (g (f x))))
        (f '' K) (f x)
      rw [hg x hx, ← he, ContinuousLinearMap.inverse_equiv]
      refine HasFDerivWithinAt.of_local_left_inverse (f := f) (t := K) ?_ ?_
        (mem_image_of_mem f hx) ?_
      · refine tendsto_nhdsWithin_iff.2 ⟨hgc _ (mem_image_of_mem f hx), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with z hz using hmaps hz
      · rw [hg x hx, he]
        exact (hfd x hx).hasFDerivWithinAt
      · filter_upwards [self_mem_nhdsWithin] with z hz
        obtain ⟨x', hx', rfl⟩ := hz
        rw [hg x' hx']
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨e, he⟩ := hequiv x hx
      have h1 : ContDiffWithinAt ℝ n (fderivWithin ℝ f K) K (g (f x)) := by
        rw [hg x hx]
        exact (hf.fderivWithin hK le_rfl) x hx
      have h2 : ContDiffWithinAt ℝ n (fun y => fderivWithin ℝ f K (g y)) (f '' K) (f x) :=
        h1.comp (f x) (IH' (f x) (mem_image_of_mem f hx)) hmaps
      have h3 : ContDiffAt ℝ n ContinuousLinearMap.inverse (fderivWithin ℝ f K (g (f x))) := by
        rw [hg x hx, ← he]
        exact contDiffAt_map_inverse e
      exact h3.comp_contDiffWithinAt (f x) h2

/-- **Smoothness of a left inverse within the image.**  A continuous left inverse `g` of a map
`f` which is smooth within a set `K` with unique differentials, with invertible derivative
within `K` at every point of `K`, is smooth within the image of `K`. -/
theorem ContDiffOn.leftInverse {f : E → F} {g : F → E} {K : Set E} (hK : UniqueDiffOn ℝ K)
    (hf : ContDiffOn ℝ ∞ f K)
    (hequiv : ∀ x ∈ K, ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = fderivWithin ℝ f K x)
    (hg : ∀ x ∈ K, g (f x) = x) (hgc : ContinuousOn g (f '' K)) :
    ContDiffOn ℝ ∞ g (f '' K) :=
  contDiffOn_infty.2 fun n => ContDiffOn.leftInverse_nat hK hequiv hg hgc n
    (hf.of_le (by exact_mod_cast le_top)) (hf.differentiableOn (by simp))

end General

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The inverse function theorem within a convex set.**  Let `g` be a map of a
finite-dimensional space to itself which is smooth within a convex set `K` with nonempty
interior, and whose derivative within `K` at a point `p₀` of `K` is injective.  Then `g` has, on
the part of `K` in a small closed ball around `p₀`, a left inverse which is smooth within the
image of this part. -/
theorem exists_contDiffOn_leftInverse {K : Set E} (hK : Convex ℝ K)
    (hKi : (interior K).Nonempty) {g : E → E} (hg : ContDiffOn ℝ ∞ g K) {p₀ : E}
    (hp₀ : p₀ ∈ K) (hinj : Function.Injective (fderivWithin ℝ g K p₀)) :
    ∃ r > 0, ∃ h : E → E, (∀ q ∈ K ∩ closedBall p₀ r, h (g q) = q) ∧
      ContDiffOn ℝ ∞ h (g '' (K ∩ closedBall p₀ r)) := by
  have hKu : UniqueDiffOn ℝ K := uniqueDiffOn_convex hK hKi
  have hgd : DifferentiableOn ℝ g K := hg.differentiableOn (by simp)
  set D₀ : E →L[ℝ] E := fderivWithin ℝ g K p₀ with hD₀
  -- the derivative at `p₀` is an equivalence
  set A : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo (D₀ : E →ₗ[ℝ] E) hinj).toContinuousLinearEquiv with hA
  have hAD : ∀ v, A v = D₀ v := fun v => rfl
  set N : ℝ := ‖(A.symm : E →L[ℝ] E)‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have hAs : ∀ v, ‖v‖ ≤ N * ‖D₀ v‖ := fun v => by
    have h1 := (A.symm : E →L[ℝ] E).le_opNorm (D₀ v)
    rw [← hAD v] at h1 ⊢
    simpa using h1
  set c : ℝ := 1 / (2 * (N + 1)) with hc
  have hc0 : 0 < c := by positivity
  have hNc : N * c ≤ 1 / 2 := by
    rw [hc, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  -- near `p₀` the derivative is close to the derivative at `p₀`
  have hcont : ContinuousOn (fderivWithin ℝ g K) K :=
    hg.continuousOn_fderivWithin hKu (by simp)
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.1 (hcont p₀ hp₀) c hc0
  set r : ℝ := δ / 2 with hr
  have hr0 : 0 < r := by positivity
  set Kr : Set E := K ∩ closedBall p₀ r with hKr
  have hKrc : Convex ℝ Kr := hK.inter (convex_closedBall p₀ r)
  have hKrK : Kr ⊆ K := inter_subset_left
  have hKri : (interior Kr).Nonempty := hK.nonempty_interior_inter_closedBall hKi hp₀ hr0
  have hKru : UniqueDiffOn ℝ Kr := uniqueDiffOn_convex hKrc hKri
  have hfd : ∀ q ∈ Kr, fderivWithin ℝ g Kr q = fderivWithin ℝ g K q := fun q hq =>
    fderivWithin_subset hKrK (hKru q hq) (hgd q (hKrK hq))
  have hclose : ∀ q ∈ Kr, ‖fderivWithin ℝ g Kr q - D₀‖ ≤ c := by
    intro q hq
    rw [hfd q hq, ← dist_eq_norm]
    refine (hδc (hKrK hq) ?_).le
    have h1 : dist q p₀ ≤ r := hq.2
    rw [hr] at h1
    linarith
  -- the map is expanding on `Kr`
  have hgdr : DifferentiableOn ℝ g Kr := hgd.mono hKrK
  have hφd : DifferentiableOn ℝ (fun x => g x - D₀ x) Kr :=
    hgdr.sub D₀.differentiableOn
  have hφ : ∀ x ∈ Kr, ∀ y ∈ Kr, ‖(g y - D₀ y) - (g x - D₀ x)‖ ≤ c * ‖y - x‖ := by
    intro x hx y hy
    refine hKrc.norm_image_sub_le_of_norm_fderivWithin_le hφd (fun q hq => ?_) hx hy
    have h1 : fderivWithin ℝ (fun x => g x - D₀ x) Kr q = fderivWithin ℝ g Kr q - D₀ := by
      rw [fderivWithin_fun_sub (hKru q hq) (hgdr q hq) D₀.differentiableWithinAt,
        D₀.fderivWithin (hKru q hq)]
    rw [h1]
    exact hclose q hq
  have hexp : ∀ x ∈ Kr, ∀ y ∈ Kr, ‖y - x‖ ≤ 2 * (N + 1) * ‖g y - g x‖ := by
    intro x hx y hy
    have h1 := hφ x hx y hy
    have h2 : D₀ (y - x) = (g y - g x) - ((g y - D₀ y) - (g x - D₀ x)) := by
      rw [map_sub]
      abel
    have h3 : ‖D₀ (y - x)‖ ≤ ‖g y - g x‖ + c * ‖y - x‖ := by
      rw [h2]
      exact (norm_sub_le _ _).trans (add_le_add_right h1 _)
    have h4 := hAs (y - x)
    have h5 : N * ‖D₀ (y - x)‖ ≤ N * ‖g y - g x‖ + 1 / 2 * ‖y - x‖ := by
      calc N * ‖D₀ (y - x)‖ ≤ N * (‖g y - g x‖ + c * ‖y - x‖) :=
            mul_le_mul_of_nonneg_left h3 hN0
        _ = N * ‖g y - g x‖ + N * c * ‖y - x‖ := by ring
        _ ≤ N * ‖g y - g x‖ + 1 / 2 * ‖y - x‖ := by
            have := mul_le_mul_of_nonneg_right hNc (norm_nonneg (y - x))
            linarith
    have h6 : 0 ≤ ‖g y - g x‖ := norm_nonneg _
    nlinarith
  have hinjOn : InjOn g Kr := by
    intro x hx y hy hxy
    have h1 := hexp x hx y hy
    rw [hxy, sub_self, norm_zero, mul_zero] at h1
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h1)).symm
  have : Nonempty E := ⟨p₀⟩
  set h : E → E := Function.invFunOn g Kr with hh
  have hleft : ∀ q ∈ Kr, h (g q) = q := fun q hq => hinjOn.leftInvOn_invFunOn hq
  have hhc : ContinuousOn h (g '' Kr) := by
    have hL : LipschitzOnWith (Real.toNNReal (2 * (N + 1))) h (g '' Kr) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [hleft x hx, hleft y hy, Real.coe_toNNReal _ (by positivity), dist_eq_norm,
        dist_eq_norm, norm_sub_rev, norm_sub_rev (g x)]
      exact hexp x hx y hy
    exact hL.continuousOn
  -- the derivative is invertible on `Kr`
  have hequiv : ∀ q ∈ Kr, ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = fderivWithin ℝ g Kr q := by
    intro q hq
    have hqi : Function.Injective (fderivWithin ℝ g Kr q) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 : ‖D₀ v‖ ≤ c * ‖v‖ := by
        have h2 : D₀ v = -((fderivWithin ℝ g Kr q - D₀) v) := by
          rw [sub_apply, hv, zero_sub, neg_neg]
        rw [h2, norm_neg]
        exact ((fderivWithin ℝ g Kr q - D₀).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hclose q hq) (norm_nonneg v))
      have h3 := hAs v
      have h4 : N * ‖D₀ v‖ ≤ 1 / 2 * ‖v‖ := by
        calc N * ‖D₀ v‖ ≤ N * (c * ‖v‖) := mul_le_mul_of_nonneg_left h1 hN0
          _ = N * c * ‖v‖ := by ring
          _ ≤ 1 / 2 * ‖v‖ := mul_le_mul_of_nonneg_right hNc (norm_nonneg v)
      have h5 : ‖v‖ ≤ 0 := by linarith
      exact norm_le_zero_iff.1 h5
    exact ⟨(LinearEquiv.ofInjectiveEndo (fderivWithin ℝ g Kr q : E →ₗ[ℝ] E)
      hqi).toContinuousLinearEquiv, rfl⟩
  exact ⟨r, hr0, h, hleft, ContDiffOn.leftInverse hKru (hg.mono hKrK) hequiv hleft hhc⟩

end FiniteDimensional
