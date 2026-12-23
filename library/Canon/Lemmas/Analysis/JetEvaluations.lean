/-
Smooth maps that vanish at many points, and approximation of linear forms by evaluations.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Seminorm
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Forms of finite order and values at points

A smooth map with bounded derivatives that vanishes at many points is small with its derivatives of
lower order.  By the theorem of Hahn and Banach a linear form that is small where finitely many
others vanish is close to a combination of them.  So forms of finite order are limits of
combinations of values at points.

## Main results

* `exists_finset_norm_iteratedFDeriv_le`: maps that vanish at many points.
* `exists_mem_span_range_abs_sub_le`: approximation by finitely many forms.
-/

open Set Metric
open scoped ContDiff Topology

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- A smooth map with bounded derivatives that vanishes at finitely many well chosen points of a
dense set has small derivatives of lower order. -/
theorem exists_finset_norm_iteratedFDeriv_le [ProperSpace X] {A : Set X} (hA : Dense A) (i : ℕ)
    (R : ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ S : Finset X, ↑S ⊆ A ∧ ∀ f : X → V, ContDiff ℝ ∞ f → ∀ c, 0 ≤ c →
      (∀ j ≤ i + 1, ∀ x ∈ closedBall 0 (R + δ), ‖iteratedFDeriv ℝ j f x‖ ≤ c) →
      (∀ y ∈ S, f y = 0) → ∀ x ∈ closedBall 0 R, ‖iteratedFDeriv ℝ i f x‖ ≤ ε * c := by
  induction i generalizing R δ ε with
  | zero =>
    obtain ⟨S, hSA, hS, hcover⟩ := (isCompact_closedBall (0 : X) R).elim_finite_subcover_image
      (b := A) (c := fun y => ball y (min δ ε)) (fun _ _ => isOpen_ball) fun x _ => by
        obtain ⟨y, hy, hxy⟩ := hA.exists_dist_lt x (lt_min hδ hε)
        exact mem_biUnion hy (by simpa [dist_comm] using hxy)
    refine ⟨hS.toFinset, by simpa using hSA, fun f hf c hc hb h0 x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover hx)
    have hy0 : f y = 0 := h0 y (by simpa using hy)
    rw [mem_ball, lt_min_iff] at hxy
    rw [mem_closedBall_zero_iff] at hx
    have hyR : y ∈ closedBall (0 : X) (R + δ) := by
      rw [mem_closedBall_zero_iff]
      have := norm_sub_norm_le y x
      rw [← dist_eq_norm, dist_comm] at this
      linarith
    have h := (convex_closedBall (0 : X) (R + δ)).norm_image_sub_le_of_norm_fderiv_le (f := f)
      (C := c) (fun z _ => hf.differentiable (by simp) z) (fun z hz => by
        rw [← norm_iteratedFDeriv_one]; exact hb 1 le_rfl z hz) hyR
      (show x ∈ closedBall (0 : X) (R + δ) by rw [mem_closedBall_zero_iff]; linarith)
    rw [hy0, sub_zero, ← dist_eq_norm] at h
    rw [norm_iteratedFDeriv_zero, mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_left hxy.2.le hc)
  | succ i ih =>
    set h := min (δ / 2) (ε / 2)
    have hh : 0 < h := lt_min (half_pos hδ) (half_pos hε)
    obtain ⟨S, hSA, hS⟩ := ih (R + δ / 2) (half_pos hδ) (ε := ε * h / 4) (by positivity)
    refine ⟨S, hSA, fun f hf c hc hb h0 x hx => ?_⟩
    have hsmall := hS f hf c hc (fun j hj y hy => hb j (by omega) y (by
      rwa [add_assoc, add_halves] at hy)) h0
    set G := iteratedFDeriv ℝ i f
    have hG : ContDiff ℝ ∞ G := hf.iteratedFDeriv_right (by exact_mod_cast le_top)
    have hG' : ContDiff ℝ ∞ (iteratedFDeriv ℝ (i + 1) f) :=
      hf.iteratedFDeriv_right (by exact_mod_cast le_top)
    rw [mem_closedBall_zero_iff] at hx
    have hball : ∀ y ∈ closedBall x h, ‖y‖ ≤ R + δ / 2 := fun y hy => by
      have h1 := norm_sub_norm_le y x
      rw [mem_closedBall, dist_eq_norm] at hy
      have := min_le_left (δ / 2) (ε / 2)
      linarith
    have hlip : ∀ y ∈ closedBall x h, ‖fderiv ℝ G y - fderiv ℝ G x‖ ≤ c * h := fun y hy => by
      have e : ‖fderiv ℝ G y - fderiv ℝ G x‖ =
          ‖iteratedFDeriv ℝ (i + 1) f y - iteratedFDeriv ℝ (i + 1) f x‖ := by
        rw [iteratedFDeriv_succ_eq_comp_left, ← dist_eq_norm]
        exact (dist_eq_norm _ _).symm.trans ((continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (i + 1) => X) V).symm.dist_map _ _).symm
      rw [e]
      refine ((convex_closedBall x h).norm_image_sub_le_of_norm_fderiv_le (C := c)
        (fun z _ => hG'.differentiable (by simp) z) (fun z hz => ?_) (mem_closedBall_self hh.le)
        hy).trans (mul_le_mul_of_nonneg_left (by rwa [mem_closedBall, dist_eq_norm] at hy) hc)
      rw [norm_fderiv_iteratedFDeriv]
      exact hb (i + 2) le_rfl z (by
        rw [mem_closedBall_zero_iff]
        linarith [hball z hz])
    rw [← norm_fderiv_iteratedFDeriv]
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
    have hv' : x + h • v ∈ closedBall x h := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
        Real.norm_of_nonneg hh.le]
    have h1 := (convex_closedBall x h).norm_image_sub_le_of_norm_fderiv_le' (f := G)
      (φ := fderiv ℝ G x) (C := c * h) (fun z _ => hG.differentiable (by simp) z) hlip
      (mem_closedBall_self hh.le) hv'
    rw [add_sub_cancel_left, map_smul, norm_smul, hv, mul_one, Real.norm_of_nonneg hh.le] at h1
    have h2 := hsmall x (by rw [mem_closedBall_zero_iff]; linarith)
    have h3 := hsmall (x + h • v) (by rw [mem_closedBall_zero_iff]; exact hball _ hv')
    have h4 : ‖h • fderiv ℝ G x v‖ ≤ c * h * h + 2 * (ε * h / 4 * c) := by
      have e : h • fderiv ℝ G x v = G (x + h • v) - G x -
          (G (x + h • v) - G x - h • fderiv ℝ G x v) := by abel
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have := norm_sub_le (G (x + h • v)) (G x)
      linarith
    rw [norm_smul, Real.norm_of_nonneg hh.le] at h4
    have h5 : h ≤ ε / 2 := min_le_right _ _
    have h6 : c * h * h ≤ h * (ε / 2 * c) := by
      have := mul_le_mul_of_nonneg_left h5 (mul_nonneg hc hh.le)
      linarith
    refine le_of_mul_le_mul_left (h4.trans ?_) hh
    linarith

/-- The same for all derivatives up to an order. -/
theorem exists_finset_forall_norm_iteratedFDeriv_le [ProperSpace X] {A : Set X} (hA : Dense A)
    (N : ℕ) (R : ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ S : Finset X, ↑S ⊆ A ∧ ∀ f : X → V, ContDiff ℝ ∞ f → ∀ c, 0 ≤ c →
      (∀ j ≤ N + 1, ∀ x ∈ closedBall 0 (R + δ), ‖iteratedFDeriv ℝ j f x‖ ≤ c) →
      (∀ y ∈ S, f y = 0) → ∀ i ≤ N, ∀ x ∈ closedBall 0 R, ‖iteratedFDeriv ℝ i f x‖ ≤ ε * c := by
  classical
  choose S hSA hS using fun i => exists_finset_norm_iteratedFDeriv_le (V := V) hA i R hδ hε
  refine ⟨(Finset.range (N + 1)).biUnion S, by simpa using fun i _ => hSA i,
    fun f hf c hc hb h0 i hi => hS i f hf c hc (fun j hj => hb j (by omega)) fun y hy => h0 y ?_⟩
  exact Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by omega), hy⟩

/-- **Approximation by finitely many forms**: a linear form that is small where finitely many
others vanish is close to a combination of them. -/
theorem exists_mem_span_range_abs_sub_le {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Finite ι]
    (q : Seminorm ℝ V) (g : ι → V →ₗ[ℝ] ℝ) {F : V →ₗ[ℝ] ℝ}
    (h : ∀ v, (∀ i, g i v = 0) → |F v| ≤ q v) :
    ∃ G ∈ Submodule.span ℝ (range g), ∀ v, |F v - G v| ≤ q v := by
  obtain ⟨H, hH, hq⟩ := exists_extension_of_le_sublinear
    ⟨⨅ i, LinearMap.ker (g i), F.domRestrict (⨅ i, LinearMap.ker (g i))⟩ q
    (fun c hc x => by rw [map_smul_eq_mul, Real.norm_of_nonneg hc.le]) (map_add_le_add q)
    fun x => (le_abs_self _).trans (h x fun i => by simpa using (Submodule.mem_iInf _).1 x.2 i)
  refine ⟨F - H, mem_span_of_iInf_ker_le_ker fun x hx => ?_, fun v => ?_⟩
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, hH ⟨x, hx⟩]
    exact sub_self _
  · rw [LinearMap.sub_apply, sub_sub_cancel, abs_le]
    have h' := hq (-v)
    rw [map_neg, map_neg_eq_map] at h'
    exact ⟨by linarith, hq v⟩
