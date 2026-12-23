import Canon.Bordism.Higher.SubmanifoldSpace
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Stages
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The disc in the cobordism category

The points `(t, v)` of `ℝ × ℝ^d` with `|v|² = ψ(t)`, where the function `ψ` is negative at first,
crosses `0` and is `1` in the end, form a submanifold. Up to the time `1` it is a disc, whose
boundary is the sphere `S^{d-1}`.
-/

open HigherBord Set
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.CobordismCategory.Disc

/-- A smooth function that is `t - 1/3` up to the time `1/2` and `1` from the time `2/3` on. -/
def profile (t : ℝ) : ℝ :=
  (1 - Real.smoothTransition (6 * t - 3)) * (t - 1 / 3) + Real.smoothTransition (6 * t - 3)

/-- The profile is smooth. -/
theorem contDiff_profile : ContDiff ℝ ∞ profile := by
  have h : ContDiff ℝ ∞ fun t : ℝ ↦ Real.smoothTransition (6 * t - 3) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  exact ((contDiff_const.sub h).mul (by fun_prop)).add h

/-- Up to the time `1/2` the profile is `t - 1/3`. -/
theorem profile_of_le {t : ℝ} (h : t ≤ 1 / 2) : profile t = t - 1 / 3 := by
  rw [profile, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- From the time `2/3` on the profile is `1`. -/
theorem profile_of_ge {t : ℝ} (h : 2 / 3 ≤ t) : profile t = 1 := by
  rw [profile, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Where the function vanishes, its derivative does not. -/
theorem deriv_profile_ne_zero {t : ℝ} (h : profile t = 0) : deriv profile t ≠ 0 := by
  have ht : t ≤ 1 / 3 := by
    by_contra! ht
    refine absurd h (ne_of_gt ?_)
    rcases le_or_gt t (1 / 2) with h' | h'
    · linarith [profile_of_le h']
    · have h₁ := Real.smoothTransition.pos_of_pos (x := 6 * t - 3) (by linarith)
      have h₂ := Real.smoothTransition.le_one (6 * t - 3)
      rw [profile]
      nlinarith
  have h₁ : profile =ᶠ[nhds t] fun t ↦ t - 1 / 3 :=
    (eventually_lt_nhds (show t < 1 / 2 by linarith)).mono fun s hs ↦ profile_of_le hs.le
  rw [h₁.deriv_eq, deriv_sub_const, deriv_id'']
  exact one_ne_zero

/-- The zeros of a smooth function whose derivative does not vanish at any of them form a
submanifold. -/
theorem isSubmanifold_of_regular {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiff ℝ ∞ F)
    (h : ∀ p, F p = 0 → ∃ e, fderiv ℝ F p e ≠ 0) :
    IsSubmanifold (n - 1) {p | F p = 0} := fun p hp ↦ by
  obtain ⟨e, he⟩ := h p hp
  have hn : n ≠ 0 := by
    rintro rfl
    exact he (by rw [Subsingleton.elim e 0, map_zero])
  have hd : fderiv ℝ (fun p (_ : Fin 1) ↦ F p) p = ContinuousLinearMap.pi fun _ ↦ fderiv ℝ F p :=
    (hasFDerivAt_pi.2 fun _ ↦ (hF.differentiable (by simp) p).hasFDerivAt).fderiv
  refine ⟨1, fun p _ ↦ F p, by rw [finrank_euclideanSpace_fin]; omega, contDiff_pi.2 fun _ ↦ hF,
    fun y ↦ ⟨(y 0 / fderiv ℝ F p e) • e, ?_⟩, univ, isOpen_univ, mem_univ p, ?_⟩
  · ext i
    obtain rfl := Subsingleton.elim 0 i
    rw [hd, map_smul]
    exact div_mul_cancel₀ _ he
  · simp [funext_iff, Set.preimage]

variable (d : ℕ)

/-- The sphere is a submanifold. -/
theorem isSubmanifold_sphere :
    IsSubmanifold (d - 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have h : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 = {p | ‖p‖ ^ 2 - 1 = 0} := by
    ext p
    rw [mem_sphere_zero_iff_norm, mem_ofPred_eq, sub_eq_zero,
      pow_eq_one_iff_of_nonneg (norm_nonneg p) two_ne_zero]
  rw [h]
  refine isSubmanifold_of_regular ((contDiff_norm_sq ℝ).sub contDiff_const) fun p hp ↦ ⟨p, ?_⟩
  rw [((hasStrictFDerivAt_norm_sq p).hasFDerivAt.sub_const 1).fderiv]
  simp [sub_eq_zero.1 hp]

/-- The submanifold of the points `(t, v)` with `|v|² = ψ(t)`. -/
def disc : ClosedSubmanifold (univ : Set (EuclideanSpace ℝ (Fin (d + 1)))) d :=
  have hF : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦
      ‖forgetTime d p‖ ^ 2 - profile (p 0) :=
    ((contDiff_norm_sq ℝ).comp (forgetTime d).contDiff).sub (contDiff_profile.comp (by fun_prop))
  ⟨{p | ‖forgetTime d p‖ ^ 2 - profile (p 0) = 0}, subset_univ _, by
    rw [inter_univ, (isClosed_eq hF.continuous continuous_const).closure_eq], by
    refine isSubmanifold_of_regular hF fun p hp ↦
      ⟨WithLp.toLp 2 (Fin.cons (-deriv profile (p 0)) (forgetTime d p).ofLp), ?_⟩
    have h₀ : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin (d + 1)) ↦ p 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))).hasFDerivAt
    have h₁ := (contDiff_profile.differentiable (by simp) (p 0)).hasDerivAt.comp_hasFDerivAt p h₀
    have h₂ := (hasStrictFDerivAt_norm_sq (forgetTime d p)).hasFDerivAt.comp p
      (forgetTime d).hasFDerivAt
    have hv : forgetTime d (WithLp.toLp 2 (Fin.cons (-deriv profile (p 0)) (forgetTime d p).ofLp)) =
        forgetTime d p := by
      ext i
      simp [forgetTime_apply]
    have h₃ := DFunLike.congr_fun (h₂.sub h₁).fderiv
      (WithLp.toLp 2 (Fin.cons (-deriv profile (p 0)) (forgetTime d p).ofLp))
    rw [sub_apply, ContinuousLinearMap.comp_apply, hv] at h₃
    refine ne_of_eq_of_ne h₃ ?_
    suffices 2 * ‖forgetTime d p‖ ^ 2 + deriv profile (p 0) * deriv profile (p 0) ≠ 0 by simpa
    have h := mul_self_nonneg (deriv profile (p 0))
    exact fun h' ↦ deriv_profile_ne_zero (t := p 0) (by nlinarith [sq_nonneg ‖forgetTime d p‖])
      (mul_self_eq_zero.1 (by nlinarith [sq_nonneg ‖forgetTime d p‖]))⟩

variable {d}

/-- A point `(t, v)` lies in the manifold if and only if `|v|² = ψ(t)`. -/
theorem mem_disc_iff {p : EuclideanSpace ℝ (Fin (d + 1))} :
    p ∈ (disc d).1 ↔ ‖forgetTime d p‖ ^ 2 = profile (p 0) :=
  sub_eq_zero

/-- Before the time `1/3` there is nothing. -/
theorem notMem_disc_of_lt {p : EuclideanSpace ℝ (Fin (d + 1))} (h : p 0 < 1 / 3) :
    p ∉ (disc d).1 := fun hp ↦ by
  rw [mem_disc_iff, profile_of_le (by linarith)] at hp
  linarith [sq_nonneg ‖forgetTime d p‖]

/-- From the time `2/3` on the manifold is the product with the sphere. -/
theorem mem_disc_iff_of_ge {p : EuclideanSpace ℝ (Fin (d + 1))} (h : 2 / 3 ≤ p 0) :
    p ∈ (disc d).1 ↔ forgetTime d p ∈ Metric.sphere 0 1 := by
  rw [mem_disc_iff, profile_of_ge h, mem_sphere_zero_iff_norm,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

/-- Between the walls the manifold is compact. -/
theorem isCompact_disc : IsCompact ((disc d).1 ∩ {p | p 0 ∈ Icc 0 1}) := by
  have hc : IsClosed (disc d).1 := isClosed_of_closure_subset (by simpa using (disc d).2.2.1)
  refine Metric.isCompact_of_isClosed_isBounded (hc.inter (isClosed_Icc.preimage (by fun_prop))) ?_
  refine (Metric.isBounded_closedBall (x := 0) (r := 2)).subset fun p hp ↦ ?_
  have h₁ : ‖forgetTime d p‖ ^ 2 ≤ 1 := by
    rw [mem_disc_iff.1 hp.1, profile]
    nlinarith [Real.smoothTransition.le_one (6 * p 0 - 3), hp.2.2]
  have h₂ : ‖p‖ ^ 2 = p 0 ^ 2 + ‖forgetTime d p‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, forgetTime_apply]
  rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) zero_le_two, h₂]
  nlinarith [hp.2.1, hp.2.2]

end ComparisonTheorems.CobordismCategory.Disc
