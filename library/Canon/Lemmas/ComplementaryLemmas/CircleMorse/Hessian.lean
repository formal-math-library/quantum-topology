/-
The critical points of the real part on the circle.
-/
import Canon.Geometry.Manifold.MorseTheory.Fiberwise
import Canon.Lemmas.ComplementaryLemmas.CircleMorse.Flow
import Canon.Lemmas.ComplementaryLemmas.MorseChoices.Orientation

/-!
# The critical points of the real part on the circle

The lowest point has Morse index `0` and the highest point has Morse index `1`.  With the metric of
length one the real part is Morse–Smale.
-/

open Set Filter Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.CircleMorse

/-- At a critical point the second derivative along a curve depends only on its velocity. -/
theorem deriv_deriv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ}
    {c : ℝ → E} {s : ℝ} (hG : ContDiffAt ℝ 2 G (c s)) (hc : ContDiffAt ℝ 2 c s)
    (h : fderiv ℝ G (c s) = 0) : deriv (deriv (G ∘ c)) s =
      fderiv ℝ (fderiv ℝ G) (c s) (deriv c s) (deriv c s) := by
  have h₁ : deriv (G ∘ c) =ᶠ[𝓝 s] fun x => fderiv ℝ G (c x) (deriv c x) := by
    filter_upwards [hc.continuousAt.eventually (hG.eventually (by simp)), hc.eventually (by simp)]
      with x hx hx'
    exact ((hx.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
      (hx'.differentiableAt (by simp)).hasDerivAt).deriv
  have h₂ := ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt s (hc.differentiableAt (by simp)).hasDerivAt
  have h₃ : DifferentiableAt ℝ (deriv c) s := by
    have e : deriv c = fun x => fderiv ℝ c x 1 := funext fun x => fderiv_apply_one_eq_deriv.symm
    rw [e]
    exact ((hc.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by simp)
  rw [h₁.deriv_eq]
  refine (h₂.clm_apply h₃.hasDerivAt).deriv.trans ?_
  rw [Function.comp_apply, h, zero_apply, add_zero]

theorem mfderiv_re_eq_zero_iff {z : Circle} : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) re z = 0 ↔ im z = 0 := by
  have h := mfderiv_re_turn z
  constructor
  · intro h0
    rw [h0] at h
    exact neg_eq_zero.1 h.symm
  · intro h0
    rw [h0, neg_zero] at h
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := mfderiv (𝓡 1) 𝓘(ℝ, ℝ) re z
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨a, rfl⟩ := exists_smul_turn z w
    exact (L.map_smul a _).trans ((congrArg (a * ·) h).trans (mul_zero a))

/-- The Hessian of the real part at a critical point. -/
theorem exists_hessian {p : Circle} (hp : im p = 0) :
    ∃ u, secondDerivInChart (𝓡 1) re p u u = -re p := by
  set φ := extChartAt (𝓡 1) p
  let c : ℝ → EuclideanSpace ℝ (Fin 1) := fun s => φ (rotate (p, s))
  have hp0 : rotate (p, 0) = p := by simp [rotate]
  have hc0 : c 0 = φ p := congrArg φ hp0
  have hG : ContDiffAt ℝ ∞ (re ∘ φ.symm) (φ p) := by
    have h := (contMDiffAt_iff.1 (contMDiff_re p)).2
    rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h
    exact h
  have hr : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun s => rotate (p, s) :=
    (contMDiff_rotate.of_le le_top).comp (contMDiff_const.prodMk contMDiff_id)
  have hc : ContDiffAt ℝ ∞ c 0 := by
    refine ContMDiffAt.contDiffAt ((?_ : ContMDiffAt (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ φ
      (rotate (p, 0))).comp 0 hr.contMDiffAt)
    rw [hp0]
    exact contMDiffAt_extChartAt
  have hev : (re ∘ φ.symm) ∘ c =ᶠ[𝓝 0] fun s => re (rotate (p, s)) := by
    have h : Tendsto (fun s => rotate (p, s)) (𝓝 0) (𝓝 p) := hr.continuous.tendsto' 0 p hp0
    filter_upwards [h.eventually (extChartAt_source_mem_nhds (I := 𝓡 1) p)] with s hs
    exact congrArg re (φ.left_inv hs)
  refine ⟨deriv c 0, ?_⟩
  have h₁ := deriv_deriv_comp (G := re ∘ φ.symm) (c := c) (s := 0) (by
    rw [hc0]
    exact hG.of_le (by norm_cast)) (hc.of_le (by norm_cast)) ?_
  · rw [hev.deriv.deriv_eq, hc0] at h₁
    refine h₁.symm.trans ?_
    have e : (fun s => re (rotate (p, s))) = fun s => re p * Real.cos s := by
      funext s
      have h : re (rotate (p, s)) = re p * re (Circle.exp s) - im p * im (Circle.exp s) :=
        Complex.mul_re _ _
      rw [h, hp, zero_mul, sub_zero, re_exp]
    rw [e]
    simp
  · have h := (contMDiff_re.mdifferentiable (by simp) p).mfderiv
    rw [mfderiv_re_eq_zero_iff.2 hp, ModelWithCorners.range_eq_univ, fderivWithin_univ] at h
    rw [hc0]
    exact h.symm

theorem re_ne_zero {p : Circle} (hp : im p = 0) : re p ≠ 0 := by
  intro h
  have := re_sq_add_im_sq p
  simp [hp, h] at this

/-- The Hessian at a critical point `p` is `-re p` times the square of a coordinate. -/
theorem exists_hessian_smul {p : Circle} (hp : im p = 0) : ∃ u : EuclideanSpace ℝ (Fin 1),
    ∀ v, ∃ a : ℝ, v = a • u ∧ (v ≠ 0 → a ≠ 0) ∧
      secondDerivInChart (𝓡 1) re p v u = a * -re p ∧
      secondDerivInChart (𝓡 1) re p v v = a ^ 2 * -re p := by
  obtain ⟨u, hu⟩ := exists_hessian hp
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [map_zero] at hu
    exact re_ne_zero hp (neg_eq_zero.1 hu.symm)
  refine ⟨u, fun v => ?_⟩
  obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one finrank_euclideanSpace_fin hu0 v
  refine ⟨a, rfl, fun h => left_ne_zero_of_smul h, ?_, ?_⟩
  · rw [map_smul, smul_apply, hu, smul_eq_mul]
  · rw [map_smul, map_smul, smul_apply, hu, smul_eq_mul, smul_eq_mul]
    ring

/-- The critical points of the real part are nondegenerate. -/
theorem injective_hessian {p : Circle} (hp : im p = 0) :
    Function.Injective (secondDerivInChart (𝓡 1) re p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨u, h⟩ := exists_hessian_smul hp
  obtain ⟨a, -, ha, h₁, -⟩ := h v
  by_contra h0
  rw [hv, zero_apply] at h₁
  exact mul_ne_zero (ha h0) (neg_ne_zero.2 (re_ne_zero hp)) h₁.symm

theorem morseIndex_one : morseIndex (𝓡 1) re 1 = 1 := by
  obtain ⟨u, h⟩ := exists_hessian_smul im_one
  refine IsGreatest.csSup_eq ⟨⟨⊤, by rw [finrank_top, finrank_euclideanSpace_fin],
    fun v _ hv => ?_⟩, ?_⟩
  · obtain ⟨a, -, ha, -, h₂⟩ := h v
    rw [h₂, re_one]
    have := sq_pos_of_ne_zero (ha hv)
    linarith
  · rintro n ⟨V, rfl, -⟩
    exact (Submodule.finrank_le V).trans_eq finrank_euclideanSpace_fin

theorem morseIndex_bottom : morseIndex (𝓡 1) re bottom = 0 := by
  obtain ⟨u, h⟩ := exists_hessian_smul im_bottom
  refine IsGreatest.csSup_eq ⟨⟨⊥, finrank_bot ℝ _, fun v hv h => (h hv).elim⟩, ?_⟩
  rintro n ⟨V, rfl, hV⟩
  have : V = ⊥ := (Submodule.eq_bot_iff V).2 fun v hv => by
    by_contra hne
    obtain ⟨a, -, -, -, h₂⟩ := h v
    have h1 := hV v hv hne
    rw [h₂, re_bottom] at h1
    nlinarith [sq_nonneg a]
  exact (this ▸ finrank_bot ℝ _).le

theorem eq_of_im_eq_zero {p : Circle} (hp : im p = 0) : p = bottom ∨ p = 1 := by
  have h := re_sq_add_im_sq p
  have h₁ : (re p + 1) * (re p - 1) = 0 := by
    rw [hp] at h
    linear_combination h
  exact (mul_eq_zero.1 h₁).imp (fun h => eq_bottom_of_re_le (by linarith))
    fun h => eq_one_of_le_re (by linarith)

theorem one_ne_bottom : (1 : Circle) ≠ bottom := by
  intro h
  have := re_one.symm.trans ((congrArg re h).trans re_bottom)
  norm_num at this

/-- With the metric of length one the real part is Morse–Smale. -/
theorem isMorseSmaleOn (K : Set Circle) : IsMorseSmaleOn (𝓡 1) K re grad := by
  refine ⟨fun p _ hp => injective_hessian (mfderiv_re_eq_zero_iff.1 hp),
    fun p _ q _ hp hq y _ hyp hyq => ?_⟩
  have hs (h : y ≠ bottom) := span_chartTangentCone (I := 𝓡 1)
    (mem_of_superset (isOpen_ne.mem_nhds h) fun _ => mem_stable)
  have hu (h : y ≠ 1) := span_chartTangentCone (I := 𝓡 1)
    (mem_of_superset (isOpen_ne.mem_nhds h) fun _ => mem_unstable)
  rcases eq_of_im_eq_zero (mfderiv_re_eq_zero_iff.1 hp) with rfl | rfl
  · rcases eq_or_ne y 1 with rfl | h
    · rcases eq_of_im_eq_zero (mfderiv_re_eq_zero_iff.1 hq) with rfl | rfl
      · exact absurd (eq_bottom_of_flow hyq) one_ne_bottom
      · rw [hs one_ne_bottom, sup_top_eq]
    · rw [hu h, top_sup_eq]
  · obtain rfl := eq_one_of_flow hyp
    rcases eq_of_im_eq_zero (mfderiv_re_eq_zero_iff.1 hq) with rfl | rfl
    · exact absurd (eq_bottom_of_flow hyq) one_ne_bottom
    · rw [hs one_ne_bottom, sup_top_eq]

end ComplementaryLemmas.CircleMorse
