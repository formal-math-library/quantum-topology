/-
Families of holomorphic discs in real dimension four.
-/
import Canon.Lemmas.Analysis.HausdorffDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Families of holomorphic discs

Let `J` be an almost complex structure near the origin of `ℂ × ℂ` that is standard at the origin,
and `G (x, ζ, ·)` a holomorphic disc through `(x, 0)` with the tangent vector `(ζ, 1)`. For each `ζ`
the map `(x, z) ↦ G (x, ζ, z)` is a chart, in which the planes `{x} × ℂ` are complex lines. On some
of the discs through the origin there is a circle that misses a given set of dimension two.

## Main results

* `EmbeddedContact.IsDiscFamily.exists_circle`: some circle about the origin on one of the discs
  misses a given set of dimension two.
* `EmbeddedContact.IsDiscFamily.exists_radius`: the coordinates near the origin.
-/

open Complex Metric Set Filter
open ContinuousLinearMap (inl inr fst snd)
open scoped ContDiff Topology

noncomputable section

namespace EmbeddedContact

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}

/-- The map `G` consists of holomorphic discs through the points `(x, 0)` with the tangent vectors
`(ζ, 1)`. -/
structure IsDiscFamily (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (r : ℝ) (G : ℂ × ℂ × ℂ → ℂ × ℂ) :
    Prop where
  pos : 0 < r
  contDiffOn : ContDiffOn ℝ ∞ G (ball 0 r)
  mapsTo : MapsTo G (ball 0 r) (ball 0 1)
  apply_zero (x ζ : ℂ) (hx : ‖x‖ < r) (hζ : ‖ζ‖ < r) : G (x, ζ, 0) = (x, 0)
  fderiv_one (x ζ : ℂ) (hx : ‖x‖ < r) (hζ : ‖ζ‖ < r) :
    fderiv ℝ (fun z => G (x, ζ, z)) 0 1 = (ζ, 1)
  fderiv_I (x ζ z : ℂ) (hx : ‖x‖ < r) (hζ : ‖ζ‖ < r) (hz : ‖z‖ < r) :
    fderiv ℝ (fun z => G (x, ζ, z)) z I =
      J (G (x, ζ, z)) (fderiv ℝ (fun z => G (x, ζ, z)) z 1)

namespace IsDiscFamily

variable {r : ℝ} {G : ℂ × ℂ × ℂ → ℂ × ℂ} (h : IsDiscFamily J r G)
include h

/-- The family is smooth. -/
theorem contDiffAt {q : ℂ × ℂ × ℂ} (hq : ‖q‖ < r) : ContDiffAt ℝ ∞ G q :=
  h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hq))

/-- The family is differentiable. -/
theorem hasFDerivAt {q : ℂ × ℂ × ℂ} (hq : ‖q‖ < r) : HasFDerivAt G (fderiv ℝ G q) q :=
  ((h.contDiffAt hq).differentiableAt (by simp)).hasFDerivAt

/-- The derivative of a disc is a partial derivative of the family. -/
theorem fderiv_disc {q : ℂ × ℂ × ℂ} (hq : ‖q‖ < r) (w : ℂ) :
    fderiv ℝ (fun z => G (q.1, q.2.1, z)) q.2.2 w = fderiv ℝ G q (0, 0, w) := by
  have h1 : HasFDerivAt (fun z : ℂ => (q.1, q.2.1, z)) ((0 : ℂ →L[ℝ] ℂ).prod
      ((0 : ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℂ))) q.2.2 :=
    (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  exact DFunLike.congr_fun
    (HasFDerivAt.comp (f := fun z : ℂ => (q.1, q.2.1, z)) q.2.2 (h.hasFDerivAt hq) h1).fderiv w

/-- The discs are holomorphic. -/
theorem fderiv_I_mul (h2 : ∀ p ∈ ball (0 : ℂ × ℂ) 1, ∀ u, J p (J p u) = -u) {q : ℂ × ℂ × ℂ}
    (hq : ‖q‖ < r) (w : ℂ) :
    fderiv ℝ G q (0, 0, I * w) = J (G q) (fderiv ℝ G q (0, 0, w)) := by
  have h3 : fderiv ℝ G q (0, 0, I) = J (G q) (fderiv ℝ G q (0, 0, 1)) := by
    rw [← h.fderiv_disc hq, ← h.fderiv_disc hq]
    exact h.fderiv_I _ _ _ ((norm_fst_le q).trans_lt hq)
      (((norm_fst_le _).trans (norm_snd_le q)).trans_lt hq)
      (((norm_snd_le _).trans (norm_snd_le q)).trans_lt hq)
  have h4 : ∀ w : ℂ, ((0, 0, w) : ℂ × ℂ × ℂ) = w.re • (0, 0, 1) + w.im • (0, 0, I) := fun w => by
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    simp [re_add_im]
  rw [h4 (I * w), h4 w, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h3, map_add,
    map_smul, map_smul, h2 _ (h.mapsTo (mem_ball_zero_iff.2 hq))]
  simp
  abel

/-- The derivative in the point and in the tangent vector at the time zero. -/
theorem fderiv_left {x ζ : ℂ} (hx : ‖x‖ < r) (hζ : ‖ζ‖ < r) (v η : ℂ) :
    fderiv ℝ G (x, ζ, 0) (v, η, 0) = (v, 0) := by
  have h1 : HasFDerivAt (fun y : ℂ × ℂ => (y.1, y.2, (0 : ℂ))) ((fst ℝ ℂ ℂ).prod
      ((snd ℝ ℂ ℂ).prod (0 : ℂ × ℂ →L[ℝ] ℂ))) (x, ζ) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
  have hq : ‖((x, ζ, 0) : ℂ × ℂ × ℂ)‖ < r := max_lt hx (max_lt hζ (by rw [norm_zero]; exact h.pos))
  have h2 := HasFDerivAt.comp (f := fun y : ℂ × ℂ => (y.1, y.2, (0 : ℂ))) (x, ζ)
    (h.hasFDerivAt hq) h1
  have h3 : G ∘ (fun y : ℂ × ℂ => (y.1, y.2, (0 : ℂ))) =ᶠ[𝓝 (x, ζ)] fun y => (y.1, (0 : ℂ)) := by
    filter_upwards [(continuous_fst.norm.tendsto (x, ζ)).eventually (gt_mem_nhds hx),
      (continuous_snd.norm.tendsto (x, ζ)).eventually (gt_mem_nhds hζ)] with y hy1 hy2
    exact h.apply_zero _ _ hy1 hy2
  have h4 : HasFDerivAt (fun y : ℂ × ℂ => (y.1, (0 : ℂ))) ((fst ℝ ℂ ℂ).prod
      (0 : ℂ × ℂ →L[ℝ] ℂ)) (x, ζ) := hasFDerivAt_fst.prodMk (hasFDerivAt_const _ _)
  exact DFunLike.congr_fun (h2.unique (h4.congr_of_eventuallyEq h3)) (v, η)

/-- The discs through the origin are tangent to complex lines. -/
theorem fderiv_right (h2 : ∀ p ∈ ball (0 : ℂ × ℂ) 1, ∀ u, J p (J p u) = -u)
    (h0 : ∀ u, J 0 u = I • u) {ζ : ℂ} (hζ : ‖ζ‖ < r) (w : ℂ) :
    fderiv ℝ G (0, ζ, 0) (0, 0, w) = w • (ζ, 1) := by
  have h3 : ‖(0 : ℂ)‖ < r := by rw [norm_zero]; exact h.pos
  have hq : ‖((0, ζ, 0) : ℂ × ℂ × ℂ)‖ < r := max_lt h3 (max_lt hζ h3)
  have h4 : fderiv ℝ G (0, ζ, 0) (0, 0, 1) = (ζ, 1) := by
    rw [← h.fderiv_disc hq]
    exact h.fderiv_one _ _ h3 hζ
  have h5 := h.fderiv_I_mul h2 hq 1
  have h6 : G (0, ζ, 0) = 0 := h.apply_zero 0 ζ h3 hζ
  rw [mul_one, h6, h0, h4] at h5
  have h7 : ((0, 0, w) : ℂ × ℂ × ℂ) = w.re • (0, 0, 1) + w.im • (0, 0, I) :=
    Prod.ext (by simp) (Prod.ext (by simp) (by simp [re_add_im]))
  rw [h7, map_add, map_smul, map_smul, h4, h5, ← re_add_im w, add_smul, mul_smul]
  simp

/-- The discs through the origin with different tangent vectors move apart. -/
theorem exists_injective_fderiv (h2 : ∀ p ∈ ball (0 : ℂ × ℂ) 1, ∀ u, J p (J p u) = -u)
    (h0 : ∀ u, J 0 u = I • u) : ∃ δ > 0, δ ≤ r ∧ ∀ q : ℂ × ℂ, ‖q‖ < δ → q.2 ≠ 0 →
      Function.Injective (fderiv ℝ G (0, q) ∘L inr ℝ ℂ (ℂ × ℂ)) := by
  have hr := h.pos
  have hG2 : ContDiffAt ℝ ∞ (fderiv ℝ G) 0 :=
    (h.contDiffAt (by rwa [norm_zero])).fderiv_right (m := ∞) (by simp)
  have hD : HasStrictFDerivAt (fun q : ℂ × ℂ => fderiv ℝ G (0, q))
      (fderiv ℝ (fderiv ℝ G) 0 ∘L inr ℝ ℂ (ℂ × ℂ)) 0 :=
    HasStrictFDerivAt.comp (f := fun q : ℂ × ℂ => ((0 : ℂ), q)) 0
      (hG2.hasStrictFDerivAt (by simp)) (inr ℝ ℂ (ℂ × ℂ)).hasStrictFDerivAt
  -- the mixed second derivative
  have hmix : ∀ w η : ℂ, fderiv ℝ (fderiv ℝ G) 0 (0, 0, w) (0, η, 0) = (w * η, 0) := fun w η => by
    have h3 : IsSymmSndFDerivAt ℝ G 0 :=
      ((h.contDiffAt (by rwa [norm_zero])).of_le (WithTop.coe_le_coe.2 le_top :
        ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞)).isSymmSndFDerivAt (by simp)
    have h4 : HasFDerivAt (fun ζ : ℂ => fderiv ℝ G (0, ζ, 0) (0, 0, w)) _ 0 :=
      (HasFDerivAt.comp (f := fun ζ : ℂ => (ζ, (0 : ℂ))) 0 hD.hasFDerivAt
        (inl ℝ ℂ ℂ).hasFDerivAt).clm_apply (hasFDerivAt_const (0, 0, w) 0)
    have h5 : (fun ζ : ℂ => fderiv ℝ G (0, ζ, 0) (0, 0, w)) =ᶠ[𝓝 0] fun ζ => w • (ζ, 1) := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hr] with ζ hζ
      exact h.fderiv_right h2 h0 (mem_ball_zero_iff.1 hζ) w
    have h6 : HasFDerivAt (fun ζ : ℂ => w • (ζ, (1 : ℂ))) (w • inl ℝ ℂ ℂ) 0 :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).prodMk (hasFDerivAt_const 1 0)).const_smul w
    have h7 := DFunLike.congr_fun (h4.unique (h6.congr_of_eventuallyEq h5)) η
    rw [h3]
    simpa using h7
  have h3 := hD.isLittleO.def (c := 1 / 4) (by norm_num)
  rw [nhds_prod_eq, Filter.Eventually, mem_prod_same_iff] at h3
  obtain ⟨U, hU, h3⟩ := h3
  have h4 := hD.hasFDerivAt.continuousAt.eventually
    (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff_ball.1 (h4.and hU)
  refine ⟨min δ r, lt_min hδ hr, min_le_right _ _, fun q hq hz => ?_⟩
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hqr := hq.trans_le (min_le_right _ _)
  have hq1 : ‖q.1‖ < min δ r := (norm_fst_le q).trans_lt hq
  have hr0 : ‖(0 : ℂ)‖ < r := by rwa [norm_zero]
  have hqδ := h5 q (mem_ball_zero_iff.2 (hq.trans_le (min_le_left _ _)))
  have hqU : (q.1, (0 : ℂ)) ∈ U := (h5 _ (mem_ball_zero_iff.2 (by
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    exact hq1.trans_le (min_le_left _ _)))).2
  have e1 : ‖fderiv ℝ G (0, q) (0, x.1, 0) - (q.2 * x.1, 0)‖ ≤ 1 / 4 * (‖q.2‖ * ‖x.1‖) := by
    have h6 := h3 (mk_mem_prod hqδ.2 hqU)
    have h7 := ContinuousLinearMap.le_of_opNorm_le _ h6 (0, x.1, 0)
    have h8 : q - (q.1, 0) = (0, q.2) := Prod.ext (sub_self _) (sub_zero _)
    simp only [sub_apply, h8, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hmix,
      h.fderiv_left hr0 (hq1.trans_le (min_le_right _ _))] at h7
    simpa [Prod.norm_def, mul_assoc] using h7
  have e2 : ‖fderiv ℝ G (0, q) (0, 0, x.2) - (0, x.2)‖ ≤ 1 / 4 * ‖x.2‖ := by
    have h6 := ContinuousLinearMap.le_of_opNorm_le _ (mem_ball_iff_norm.1 hqδ.1).le (0, 0, x.2)
    have h7 : (fun q : ℂ × ℂ => fderiv ℝ G (0, q)) 0 (0, 0, x.2) = x.2 • (0, 1) :=
      h.fderiv_right h2 h0 hr0 x.2
    rw [sub_apply, h7] at h6
    simpa [Prod.norm_def] using h6
  have e3 : (q.2 * x.1, x.2) = -((fderiv ℝ G (0, q) (0, x.1, 0) - (q.2 * x.1, 0)) +
      (fderiv ℝ G (0, q) (0, 0, x.2) - (0, x.2))) := by
    have h6 : fderiv ℝ G (0, q) (0, x.1, 0) + fderiv ℝ G (0, q) (0, 0, x.2) = 0 := by
      rw [← map_add]
      simpa using hx
    rw [sub_add_sub_comm, h6]
    simp
  have e4 := (norm_neg _).trans_le ((norm_add_le _ _).trans (add_le_add e1 e2))
  rw [← e3, Prod.norm_mk, max_le_iff, norm_mul] at e4
  have e5 : ‖x.2‖ = 0 := by
    linarith [norm_nonneg x.2, mul_nonneg (norm_nonneg q.2) (norm_nonneg x.1)]
  have e6 : ‖q.2‖ * ‖x.1‖ = 0 := by
    linarith [mul_nonneg (norm_nonneg q.2) (norm_nonneg x.1)]
  exact Prod.ext (norm_eq_zero.1 ((mul_eq_zero.1 e6).resolve_left (norm_ne_zero_iff.2 hz)))
    (norm_eq_zero.1 e5)

/-- **Some circle misses** a set of dimension two. -/
theorem exists_circle (h2 : ∀ p ∈ ball (0 : ℂ × ℂ) 1, ∀ u, J p (J p u) = -u)
    (h0 : ∀ u, J 0 u = I • u) {Z : Set (ℂ × ℂ)} (hZ : dimH (Z ∩ ball 0 1) ≤ 2) {ε : ℝ}
    (hε : 0 < ε) : ∃ (ζ : ℂ) (ρ : ℝ), ‖ζ‖ < ε ∧ 0 < ρ ∧ ρ < ε ∧
      ∀ z : ℂ, ‖z‖ = ρ → G (0, ζ, z) ∉ Z := by
  obtain ⟨δ, hδ, hδr, hF⟩ := h.exists_injective_fderiv h2 h0
  have hdim : dimH ({q : ℂ × ℂ | ‖q‖ < δ ∧ q.2 ≠ 0} ∩
      (fun q => G (0, q)) ⁻¹' (Z ∩ ball 0 1)) ≤ 2 :=
    (HausdorffDimension.dimH_inter_preimage_le (fun q hq => ⟨_, hF q hq.1 hq.2,
      HasStrictFDerivAt.comp (f := fun q : ℂ × ℂ => ((0 : ℂ), q)) q
        ((h.contDiffAt (by simpa using hq.1.trans_le hδr)).hasStrictFDerivAt (by simp))
        (inr ℝ ℂ (ℂ × ℂ)).hasStrictFDerivAt⟩) _).trans hZ
  have hlip : LipschitzWith 1 fun q : ℂ × ℂ => (q.1, ‖q.2‖) := by
    simpa using LipschitzWith.prod_fst.prodMk (lipschitzWith_one_norm.comp LipschitzWith.prod_snd)
  have h3 := dense_compl_of_dimH_lt_finrank (E := ℂ × ℝ)
    ((hlip.dimH_image_le _).trans_lt (hdim.trans_lt (by
      rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]
      norm_num)))
  have hε' : 0 < min ε δ := lt_min hε hδ
  obtain ⟨⟨ζ, ρ⟩, ⟨hζ, hρ⟩, h4⟩ := h3.inter_open_nonempty (ball 0 (min ε δ) ×ˢ Ioo 0 (min ε δ))
    (isOpen_ball.prod isOpen_Ioo) ⟨(0, min ε δ / 2), mem_ball_self hε', half_pos hε',
      half_lt_self hε'⟩
  have hζ' := mem_ball_zero_iff.1 hζ
  refine ⟨ζ, ρ, hζ'.trans_le (min_le_left _ _), hρ.1, hρ.2.trans_le (min_le_left _ _),
    fun z hz hZ => h4 ⟨(ζ, z), ⟨⟨?_, ?_⟩, hZ, h.mapsTo (mem_ball_zero_iff.2 ?_)⟩, ?_⟩⟩
  · exact (max_lt hζ' (hz.trans_lt hρ.2)).trans_le (min_le_right _ _)
  · exact norm_ne_zero_iff.1 (hz ▸ hρ.1.ne')
  · have h5 := ((max_lt hζ' (hz.trans_lt hρ.2)).trans_le (min_le_right _ _)).trans_le hδr
    rw [Prod.norm_mk, norm_zero]
    exact max_lt h.pos h5
  · exact Prod.ext rfl hz

end IsDiscFamily

/-- The derivative of a family of discs in the point and in the time. -/
def discDeriv (G : ℂ × ℂ × ℂ → ℂ × ℂ) (q : ℂ × ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  fderiv ℝ G q ∘L (fst ℝ ℂ ℂ).prod ((0 : ℂ × ℂ →L[ℝ] ℂ).prod (snd ℝ ℂ ℂ))

/-- The almost complex structure in the coordinates of a family of discs. -/
def discStructure (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (G : ℂ × ℂ × ℂ → ℂ × ℂ) (q : ℂ × ℂ × ℂ) :
    ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (discDeriv G q).inverse ∘L J (G q) ∘L discDeriv G q

/-- The derivative in the point and in the time is a part of the derivative. -/
theorem discDeriv_apply (G : ℂ × ℂ × ℂ → ℂ × ℂ) (q : ℂ × ℂ × ℂ) (v w : ℂ) :
    discDeriv G q (v, w) = fderiv ℝ G q (v, 0, w) := rfl

namespace IsDiscFamily

variable {r : ℝ} {G : ℂ × ℂ × ℂ → ℂ × ℂ} (h : IsDiscFamily J r G)
include h

/-- At the origin the derivative in the point and in the time is the identity. -/
theorem discDeriv_zero (h2 : ∀ p ∈ ball (0 : ℂ × ℂ) 1, ∀ u, J p (J p u) = -u)
    (h0 : ∀ u, J 0 u = I • u) : discDeriv G 0 = ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
  have hr0 : ‖(0 : ℂ)‖ < r := by rw [norm_zero]; exact h.pos
  refine ContinuousLinearMap.ext fun x => ?_
  have h3 : ((x.1, 0, x.2) : ℂ × ℂ × ℂ) = (x.1, 0, 0) + (0, 0, x.2) := by simp
  have h4 : fderiv ℝ G 0 (x.1, 0, 0) = (x.1, 0) := h.fderiv_left hr0 hr0 x.1 0
  have h5 : fderiv ℝ G 0 (0, 0, x.2) = x.2 • (0, 1) := h.fderiv_right h2 h0 hr0 x.2
  rw [show discDeriv G 0 x = fderiv ℝ G 0 (x.1, 0, x.2) from rfl, h3, map_add, h4, h5]
  simp

/-- The derivative in the point and in the time is smooth. -/
theorem contDiffAt_discDeriv {q : ℂ × ℂ × ℂ} (hq : ‖q‖ < r) : ContDiffAt ℝ ∞ (discDeriv G) q :=
  ((h.contDiffAt hq).fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const

/-- The structure in the coordinates is smooth. -/
theorem contDiffAt_discStructure (hJ : ContDiffOn ℝ ∞ J (ball 0 1)) {q : ℂ × ℂ × ℂ} (hq : ‖q‖ < r)
    (hi : (discDeriv G q).IsInvertible) : ContDiffAt ℝ ∞ (discStructure J G) q :=
  (hi.contDiffAt_map_inverse.comp q (h.contDiffAt_discDeriv hq)).clm_comp
    (((hJ.contDiffAt (isOpen_ball.mem_nhds (h.mapsTo (mem_ball_zero_iff.2 hq)))).comp q
      (h.contDiffAt hq)).clm_comp (h.contDiffAt_discDeriv hq))

/-- The planes of the discs are complex. -/
theorem discStructure_apply_right (h2 : ∀ p ∈ ball (0 : ℂ × ℂ) 1, ∀ u, J p (J p u) = -u)
    {q : ℂ × ℂ × ℂ} (hq : ‖q‖ < r) (hi : (discDeriv G q).IsInvertible) (w : ℂ) :
    discStructure J G q (0, w) = (0, I * w) := by
  have h3 := h.fderiv_I_mul h2 hq w
  rw [← discDeriv_apply, ← discDeriv_apply] at h3
  rw [discStructure, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← h3,
    hi.inverse_apply_self]

/-- Near the origin the coordinates are embeddings and the structure is almost standard. -/
theorem exists_radius (hJ : ContDiffOn ℝ ∞ J (ball 0 1))
    (h2 : ∀ p ∈ ball (0 : ℂ × ℂ) 1, ∀ u, J p (J p u) = -u) (h0 : ∀ u, J 0 u = I • u) {δ : ℝ}
    (hδ : 0 < δ) : ∃ s > 0, s ≤ r ∧ ∃ K > 0, (∀ q ∈ ball 0 s, ‖G q‖ < δ ∧
      (discDeriv G q).IsInvertible ∧ ∀ u, ‖discStructure J G q u - I • u‖ ≤ ‖u‖ / 9) ∧
      (∀ p ∈ ball 0 s, ∀ q ∈ ball 0 s, ‖discStructure J G p - discStructure J G q‖ ≤ K * ‖p - q‖) ∧
      ∀ p ∈ ball 0 s, ∀ q ∈ ball 0 s, p.2.1 = q.2.1 → G p = G q → p = q := by
  have hr0 : ‖(0 : ℂ)‖ < r := by rw [norm_zero]; exact h.pos
  have hr1 : ‖(0 : ℂ × ℂ × ℂ)‖ < r := by rw [norm_zero]; exact h.pos
  have hG0 : G 0 = 0 := h.apply_zero 0 0 hr0 hr0
  have hD0 := h.discDeriv_zero h2 h0
  have hi0 : (discDeriv G 0).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ (ℂ × ℂ), by rw [hD0]; rfl⟩
  have hS := h.contDiffAt_discStructure hJ hr1 hi0
  have hS0 : ∀ u, discStructure J G 0 u = I • u := fun u => by
    have h3 := hi0.self_apply_inverse (J (G 0) (discDeriv G 0 u))
    nth_rw 1 [hD0] at h3
    refine h3.trans ?_
    rw [hG0, h0, hD0]
    rfl
  have e1 : ∀ᶠ q in 𝓝 0, ‖G q‖ < δ := by
    refine (h.contDiffAt hr1).continuousAt.norm.eventually (gt_mem_nhds (?_ : ‖G 0‖ < δ))
    rwa [hG0, norm_zero]
  have e2 : ∀ᶠ q in 𝓝 0, (discDeriv G q).IsInvertible := by
    have h3 := ContinuousLinearEquiv.nhds (ContinuousLinearEquiv.refl ℝ (ℂ × ℂ))
    rw [show ((ContinuousLinearEquiv.refl ℝ (ℂ × ℂ) : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ)) :
      ℂ × ℂ →L[ℝ] ℂ × ℂ) = discDeriv G 0 from hD0.symm] at h3
    exact (h.contDiffAt_discDeriv hr1).continuousAt.eventually h3
  have e3 : ∀ᶠ q in 𝓝 0, ‖discStructure J G q - discStructure J G 0‖ < 1 / 9 :=
    (hS.continuousAt.eventually (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 9))).mono
      fun q hq => mem_ball_iff_norm.1 hq
  obtain ⟨K, t, ht, hK⟩ := (hS.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  obtain ⟨t', ht', hinj⟩ : ∃ t ∈ 𝓝 (0 : ℂ × ℂ × ℂ), ∀ p ∈ t, ∀ q ∈ t, p.2.1 = q.2.1 → G p = G q →
      p = q := by
    have h3 := ((h.contDiffAt hr1).hasStrictFDerivAt (by simp)).isLittleO.def (c := 1 / 2)
      (by norm_num)
    rw [nhds_prod_eq, Filter.Eventually, mem_prod_same_iff] at h3
    obtain ⟨t, ht, h3⟩ := h3
    refine ⟨t, ht, fun p hp q hq hpq hG => ?_⟩
    have h4 : ‖G p - G q - fderiv ℝ G 0 (p - q)‖ ≤ 1 / 2 * ‖p - q‖ := h3 (mk_mem_prod hp hq)
    have h5 : p - q = ((p - q).1, 0, (p - q).2.2) :=
      Prod.ext rfl (Prod.ext (sub_eq_zero.2 hpq) rfl)
    rw [hG, sub_self, zero_sub, norm_neg, h5, ← discDeriv_apply, hD0] at h4
    have h6 : ‖((p - q).1, (p - q).2.2)‖ = 0 := by
      have h7 : ‖(((p - q).1, 0, (p - q).2.2) : ℂ × ℂ × ℂ)‖ = ‖((p - q).1, (p - q).2.2)‖ := by
        simp [Prod.norm_def]
      rw [h7] at h4
      linarith [norm_nonneg ((p - q).1, (p - q).2.2),
        show ‖ContinuousLinearMap.id ℝ (ℂ × ℂ) ((p - q).1, (p - q).2.2)‖ =
          ‖((p - q).1, (p - q).2.2)‖ from rfl]
    have h7 := norm_eq_zero.1 h6
    refine sub_eq_zero.1 (h5.trans ?_)
    rw [congrArg Prod.fst h7, congrArg Prod.snd h7]
    rfl
  obtain ⟨s, hs, hall⟩ := Metric.eventually_nhds_iff_ball.1
    (e1.and (e2.and (e3.and ((eventually_mem_set.2 ht).and (eventually_mem_set.2 ht')))))
  have hall' := fun q hq => hall q (ball_subset_ball (min_le_left s r) hq)
  refine ⟨min s r, lt_min hs h.pos, min_le_right _ _, K + 1, by positivity, fun q hq => ?_,
    fun p hp q hq => ?_, fun p hp q hq =>
      hinj p (hall' p hp).2.2.2.2 q (hall' q hq).2.2.2.2⟩
  · obtain ⟨h3, h4, h5, -⟩ := hall' q hq
    refine ⟨h3, h4, fun u => ?_⟩
    rw [← hS0, ← sub_apply]
    exact (ContinuousLinearMap.le_of_opNorm_le _ h5.le u).trans_eq (by ring)
  · have h3 := hK.norm_sub_le (hall' p hp).2.2.2.1 (hall' q hq).2.2.2.1
    exact h3.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end IsDiscFamily

end EmbeddedContact
