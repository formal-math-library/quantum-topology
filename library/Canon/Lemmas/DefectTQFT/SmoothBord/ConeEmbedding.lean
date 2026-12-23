/-
Euclidean space as the open cone in a complex.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Cone
import Canon.Lemmas.DefectTQFT.Bord.Rays
import Canon.Lemmas.DefectTQFT.Bord.SupportPoints
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Open cones

If the link of a vertex is a sphere, then Euclidean space is an open neighbourhood of the vertex,
the half lines from the origin going to the rays from the vertex.

## Main result

* `DefectTQFT.StratifiedComplex.exists_coneEmbedding`
-/

open Set Filter Topology OrientedStratified

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c m : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c} {v : ℕ}

section Cone

variable (hv : v ∈ P.vertices) (φ : UnitSphere m ≃ₜ (P.link v).Space) {ε : ℝ} (h0 : 0 < ε)
  (h1 : ε ≤ 1)

open scoped Classical in
/-- The coordinates of the point of the link in the direction of `y`, times the norm of `y`. -/
def coneCoord (k : ℕ) (y : Euc (m + 1)) : ℝ :=
  if h : y = 0 then 0 else ‖y‖ * (φ (direction y h)).1 k

theorem coneCoord_mem (k : ℕ) (y : Euc (m + 1)) : coneCoord φ k y ∈ Icc 0 ‖y‖ := by
  rw [coneCoord]
  split_ifs with h
  · simp [h]
  · exact ⟨mul_nonneg (norm_nonneg y) ((φ _).2.1 k),
      mul_le_of_le_one_right (norm_nonneg y) (IsConeAt.apex_weight_le_one _)⟩

theorem continuous_coneCoord (k : ℕ) : Continuous (coneCoord φ k) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  rcases eq_or_ne y 0 with rfl | hy
  · rw [ContinuousAt, show coneCoord φ k 0 = 0 from dif_pos rfl]
    exact squeeze_zero (fun y => (coneCoord_mem φ k y).1) (fun y => (coneCoord_mem φ k y).2)
      (by simpa using (continuous_norm (E := Euc (m + 1))).tendsto 0)
  · refine ContinuousOn.continuousAt (s := {0}ᶜ) ?_ (isOpen_compl_singleton.mem_nhds hy)
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 (z : ({0}ᶜ : Set (Euc (m + 1)))) :
        coneCoord φ k z = ‖(z : Euc (m + 1))‖ * (φ (direction z.1 z.2)).1 k := dif_neg z.2
    have h2 : Continuous fun z : ({0}ᶜ : Set (Euc (m + 1))) => direction z.1 z.2 :=
      (Continuous.smul (continuous_subtype_val.norm.inv₀ fun z => norm_ne_zero_iff.2 z.2)
        continuous_subtype_val).subtype_mk _
    rw [show domRestrict {0}ᶜ (coneCoord φ k) = _ from funext h1]
    exact continuous_subtype_val.norm.mul
      ((continuous_apply k).comp (continuous_subtype_val.comp (φ.continuous.comp h2)))

include hv h0 h1 in
/-- The closed ball as a cone around the vertex. -/
theorem exists_ballEmbedding : ∃ F : Metric.closedBall (0 : Euc (m + 1)) 1 → P.Space,
    IsClosedEmbedding F ∧ (∀ y, y.1 = 0 → (F y).1 = Pi.single v 1) ∧
      ∀ y (h : y.1 ≠ 0), (F y).1 = ray v (ε * ‖y.1‖) (φ (direction y.1 h)).1 := by
  let B := Metric.closedBall (0 : Euc (m + 1)) 1
  have hr (y : B) : ε * ‖y.1‖ ≤ 1 :=
    mul_le_one₀ h1 (norm_nonneg _) (mem_closedBall_zero_iff.1 y.2)
  classical
  let F (y : B) : P.Space := if h : y.1 = 0 then ⟨_, single_mem_points hv⟩
    else ⟨_, ray_mem_points (φ (direction y.1 h)) (by positivity) (hr y)⟩
  have hF0 (y : B) (h : y.1 = 0) : (F y).1 = Pi.single v 1 :=
    congrArg Subtype.val (dif_pos h)
  have hF (y : B) (h : y.1 ≠ 0) :
      (F y).1 = ray v (ε * ‖y.1‖) (φ (direction y.1 h)).1 := congrArg Subtype.val (dif_neg h)
  have hFv (y : B) : (F y).1 v = 1 - ε * ‖y.1‖ := by
    by_cases h : y.1 = 0
    · simp [hF0 y h, h]
    · rw [hF y h, ray_self (apply_eq_zero_of_link _)]
  refine ⟨F, Continuous.isClosedEmbedding ?_ fun y z hyz => ?_, hF0, hF⟩
  · refine (continuous_pi fun k => ?_).subtype_mk fun y => (F y).2
    have h2 (y : B) : (F y).1 k = (1 - ε * ‖y.1‖) * (Pi.single v 1 : ℕ → ℝ) k +
        ε * coneCoord φ k y.1 := by
      by_cases h : y.1 = 0
      · simp [hF0 y h, coneCoord, h]
      · simp [hF y h, coneCoord, h, ray, mul_assoc]
    simp only [h2]
    exact ((continuous_const.sub (continuous_const.mul continuous_subtype_val.norm)).mul
      continuous_const).add
        (continuous_const.mul ((continuous_coneCoord φ k).comp continuous_subtype_val))
  · have hn : ‖y.1‖ = ‖z.1‖ := by
      have := hFv y
      rw [hyz, hFv z, sub_right_inj] at this
      exact (mul_left_cancel₀ h0.ne' this).symm
    by_cases hy : y.1 = 0
    · rw [hy, norm_zero, eq_comm, norm_eq_zero] at hn
      exact Subtype.ext (hy.trans hn.symm)
    · have hz : z.1 ≠ 0 := norm_ne_zero_iff.1 (hn ▸ norm_ne_zero_iff.2 hy)
      have h2 := (hF y hy).symm.trans ((congrArg Subtype.val hyz).trans (hF z hz))
      have h3 := congrArg Subtype.val (φ.injective (eq_of_ray_eq
        (mul_ne_zero h0.ne' (norm_ne_zero_iff.2 hy)) h2).2)
      simp only [direction, hn] at h3
      exact Subtype.ext (smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.2 hz)) h3)

end Cone

/-- If the link of a vertex is a sphere, then Euclidean space is a small neighbourhood of the
vertex, the half lines from the origin being the rays from the vertex. -/
theorem exists_coneEmbedding (hv : v ∈ P.vertices) (φ : UnitSphere m ≃ₜ (P.link v).Space) {δ : ℝ}
    (hδ : 0 < δ) : ∃ (ρ : ℝ → ℝ) (f : Euc (m + 1) → P.Space), (∀ t, 0 < deriv ρ t) ∧
      (∀ t, ρ t ∈ Ioo 0 1) ∧ IsOpenEmbedding f ∧ (∀ z, 1 - δ < (f z).1 v) ∧
      (f 0).1 = Pi.single v 1 ∧
      ∀ z (h : z ≠ 0), (f z).1 = ray v (ρ (Real.log ‖z‖)) (φ (direction z h)).1 := by
  let ε := min 1 δ
  have h0 : 0 < ε := lt_min one_pos hδ
  have h1 : ε ≤ 1 := min_le_left _ _
  obtain ⟨F, hF, hF0, hFr⟩ := exists_ballEmbedding hv φ h0 h1
  let b (z : Euc (m + 1)) : Metric.closedBall (0 : Euc (m + 1)) 1 :=
    ⟨Homeomorph.unitBall z, Metric.ball_subset_closedBall (Homeomorph.unitBall z).2⟩
  have hbz (z) : (b z).1 = (√(1 + ‖z‖ ^ 2))⁻¹ • z := Homeomorph.unitBall_apply_coe z
  have hpos (z : Euc (m + 1)) : 0 < (√(1 + ‖z‖ ^ 2))⁻¹ := by positivity
  have hb (z) : ‖(b z).1‖ = Real.sin (Real.arctan ‖z‖) := by
    rw [hbz, norm_smul, Real.norm_of_nonneg (hpos z).le, Real.sin_arctan, div_eq_inv_mul]
  have hb1 (z) : ‖(b z).1‖ < 1 := mem_ball_zero_iff.1 (Homeomorph.unitBall z).2
  have hFv (y) : (F y).1 v = 1 - ε * ‖y.1‖ := by
    by_cases h : y.1 = 0
    · simp [hF0 y h, h]
    · rw [hFr y h, ray_self (apply_eq_zero_of_link _)]
  have hlt (z) : 1 - ε < (F (b z)).1 v := by
    rw [hFv, sub_lt_sub_iff_left]
    exact mul_lt_of_lt_one_right h0 (hb1 z)
  refine ⟨fun t => ε * Real.sin (Real.arctan (Real.exp t)), F ∘ b, fun t => ?_, fun t => ?_,
    ⟨hF.isEmbedding.comp ((IsEmbedding.inclusion Metric.ball_subset_closedBall).comp
      Homeomorph.unitBall.isEmbedding), ?_⟩,
    fun z => (sub_le_sub_left (min_le_right _ _) 1).trans_lt (hlt z), hF0 _ (by simp [hbz]),
    fun z h => ?_⟩
  · have h2 := (((Real.hasDerivAt_exp t).arctan).sin).const_mul ε
    rw [h2.deriv]
    have := Real.cos_arctan_pos (Real.exp t)
    positivity
  · have h2 : Real.sin (Real.arctan (Real.exp t)) ∈ Ioo 0 1 := by
      rw [Real.sin_arctan]
      refine ⟨by positivity, (div_lt_one (by positivity)).2 (Real.lt_sqrt_of_sq_lt (by linarith))⟩
    exact ⟨mul_pos h0 h2.1, mul_lt_one_of_nonneg_of_lt_one_right h1 h2.1.le h2.2⟩
  · convert isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val :
      Continuous fun w : P.Space => w.1 v) using 1
    refine subset_antisymm (range_subset_iff.2 hlt) fun w (hw : 1 - ε < w.1 v) => ?_
    by_cases hw1 : w.1 = Pi.single v 1
    · exact ⟨0, Subtype.ext ((hF0 _ (by simp [hbz])).trans hw1.symm)⟩
    obtain ⟨x, r, hr0, hr1, hr, hx⟩ := exists_eq_ray w (by linarith) hw1
    have hy0 : 0 < r / ε := div_pos hr0 h0
    have hyn : ‖(r / ε) • (φ.symm x : Euc (m + 1))‖ = r / ε := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 (φ.symm x).2, mul_one, Real.norm_of_nonneg hy0.le]
    have hy : (r / ε) • (φ.symm x : Euc (m + 1)) ∈ Metric.ball (0 : Euc (m + 1)) 1 := by
      rw [mem_ball_zero_iff, hyn, div_lt_one h0]
      linarith
    refine ⟨Homeomorph.unitBall.symm ⟨_, hy⟩, Subtype.ext ?_⟩
    have hbx : (b (Homeomorph.unitBall.symm ⟨_, hy⟩)).1 = (r / ε) • (φ.symm x : Euc (m + 1)) :=
      congrArg Subtype.val (Homeomorph.unitBall.apply_symm_apply ⟨_, hy⟩)
    have hx0 : (b (Homeomorph.unitBall.symm ⟨_, hy⟩)).1 ≠ 0 := by
      rw [← norm_ne_zero_iff, hbx, hyn]
      exact hy0.ne'
    have hd : direction _ hx0 = φ.symm x := Subtype.ext (by
      simp only [direction, hbx, hyn, smul_smul, inv_mul_cancel₀ hy0.ne', one_smul])
    rw [Function.comp_apply, hFr _ hx0, hd, hbx, hyn, mul_div_cancel₀ _ h0.ne', hx,
      φ.apply_symm_apply]
  · have hbz0 : (b z).1 ≠ 0 := by
      rw [hbz]
      exact smul_ne_zero (hpos z).ne' h
    have hd : direction _ hbz0 = direction z h := Subtype.ext (by
      simp only [direction, hbz, norm_smul, Real.norm_of_nonneg (hpos z).le, mul_inv, smul_smul]
      rw [mul_right_comm, inv_mul_cancel₀ (hpos z).ne', one_mul])
    simp only [Function.comp_apply, hFr _ hbz0, hb, hd, Real.exp_log (norm_pos_iff.2 h)]

end DefectTQFT.StratifiedComplex
