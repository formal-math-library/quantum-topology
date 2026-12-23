/-
A function is made quadratic near a nondegenerate critical point of its restriction to a
submanifold.
-/
import Canon.Lemmas.Bordism.Torus.GraphChart
import Canon.Lemmas.Bordism.Torus.SymmetricFormSigns
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.QuadraticForm.Real

/-!
# Quadratic normal form at a nondegenerate critical point

Let `f` be a smooth function on a finite-dimensional real normed space whose restriction to the
set `M` has, in a graph chart at `p`, a nondegenerate critical point at the origin.  Without the
Morse lemma: in a small ball round `p` the function is replaced, with a cut-off, by a constant
plus half of its second derivative in the coordinates of the chart.  The remainder is of second
order, so for a small enough ball no critical point appears, and a linear change of the
coordinates makes the quadratic part a sum of signed squares.

## Main results

* `HigherBord.exists_equiv_apply_eq_sum`: a nondegenerate symmetric form in Euclidean space is a
  sum of signed squares in suitable coordinates.
* `HigherBord.GraphChart.exists_normalForm`: the modification of the function.
-/

open Set Filter Metric Function
open scoped ContDiff Topology

noncomputable section

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {M : Set E} {p : E}

/-- A graph chart in new linear coordinates, on a ball which they map into the old one. -/
def GraphChart.changeCoords (C : GraphChart n M p)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r)
    (hrA : A '' ball 0 r ⊆ ball 0 C.radius) : GraphChart n M p where
  proj := (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp C.proj
  param u := C.param (A u)
  radius := r
  nhd := C.nhd ∩ (fun x => A.symm (C.proj (x - p))) ⁻¹' ball 0 r
  radius_pos := hr
  isOpen_nhd := C.isOpen_nhd.inter (isOpen_ball.preimage (by fun_prop))
  contDiff_param := C.contDiff_param.comp A.contDiff
  param_zero := by simp [C.param_zero]
  proj_param u := by simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, C.proj_param,
    ContinuousLinearEquiv.coe_coe, A.symm_apply_apply]
  inter_nhd := by
    ext x
    constructor
    · rintro ⟨hxM, hxC, hxr⟩
      exact ⟨A.symm (C.proj (x - p)), hxr, by simpa using (C.param_proj hxM hxC).2⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨h₁, h₂⟩ := C.param_mem (hrA (mem_image_of_mem _ hu))
      refine ⟨h₁, h₂, ?_⟩
      show A.symm (C.proj (C.param (A u) - p)) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r
      rwa [C.proj_param, A.symm_apply_apply]

variable [FiniteDimensional ℝ E]

/-- **Quadratic normal form.**  A smooth function `f` with a nondegenerate critical point at the
origin of a graph chart of `M` at `p` can be changed inside a given neighbourhood `N` of `p`, by
less than a given `ε`, so that in some chart at `p` it is a constant, outside a given finite set,
plus a sum of signed squares, and so that no other critical point on `M` appears where it is
changed. -/
theorem GraphChart.exists_normalForm (C : GraphChart n M p) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (h₁ : fderiv ℝ (f ∘ C.param) 0 = 0)
    (h₂ : Injective (fderiv ℝ (fderiv ℝ (f ∘ C.param)) 0)) {N : Set E} (hN : IsOpen N)
    (hpN : p ∈ N) {F : Set ℝ} (hF : F.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f' : E → ℝ) (Z : Set E), ContDiff ℝ ∞ f' ∧ IsClosed Z ∧ Z ⊆ N ∧
      (∀ x ∉ Z, f' x = f x) ∧ (∀ x, |f' x - f x| ≤ ε) ∧ f' p ∉ F ∧
      (∀ x ∈ M ∩ Z, x ≠ p → ∃ v ∈ tangentSpace M x, fderiv ℝ f' x v ≠ 0) ∧
      ∃ (C' : GraphChart n M p) (w : Fin n → ℝ), (∀ i, w i = 1 ∨ w i = -1) ∧
        ∀ u ∈ ball 0 C'.radius, f' (C'.param u) = f' p + ∑ i, w i * u i ^ 2 := by
  have hgsm : ContDiff ℝ ∞ (f ∘ C.param) := hf.comp C.contDiff_param
  set g := f ∘ C.param with hg
  set H := fderiv ℝ (fderiv ℝ g) 0 with hH
  have htop : ∀ k : ℕ, ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := fun k => mod_cast le_top
  have hs : ∀ a b, H a b = H b a :=
    (hgsm.contDiffAt.isSymmSndFDerivAt (by simpa using htop 2)).eq
  obtain ⟨A, w, hw, hA⟩ := exists_equiv_apply_eq_sum H hs h₂
  -- the quadratic part and its derivative
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun u => (1 / 2) * H u u
  have hq : ∀ u, HasFDerivAt q (H u) u := fun u => by
    have h := (H.hasFDerivAt_of_bilinear (hasFDerivAt_id u) (hasFDerivAt_id u)).const_mul
      (1 / 2 : ℝ)
    refine h.congr_fderiv ?_
    ext b
    simp [hs b u]
    ring
  have hqsm : ContDiff ℝ ∞ q :=
    contDiff_const.mul ((H.contDiff).clm_apply contDiff_id)
  -- constants
  obtain ⟨K, hK0, hK⟩ := H.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 h₂)
  obtain ⟨b₀, hbsm, hb01, hb1, hb0, C₁, hC₁⟩ : ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧
      (∀ y, b y ∈ Icc (0 : ℝ) 1) ∧ (∀ y, ‖y‖ ≤ 1 → b y = 1) ∧ (∀ y, 2 ≤ ‖y‖ → b y = 0) ∧
      ∃ C₁, ∀ y, ‖fderiv ℝ b y‖ ≤ C₁ := by
    let c : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
    exact ⟨c, c.contDiff, fun y => ⟨c.nonneg, c.le_one⟩,
      fun y hy => c.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy),
      fun y hy => c.zero_of_le_dist (by simpa using hy),
      (c.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
        (c.contDiff.continuous_fderiv (n := (⊤ : ℕ∞)) (by simp))⟩
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  let L : ℝ := ‖fderiv ℝ C.param 0‖ + 1
  have hL0 : 0 < L := by positivity
  let a : ℝ := ‖C.proj‖
  have ha0 : 0 ≤ a := norm_nonneg _
  let B : ℝ := 1 + 2 * a * C₁ * L + C₁ * L * L
  have hB0 : 0 < B := by positivity
  have hKpos : (0 : ℝ) < K := hK0
  obtain ⟨ε₀, hε₀, hε₀ε, hε₀K⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ ε / 2 ∧ ε₀ * B * K < 1 := by
    refine ⟨min (ε / 2) (1 / (2 * (B * K))), lt_min (by positivity) (by positivity),
      min_le_left _ _, ?_⟩
    calc min (ε / 2) (1 / (2 * (B * K))) * B * K ≤ 1 / (2 * (B * K)) * B * K := by
          gcongr; exact min_le_right _ _
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  -- a small ball in the chart
  have hev : ∀ᶠ u in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), u ∈ ball 0 C.radius ∧
      ‖fderiv ℝ g u - H u‖ ≤ ε₀ * ‖u‖ ∧ ‖fderiv ℝ C.param u‖ ≤ L := by
    have hd : HasFDerivAt (fderiv ℝ g) H 0 :=
      ((hgsm.fderiv_right (m := 1) (by exact_mod_cast htop 2)).differentiable one_ne_zero
        0).hasFDerivAt
    have h := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hd).def hε₀
    simp only [zero_add, h₁, sub_zero] at h
    have hσ : ∀ᶠ u in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), ‖fderiv ℝ C.param u‖ < L :=
      ((C.contDiff_param.continuous_fderiv (by simp)).norm.tendsto 0).eventually_lt_const
        (lt_add_one _)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self C.radius_pos), h, hσ] with u hu₁ hu₂ hu₃
    exact ⟨hu₁, hu₂, hu₃.le⟩
  obtain ⟨η, hη, hηball⟩ := eventually_nhds_iff_ball.1 hev
  have hR : ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin n)) η, |g u - g 0 - q u| ≤ ε₀ * ‖u‖ * ‖u‖ := by
    intro u hu
    have hsub : closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖u‖ ⊆ ball 0 η :=
      closedBall_subset_ball (mem_ball_zero_iff.1 hu)
    have h := (convex_closedBall (0 : EuclideanSpace ℝ (Fin n))
      ‖u‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun v => g v - q v) (f' := fun v => fderiv ℝ g v - H v) (C := ε₀ * ‖u‖)
      (fun v _ => (((hgsm.differentiable (by simp)) v).hasFDerivAt.sub (hq v)).hasFDerivWithinAt)
      (fun v hv => (hηball v (hsub hv)).2.1.trans (by
        gcongr; exact mem_closedBall_zero_iff.1 hv))
      (mem_closedBall_self (norm_nonneg u)) (mem_closedBall_zero_iff.2 le_rfl)
    have hq0 : q 0 = 0 := by simp [q]
    simpa [hq0, sub_sub, add_comm, Real.norm_eq_abs] using h
  have hσb : ∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin n)) η, ‖C.param u - p‖ ≤ L * ‖u‖ := by
    intro u hu
    have h := (convex_ball (0 : EuclideanSpace ℝ (Fin n)) η).norm_image_sub_le_of_norm_fderiv_le
      (f := C.param) (fun v _ => C.contDiff_param.differentiable (by simp) v)
      (fun v hv => (hηball v hv).2.2) (mem_ball_self hη) hu
    simpa [C.param_zero] using h
  -- the radius
  let D : E → ℝ := fun x => f p + q (C.proj (x - p)) - f x
  have hDsm : ContDiff ℝ ∞ D :=
    (contDiff_const.add (hqsm.comp (C.proj.contDiff.comp (contDiff_id.sub contDiff_const)))).sub hf
  have hDp : D p = 0 := by simp [D, q]
  have hev' : ∀ᶠ x in 𝓝 p, |D x| < ε / 2 ∧ x ∈ C.nhd ∩ N ∧
      C.proj (x - p) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) η := by
    refine Eventually.and ?_ (Eventually.and ((C.isOpen_nhd.inter hN).mem_nhds ⟨C.mem_nhd, hpN⟩) ?_)
    · exact (hDsm.continuous.abs.tendsto p).eventually_lt_const (by simp [hDp]; linarith)
    · exact (isOpen_ball.preimage (by fun_prop : Continuous fun x => C.proj (x - p))).mem_nhds
        (by simp [hη])
  obtain ⟨ρ₀, hρ₀, hρball⟩ := eventually_nhds_iff_ball.1 hev'
  obtain ⟨ρ, hρ, hρρ₀, hρ1⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 2 * ρ < ρ₀ ∧ ρ ≤ 1 :=
    ⟨min (ρ₀ / 3) 1, lt_min (by positivity) one_pos, by
      linarith [min_le_left (ρ₀ / 3) 1], min_le_right _ _⟩
  have hZ : closedBall p (2 * ρ) ⊆ ball p ρ₀ := closedBall_subset_ball hρρ₀
  -- the new critical value
  obtain ⟨δ, ⟨hδ0, hδ⟩, hδF⟩ : ∃ δ ∈ Ioo (0 : ℝ) (ε₀ * (ρ * ρ)), f p + δ ∉ F := by
    by_contra hcon
    push Not at hcon
    exact ((Ioo_infinite (by positivity : (0 : ℝ) < ε₀ * (ρ * ρ))).image
      (add_right_injective (f p)).injOn) (hF.subset (image_subset_iff.2 fun δ hδ => hcon δ hδ))
  have hδε : δ ≤ ε / 2 := by
    refine hδ.le.trans (le_trans ?_ hε₀ε)
    exact mul_le_of_le_one_right hε₀.le (mul_le_one₀ hρ1 hρ.le hρ1)
  -- the function
  let β : E → ℝ := fun x => b₀ (ρ⁻¹ • (x - p))
  have hβsm : ContDiff ℝ ∞ β := hbsm.comp ((contDiff_id.sub contDiff_const).const_smul ρ⁻¹)
  have hnorm : ∀ x : E, ‖ρ⁻¹ • (x - p)‖ = ρ⁻¹ * ‖x - p‖ := fun x => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]
  have hβ0 : ∀ x ∉ closedBall p (2 * ρ), β x = 0 := by
    intro x hx
    refine hb0 _ ?_
    rw [hnorm, le_inv_mul_iff₀ hρ]
    have h := not_le.1 fun h => hx (mem_closedBall.2 h)
    rw [dist_eq_norm] at h
    linarith
  have hβ1 : ∀ x ∈ closedBall p ρ, β x = 1 := by
    intro x hx
    refine hb1 _ ?_
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [hnorm, inv_mul_le_iff₀ hρ]
    simpa using hx
  refine ⟨fun x => f x + β x * (δ + D x), closedBall p (2 * ρ),
    hf.add (hβsm.mul (contDiff_const.add hDsm)), isClosed_closedBall,
    fun x hx => (hρball x (hZ hx)).2.1.2, fun x hx => by simp [hβ0 x hx], fun x => ?_, ?_, ?_, ?_⟩
  · rw [add_sub_cancel_left, abs_mul]
    by_cases hx : x ∈ closedBall p (2 * ρ)
    · calc |β x| * |δ + D x| ≤ 1 * (δ + ε / 2) := by
            gcongr
            · exact (abs_of_nonneg (hb01 _).1).trans_le (hb01 _).2
            · refine (abs_add_le _ _).trans ?_
              rw [abs_of_pos hδ0]
              exact add_le_add le_rfl (hρball x (hZ hx)).1.le
        _ ≤ ε := by linarith
    · simp [hβ0 x hx, hε.le]
  · simpa [hβ1 p (mem_closedBall_self hρ.le), hDp] using hδF
  · -- no new critical point
    rintro x ⟨hxM, hxZ⟩ hxp
    obtain ⟨-, ⟨hxC, -⟩, hxη⟩ := hρball x (hZ hxZ)
    obtain ⟨hur, hux⟩ := C.param_proj hxM hxC
    rw [mem_closedBall, dist_eq_norm] at hxZ
    set u := C.proj (x - p) with hu
    have hua : ‖u‖ ≤ 2 * a * ρ := by
      calc ‖u‖ ≤ a * ‖x - p‖ := C.proj.le_opNorm _
        _ ≤ a * (2 * ρ) := by gcongr
        _ = 2 * a * ρ := by ring
    have hu0 : u ≠ 0 := fun h0 => hxp (by rw [← hux, h0, C.param_zero])
    rw [← hux] at hxp hxZ ⊢
    refine (C.exists_tangent_fderiv_ne_zero_iff
      ((hf.add (hβsm.mul (contDiff_const.add hDsm))).differentiable (by simp)) hur).2 ?_
    -- the derivative in the chart
    have hσd : HasFDerivAt C.param (fderiv ℝ C.param u) u :=
      (C.contDiff_param.differentiable (by simp) u).hasFDerivAt
    let y : E := ρ⁻¹ • (C.param u - p)
    have hβd : HasFDerivAt (fun v => β (C.param v))
        ((fderiv ℝ b₀ y).comp (ρ⁻¹ • fderiv ℝ C.param u)) u :=
      (hbsm.differentiable (by simp) y).hasFDerivAt.comp u ((hσd.sub_const p).const_smul ρ⁻¹)
    have hgd : HasFDerivAt g (fderiv ℝ g u) u :=
      (hgsm.differentiable (by simp) u).hasFDerivAt
    let R : ℝ := δ + (g 0 + q u - g u)
    have hRd : HasFDerivAt (fun v => δ + (g 0 + q v - g v)) (H u - fderiv ℝ g u) u :=
      (((hq u).const_add (g 0)).sub hgd).const_add δ
    have hG := hgd.add (hβd.mul hRd)
    have hfun : (fun x => f x + β x * (δ + D x)) ∘ C.param =
        fun v => g v + β (C.param v) * (δ + (g 0 + q v - g v)) := by
      funext v
      simp only [g, D, Function.comp_apply, C.proj_param, C.param_zero]
    rw [hfun]
    intro h
    have hzero := hG.fderiv.symm.trans h
    clear h hfun
    -- estimates
    have hHu : H u = (1 - β (C.param u)) • (H u - fderiv ℝ g u) -
        R • (fderiv ℝ b₀ y).comp (ρ⁻¹ • fderiv ℝ C.param u) := by
      refine ContinuousLinearMap.ext fun v => ?_
      have h := congrArg (fun T => T v) hzero
      simp only [add_apply, smul_apply, sub_apply, zero_apply, smul_eq_mul] at h ⊢
      show H u v = (1 - β (C.param u)) * (H u v - fderiv ℝ g u v) -
        (δ + (g 0 + q u - g u)) * _
      linear_combination h
    have hd₁ : ‖fderiv ℝ g u - H u‖ ≤ ε₀ * ‖u‖ := (hηball u hxη).2.1
    have hterm : |R| * ‖(fderiv ℝ b₀ y).comp (ρ⁻¹ • fderiv ℝ C.param u)‖ ≤
        ε₀ * ‖u‖ * (2 * a * C₁ * L + C₁ * L * L) := by
      by_cases hy : ‖y‖ < 1
      · have h1 : b₀ =ᶠ[𝓝 y] fun _ => 1 := eventually_of_mem
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy))
          fun z hz => hb1 z (mem_ball_zero_iff.1 hz).le
        rw [h1.fderiv_eq, fderiv_fun_const]
        simp
        positivity
      · have hρu : ρ ≤ L * ‖u‖ := by
          have h := not_lt.1 hy
          rw [hnorm, le_inv_mul_iff₀ hρ, mul_one] at h
          exact h.trans (hσb u hxη)
        have hR' : |R| ≤ ε₀ * (ρ * ρ) + ε₀ * ‖u‖ * ‖u‖ := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_of_pos hδ0]; exact hδ.le
          · rw [show g 0 + q u - g u = -(g u - g 0 - q u) by ring, abs_neg]
            exact hR u hxη
        have hop : ‖(fderiv ℝ b₀ y).comp (ρ⁻¹ • fderiv ℝ C.param u)‖ ≤
            C₁ * (ρ⁻¹ * L) := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]
          gcongr
          · exact hC₁ y
          · exact (hηball u hxη).2.2
        calc _ ≤ (ε₀ * (ρ * ρ) + ε₀ * ‖u‖ * ‖u‖) * (C₁ * (ρ⁻¹ * L)) :=
              mul_le_mul hR' hop (norm_nonneg _) (by positivity)
          _ ≤ (ε₀ * (ρ * (L * ‖u‖)) + ε₀ * ‖u‖ * (2 * a * ρ)) * (C₁ * (ρ⁻¹ * L)) := by gcongr
          _ = _ := by field_simp; ring
    have hsmall : ‖H u‖ ≤ ε₀ * B * ‖u‖ := by
      rw [hHu]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_sub_rev]
      have h1 : |1 - β (C.param u)| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.2 (hb01 _).2)]
        exact sub_le_self _ (hb01 _).1
      calc _ ≤ 1 * (ε₀ * ‖u‖) + ε₀ * ‖u‖ * (2 * a * C₁ * L + C₁ * L * L) := by gcongr
        _ = _ := by ring
    have hbig : ‖u‖ ≤ K * ‖H u‖ := by simpa using hK.le_mul_dist u 0
    have hupos : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have : ‖u‖ < ‖u‖ :=
      calc ‖u‖ ≤ K * (ε₀ * B * ‖u‖) := hbig.trans (by gcongr)
        _ = (ε₀ * B * K) * ‖u‖ := by ring
        _ < 1 * ‖u‖ := by gcongr
        _ = ‖u‖ := one_mul _
    exact lt_irrefl _ this
  · -- the chart
    have hA0 : ∀ᶠ u in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
        A u ∈ ball 0 C.radius ∧ C.param (A u) ∈ closedBall p ρ := by
      refine Eventually.and ((isOpen_ball.preimage A.continuous).mem_nhds
        (by simp [C.radius_pos] : (0 : EuclideanSpace ℝ (Fin n)) ∈ A ⁻¹' ball 0 C.radius)) ?_
      exact ((C.contDiff_param.continuous.comp A.continuous).tendsto' 0 p
        (by simp [C.param_zero])).eventually_mem (closedBall_mem_nhds p hρ)
    obtain ⟨r, hr, hrball⟩ := eventually_nhds_iff_ball.1 hA0
    refine ⟨C.changeCoords A r hr (image_subset_iff.2 fun u hu => (hrball u hu).1), w, hw,
      fun u hu => ?_⟩
    show f (C.param (A u)) + β (C.param (A u)) * (δ + D (C.param (A u))) =
      f p + β p * (δ + D p) + ∑ i, w i * u i ^ 2
    rw [hβ1 _ (hrball u hu).2, hβ1 p (mem_closedBall_self hρ.le), hDp, ← hA u]
    simp only [D, C.proj_param, q]
    ring

end HigherBord
