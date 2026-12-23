/-
Isometries off a plane of codimension two.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.ExtendFrom

/-!
# Isometries extend over a plane of codimension two

A continuous map between open parts of two vector spaces with smooth metrics which is a smooth
isometry off a plane of codimension two is smooth. The metrics bound its derivative, and Koszul's
formula gives its second derivative as a smooth function of the point, the value and the
derivative. A segment can be moved off the plane, so that a map whose derivative off the plane is
bounded has limits at the plane; applied to the derivative this shows that the map is differentiable
on the plane as well, and Koszul's formula there gives the higher derivatives.

## Main results

* `CodimensionTwo.hasFDerivAt`: a continuous map is differentiable where its derivative off the
  plane has a limit.
* `CodimensionTwo.fderiv_fderiv_eq`: the second derivative of an isometry.
* `contDiffOn_of_isometry_off_plane`: isometries extend.
-/

open Set Filter Metric Function Module
open scoped Topology ContDiff

noncomputable section

namespace CodimensionTwo

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {l : E →L[ℝ] ℂ} {f : E → G} {s : Set E} {x₀ : E} {C : ℝ}

/-- The complement of a plane of codimension two is dense. -/
theorem dense_ne (hl : Surjective l) : Dense {x | l x ≠ 0} := by
  have h : interior {x | l x = 0} = ∅ := by
    refine not_nonempty_iff_eq_empty.1 fun h => ?_
    obtain ⟨w, hw⟩ := hl 1
    have h1 := Submodule.eq_top_of_nonempty_interior' (LinearMap.ker (l : E →ₗ[ℝ] ℂ)) h
    exact one_ne_zero (hw.symm.trans (show w ∈ LinearMap.ker (l : E →ₗ[ℝ] ℂ) from
      h1 ▸ Submodule.mem_top))
  exact interior_eq_empty_iff_dense_compl.1 h

/-- A map whose derivative off a plane of codimension two is bounded is Lipschitz off the plane,
since almost every segment avoids it. -/
theorem norm_sub_le (hl : Surjective l) (hs : Convex ℝ s) (hso : IsOpen s)
    (hd : ∀ x ∈ s, l x ≠ 0 → DifferentiableAt ℝ f x)
    (hC : ∀ x ∈ s, l x ≠ 0 → ‖fderiv ℝ f x‖ ≤ C) {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (hlx : l x ≠ 0) (hly : l y ≠ 0) : ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  obtain ⟨w, hw⟩ := hl (Complex.I * l x)
  set r := l y / l x
  have hx' : Tendsto (fun t : ℝ => x + t • w) (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous fun t : ℝ => x + t • w := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hne : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≠ r.im / r.re :=
    ((nhdsGT_le_nhdsNE 0).trans (nhdsNE_le_cofinite _)) (finite_singleton _).compl_mem_cofinite
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖f y - f (x + t • w)‖ ≤ C * ‖y - (x + t • w)‖ := by
    filter_upwards [hne, hx' (hso.mem_nhds hx)] with t ht hts
    have hseg : ∀ z ∈ segment ℝ (x + t • w) y, l z ≠ 0 := by
      rintro z ⟨a, b, ha, hb, hab, rfl⟩ h0
      have h1 : (a * (1 + t * Complex.I) + b * r) * l x = 0 := by
        rw [← h0]
        simp only [map_add, map_smul, hw, Complex.real_smul, r]
        field_simp
      have h2 := (mul_eq_zero.1 h1).resolve_right hlx
      have hre := congrArg Complex.re h2
      have him := congrArg Complex.im h2
      simp at hre him
      have hb0 : b ≠ 0 := by
        rintro rfl
        simp at hre hab
        simp [hre] at hab
      have hr0 : r.re ≠ 0 := by
        intro h
        have ha0 : a = 0 := by simpa [h] using hre
        have h3 : r.im = 0 := by simpa [ha0, hb0] using him
        exact (div_ne_zero hly hlx) (Complex.ext h h3)
      refine ht ((eq_div_iff hr0).2 (mul_left_cancel₀ hb0 ?_))
      linear_combination him * (-1) + hre * t
    exact (convex_segment _ _).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => hd z (hs.segment_subset hts hy hz) (hseg z hz))
      (fun z hz => hC z (hs.segment_subset hts hy hz) (hseg z hz))
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  refine le_of_tendsto_of_tendsto ?_ ?_ hle
  · exact ((hd x hx hlx).continuousAt.tendsto.comp hx').const_sub _ |>.norm
  · exact ((hx'.const_sub y).norm).const_mul C

/-- A map whose derivative off a plane of codimension two is bounded is Lipschitz off the plane. -/
theorem lipschitzOnWith (hl : Surjective l) (hs : Convex ℝ s) (hso : IsOpen s)
    (hd : ∀ x ∈ s, l x ≠ 0 → DifferentiableAt ℝ f x)
    (hC : ∀ x ∈ s, l x ≠ 0 → ‖fderiv ℝ f x‖ ≤ C) :
    LipschitzOnWith C.toNNReal f (s ∩ {x | l x ≠ 0}) :=
  .of_dist_le_mul fun x hx y hy => by
    rw [dist_eq_norm, dist_eq_norm]
    exact (norm_sub_le hl hs hso hd hC hy.1 hx.1 hy.2 hx.2).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))

/-- A map whose derivative off a plane of codimension two is bounded has limits at the plane. -/
theorem exists_tendsto [FiniteDimensional ℝ G] (hl : Surjective l) {r : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ ball x₀ r, l x ≠ 0 → DifferentiableAt ℝ f x)
    (hC : ∀ x ∈ ball x₀ r, l x ≠ 0 → ‖fderiv ℝ f x‖ ≤ C) :
    ∃ a, Tendsto f (𝓝[{x | l x ≠ 0}] x₀) (𝓝 a) := by
  obtain ⟨g, hg, he⟩ :=
    (lipschitzOnWith hl (convex_ball _ _) isOpen_ball hd hC).extend_finite_dimension
  refine ⟨g x₀, ((hg.continuous.tendsto x₀).mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds x₀ hr)] with x hx
  exact (he hx.symm).symm

/-- A continuous map is differentiable at a point of a plane of codimension two if its derivative
off the plane has a limit there. -/
theorem hasFDerivAt (hl : Surjective l) {U : Set E} (hU : U ∈ 𝓝 x₀) (hc : ContinuousOn f U)
    (hd : ∀ x ∈ U, l x ≠ 0 → DifferentiableAt ℝ f x) {f' : E →L[ℝ] G}
    (h : Tendsto (fderiv ℝ f) (𝓝[{x | l x ≠ 0}] x₀) (𝓝 f')) : HasFDerivAt f f' x₀ := by
  refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  have h1 := eventually_nhdsWithin_iff.1 (h.eventually (closedBall_mem_nhds f' hε))
  obtain ⟨r, hr, h2⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hU h1)
  have hb := ball_subset_closedBall.trans h2
  have hd' : ∀ x ∈ ball x₀ r, l x ≠ 0 →
      HasFDerivAt (fun x => f x - f' x) (fderiv ℝ f x - f') x := fun x hx hlx =>
    (hd x (hb hx).1 hlx).hasFDerivAt.sub f'.hasFDerivAt
  have hL : LipschitzOnWith ε.toNNReal (fun x => f x - f' x) (ball x₀ r ∩ {x | l x ≠ 0}) :=
    lipschitzOnWith hl (convex_ball _ _) isOpen_ball
      (fun x hx hlx => (hd' x hx hlx).differentiableAt) fun x hx hlx => by
        rw [(hd' x hx hlx).fderiv]
        exact mem_closedBall_iff_norm.1 ((hb hx).2 hlx)
  have hsub := (dense_ne hl).open_subset_closure_inter (isOpen_ball (x := x₀) (ε := r))
  have hL' := hL.closure (((hc.mono fun x hx => (h2 hx).1).sub f'.continuous.continuousOn).mono
    (closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall))
  filter_upwards [ball_mem_nhds x₀ hr] with x hx
  have := hL'.dist_le_mul x (hsub hx) x₀ (hsub (mem_ball_self hr))
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hε.le] at this
  rwa [map_sub, show f x - f x₀ - (f' x - f' x₀) = f x - f' x - (f x₀ - f' x₀) by abel]

end

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {V : Set F} {x : E}
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {h : F → F →L[ℝ] F →L[ℝ] ℝ} {φ : E → F}

/-- The combination of the derivatives of a metric in Koszul's formula. -/
def koszul (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (u v : E) : E →L[ℝ] ℝ :=
  T u v + T v u - (T.flip u).flip v

theorem koszul_apply (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (u v w : E) :
    koszul T u v w = T u v w + T v u w - T w u v := rfl

variable [FiniteDimensional ℝ E]

variable (g h) in
/-- The second derivative of an isometry at a point where its value and its derivative are given. -/
def isometryHessian (p : E × F × (E →L[ℝ] F)) : E →L[ℝ] E →L[ℝ] F :=
  IsBilinearMap.toContinuousBilinearMap (𝕜 := ℝ) (f := fun u v =>
    p.2.2 ((g p.1).inverse ((1 / 2 : ℝ) • (koszul (fderiv ℝ g p.1) u v -
      (koszul (fderiv ℝ h p.2.1) (p.2.2 u) (p.2.2 v)).comp p.2.2)))) <| by
    constructor <;> intros <;> simp only [← map_add, ← map_smul] <;> congr 2 <;> ext w <;>
      simp [koszul_apply] <;> ring

/-- A positive form on a space of finite dimension is invertible. -/
theorem isInvertible_of_pos {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : ∀ u, u ≠ 0 → 0 < b u u) :
    b.IsInvertible := by
  have hd : finrank ℝ E = finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq (b : E →ₗ[ℝ] E →L[ℝ] ℝ)
    ((injective_iff_map_eq_zero _).2 fun u hu => ?_) hd).toContinuousLinearEquiv, rfl⟩
  by_contra h0
  exact (hb u h0).ne' (congrArg (fun c : E →L[ℝ] ℝ => c u) hu)

/-- The second derivative of an isometry is determined by its value and its derivative. -/
theorem fderiv_fderiv_eq [FiniteDimensional ℝ F] (hd : finrank ℝ E = finrank ℝ F)
    (hφ : ContDiffAt ℝ 2 φ x) (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h (φ x))
    (hp : ∀ u, u ≠ 0 → 0 < g x u u) (hs : ∀ u v, h (φ x) u v = h (φ x) v u)
    (hi : ∀ᶠ y in 𝓝 x, ∀ u v, h (φ y) (fderiv ℝ φ y u) (fderiv ℝ φ y v) = g y u v) :
    fderiv ℝ (fderiv ℝ φ) x = isometryHessian g h (x, φ x, fderiv ℝ φ x) := by
  have hL : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
    ((hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hsym := hφ.isSymmSndFDerivAt (by simp)
  set L := fderiv ℝ φ x
  set D := fderiv ℝ (fderiv ℝ φ) x
  have hD (u v w : E) : h (φ x) (D w u) (L v) + h (φ x) (L u) (D w v) =
      fderiv ℝ g x w u v - fderiv ℝ h (φ x) (L w) (L u) (L v) := by
    have h0 : HasFDerivAt (fun y => h (φ y)) (fderiv ℝ h (φ x) ∘L L) x :=
      HasFDerivAt.comp (g := h) (f := φ) x hh.hasFDerivAt
        (hφ.differentiableAt two_ne_zero).hasFDerivAt
    have h1 := (h0.clm_apply (hL.clm_apply (hasFDerivAt_const u x))).clm_apply
      (hL.clm_apply (hasFDerivAt_const v x))
    have h2 := (hg.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const v x)
    have h3 := congrArg (fun T : E →L[ℝ] ℝ => T w) (h1.unique (h2.congr_of_eventuallyEq
      (hi.mono fun y hy => hy u v)))
    simp at h3
    linarith
  have hinj : Injective (L : E →ₗ[ℝ] F) := (injective_iff_map_eq_zero _).2 fun u hu => by
    by_contra h0
    have h1 := hi.self_of_nhds u u
    rw [show fderiv ℝ φ x u = 0 from hu] at h1
    exact (hp u h0).ne (by simpa using h1)
  ext w u
  obtain ⟨e, he⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hinj (D w u)
  refine he.symm.trans (congrArg L ?_)
  rw [← (isInvertible_of_pos hp).inverse_apply_self e]
  congr 1
  ext v
  have h2 := hD u v w
  have h3 := hD w v u
  have h4 := hD w u v
  rw [hs (L u)] at h2
  rw [hs (L w), hsym.eq u w] at h3
  rw [hs (L w), hsym.eq v w, hsym.eq v u] at h4
  rw [← hi.self_of_nhds e v, show fderiv ℝ φ x e = D w u from he]
  simp [koszul_apply]
  linarith

theorem contDiffOn_isometryHessian (hU : IsOpen U) (hV : IsOpen V) (hg : ContDiffOn ℝ ∞ g U)
    (hh : ContDiffOn ℝ ∞ h V) (hp : ∀ x ∈ U, ∀ u, u ≠ 0 → 0 < g x u u) :
    ContDiffOn ℝ ∞ (isometryHessian g h) (U ×ˢ V ×ˢ univ) := by
  have hx : MapsTo (fun p : E × F × (E →L[ℝ] F) => p.1) (U ×ˢ V ×ˢ univ) U := fun p hp => hp.1
  have hy : MapsTo (fun p : E × F × (E →L[ℝ] F) => p.2.1) (U ×ˢ V ×ˢ univ) V := fun p hp => hp.2.1
  have hg' := (hg.fderiv_of_isOpen hU (m := ∞) (by simp)).comp contDiff_fst.contDiffOn hx
  have hh' := (hh.fderiv_of_isOpen hV (m := ∞) (by simp)).comp
    (contDiff_fst.comp contDiff_snd).contDiffOn hy
  have hi : ContDiffOn ℝ ∞ (fun p : E × F × (E →L[ℝ] F) => (g p.1).inverse) (U ×ˢ V ×ˢ univ) := by
    intro p hpU
    obtain ⟨e, he⟩ := isInvertible_of_pos (hp p.1 hpU.1)
    have h1 := contDiffAt_map_inverse (n := ∞) e
    rw [he] at h1
    exact h1.comp_contDiffWithinAt p (hg.comp contDiff_fst.contDiffOn hx p hpU)
  have hL (u : E) : ContDiffOn ℝ ∞ (fun p : E × F × (E →L[ℝ] F) => p.2.2 u) (U ×ˢ V ×ˢ univ) :=
    (contDiff_snd.comp contDiff_snd).contDiffOn.clm_apply contDiffOn_const
  have hT (u v w : E) : ContDiffOn ℝ ∞ (fun p : E × F × (E →L[ℝ] F) =>
      fderiv ℝ g p.1 u v w - fderiv ℝ h p.2.1 (p.2.2 u) (p.2.2 v) (p.2.2 w)) (U ×ˢ V ×ˢ univ) :=
    (((hg'.clm_apply contDiffOn_const).clm_apply contDiffOn_const).clm_apply contDiffOn_const).sub
      (((hh'.clm_apply (hL u)).clm_apply (hL v)).clm_apply (hL w))
  refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun v =>
    (contDiff_snd.comp contDiff_snd).contDiffOn.clm_apply
      (hi.clm_apply (contDiffOn_clm_apply.2 fun w => ?_))
  refine ((((hT u v w).add (hT v u w)).sub (hT w u v)).div_const 2).congr fun p _ => ?_
  simp [koszul_apply]
  ring

omit [FiniteDimensional ℝ E] in
/-- The derivative of an isometry is bounded over a compact set. -/
theorem exists_norm_fderiv_le [FiniteDimensional ℝ F] {K : Set E} (hK : IsCompact K)
    (hg : ContinuousOn g K) (hc : ContinuousOn φ K) (hh : ContinuousOn h (φ '' K))
    (hp : ∀ y ∈ φ '' K, ∀ u, u ≠ 0 → 0 < h y u u) {s : Set E} (hs : s ⊆ K)
    (hi : ∀ x ∈ s, ∀ u, h (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x u) = g x u u) :
    ∃ R, ∀ x ∈ s, ‖fderiv ℝ φ x‖ ≤ R := by
  have := FiniteDimensional.proper_real F
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := g) hg
  obtain ⟨c, hc0, hc⟩ := ((hK.image_of_continuousOn hc).prod
    (isCompact_sphere (0 : F) 1)).exists_forall_le' (f := fun p : F × F => h p.1 p.2 p.2) (a := 0)
    (((hh.comp continuousOn_fst fun p hp => hp.1).clm_apply continuousOn_snd).clm_apply
      continuousOn_snd) fun p hp' => hp p.1 hp'.1 p.2 (by
        rintro h0
        simpa [h0] using hp'.2)
  refine ⟨√(C / c), fun x hx => ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    fun u => ?_⟩
  set v := fderiv ℝ φ x u with hv
  rcases eq_or_ne v 0 with h0 | h0
  · rw [h0, norm_zero]
    positivity
  have h1 := hc (φ x, ‖v‖⁻¹ • v) ⟨mem_image_of_mem φ (hs hx), by simp [norm_smul, h0]⟩
  have h2 := (Real.le_norm_self _).trans ((g x).le_opNorm₂ u u)
  have h3 := hC x (hs hx)
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h1
  rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul' _ (sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
  calc ‖v‖ ^ 2 * c ≤ ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * h (φ x) v v)) := by gcongr
    _ = g x u u := by
      rw [← hi x hx u, ← hv]
      field_simp
    _ ≤ ‖g x‖ * ‖u‖ * ‖u‖ := h2
    _ ≤ C * ‖u‖ ^ 2 := by
      rw [sq, ← mul_assoc]
      gcongr

end CodimensionTwo

open CodimensionTwo

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Isometries extend over a plane of codimension two**: a continuous map which is a smooth
isometry off the plane is smooth. -/
theorem contDiffOn_of_isometry_off_plane (hd : finrank ℝ E = finrank ℝ F) {U : Set E} {V : Set F}
    (hU : IsOpen U) (hV : IsOpen V) {g : E → E →L[ℝ] E →L[ℝ] ℝ} {h : F → F →L[ℝ] F →L[ℝ] ℝ}
    (hg : ContDiffOn ℝ ∞ g U) (hgp : ∀ x ∈ U, ∀ u, u ≠ 0 → 0 < g x u u)
    (hh : ContDiffOn ℝ ∞ h V) (hhs : ∀ y ∈ V, ∀ u v, h y u v = h y v u)
    (hhp : ∀ y ∈ V, ∀ u, u ≠ 0 → 0 < h y u u)
    {l : E →L[ℝ] ℂ} (hl : Surjective l) {φ : E → F} (hc : ContinuousOn φ U) (hm : MapsTo φ U V)
    (hs : ContDiffOn ℝ ∞ φ (U ∩ {x | l x ≠ 0}))
    (hi : ∀ x ∈ U, l x ≠ 0 → ∀ u v, h (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x v) = g x u v) :
    ContDiffOn ℝ ∞ φ U := by
  have := FiniteDimensional.proper_real E
  have := FiniteDimensional.proper_real (E →L[ℝ] F)
  have hΨ := contDiffOn_isometryHessian hU hV hg hh hgp
  have ho : IsOpen (U ∩ {x | l x ≠ 0}) := hU.inter (isOpen_ne_fun l.continuous continuous_const)
  have hat (x) (hx : x ∈ U) (hlx : l x ≠ 0) : ContDiffAt ℝ ∞ φ x := hs.contDiffAt
    (ho.mem_nhds ⟨hx, hlx⟩)
  have heq (x) (hx : x ∈ U) (hlx : l x ≠ 0) :
      fderiv ℝ (fderiv ℝ φ) x = isometryHessian g h (x, φ x, fderiv ℝ φ x) :=
    fderiv_fderiv_eq hd ((hat x hx hlx).of_le (by norm_cast))
      ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      ((hh.contDiffAt (hV.mem_nhds (hm hx))).differentiableAt (by simp)) (hgp x hx) (hhs _ (hm hx))
      (by filter_upwards [ho.mem_nhds ⟨hx, hlx⟩] with y hy using hi y hy.1 hy.2)
  have hd2 (x) (hx : x ∈ U) (hlx : l x ≠ 0) : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hat x hx hlx).fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero
  have hlim (x) (hx : x ∈ U) : ∃ a, Tendsto (fderiv ℝ φ) (𝓝[{x | l x ≠ 0}] x) (𝓝 a) := by
    obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
    have hK := isCompact_closedBall x r
    have hφK : φ '' closedBall x r ⊆ V := image_subset_iff.2 fun y hy => hm (hrU hy)
    obtain ⟨R, hR⟩ := exists_norm_fderiv_le (s := closedBall x r ∩ {x | l x ≠ 0}) hK
      (hg.continuousOn.mono hrU) (hc.mono hrU) (hh.continuousOn.mono hφK)
      (fun y hy => hhp y (hφK hy)) inter_subset_left fun y hy u => hi y (hrU hy.1) hy.2 u u
    obtain ⟨C, hC⟩ := (hK.prod ((hK.image_of_continuousOn (hc.mono hrU)).prod
      (isCompact_closedBall (0 : E →L[ℝ] F) R))).exists_bound_of_continuousOn
      (f := isometryHessian g h) (hΨ.continuousOn.mono
        (prod_mono hrU (prod_mono hφK (subset_univ _))))
    refine exists_tendsto (C := C) hl hr (fun y hy => hd2 y (hrU (ball_subset_closedBall hy)))
      fun y hy hly => ?_
    have hy' := ball_subset_closedBall hy
    rw [heq y (hrU hy') hly]
    exact hC _ ⟨hy', mem_image_of_mem φ hy', mem_closedBall_zero_iff.2 (hR y ⟨hy', hly⟩)⟩
  have hd1 (x) (hx : x ∈ U) : HasFDerivAt φ (extendFrom {x | l x ≠ 0} (fderiv ℝ φ) x) x :=
    hasFDerivAt hl (hU.mem_nhds hx) hc
      (fun y hy hly => (hat y hy hly).differentiableAt (by simp)) (tendsto_extendFrom (hlim x hx))
  have hL : ContinuousOn (fderiv ℝ φ) U :=
    (continuousOn_extendFrom (fun x _ => dense_ne hl x) hlim).congr fun x hx => (hd1 x hx).fderiv
  have hmp : MapsTo (fun x => (x, φ x, fderiv ℝ φ x)) U (U ×ˢ V ×ˢ univ) := fun x hx =>
    ⟨hx, hm hx, mem_univ _⟩
  have hLd (x) (hx : x ∈ U) :
      HasFDerivAt (fderiv ℝ φ) (isometryHessian g h (x, φ x, fderiv ℝ φ x)) x := by
    refine hasFDerivAt hl (hU.mem_nhds hx) hL hd2 ((((hΨ.continuousOn.comp
      (continuousOn_id.prodMk (hc.prodMk hL)) hmp).continuousAt (hU.mem_nhds hx)).mono_left
      nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [inter_mem_nhdsWithin _ (hU.mem_nhds hx)] with y hy
    exact (heq y hy.2 hy.1).symm
  suffices ∀ n : ℕ, ContDiffOn ℝ n φ U ∧ ContDiffOn ℝ n (fderiv ℝ φ) U from
    contDiffOn_infty.2 fun n => (this n).1
  intro n
  induction n with
  | zero => exact ⟨contDiffOn_zero.2 hc, contDiffOn_zero.2 hL⟩
  | succ n ih =>
    push_cast
    exact ⟨(contDiffOn_succ_iff_fderiv_of_isOpen hU).2
      ⟨fun x hx => (hd1 x hx).differentiableAt.differentiableWithinAt, by simp, ih.2⟩,
      (contDiffOn_succ_iff_fderiv_of_isOpen hU).2
      ⟨fun x hx => (hLd x hx).differentiableAt.differentiableWithinAt, by simp,
        ((hΨ.of_le (by norm_cast; exact le_top)).comp (contDiffOn_id.prodMk (ih.1.prodMk ih.2))
          hmp).congr fun x hx => (hLd x hx).fderiv⟩⟩
