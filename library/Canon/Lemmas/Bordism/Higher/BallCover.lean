import Canon.Lemmas.Bordism.Higher.DefiningSubmersion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Covers of compact pieces of submanifolds by small balls

Near a point of a submanifold of a Euclidean space the squared distance to a nearby point is a
convex function of the coordinates of a graph chart.  So the traces of small balls on the
submanifold, and on its part inside a strip `{p < T < q}` of a linear form `T` that is submersive
on the two walls, have empty or contractible finite intersections, and finitely many of them
cover a compact part.

## Main results

* `HigherBord.IsLocalEquation.exists_graphChart`: a graph chart in which a linear form is affine.
* `HigherBord.exists_forall_contractibleSpace_inter_ball`: small balls are convex in such a chart.
* `HigherBord.exists_finite_contractible_cover`: the finite cover of a strip.
-/

open Set Filter Metric
open scoped ContDiff Topology NNReal

noncomputable section

namespace HigherBord

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Graph chart.** If a linear form `T` is onto on the kernel of the derivative of a local
equation, or is zero, the set is near the point a graph over this kernel along directions killed
by `T`: a chart `φ` from the kernel, with a linear left inverse, in which `T` is affine. -/
theorem IsLocalEquation.exists_graphChart {M : Set E} {x : E} {c : ℕ} {F : E → Fin c → ℝ}
    (hF : IsLocalEquation M x F) (hx : x ∈ M) (T : E →L[ℝ] ℝ)
    (hT : ∀ e : E, ∃ v, fderiv ℝ F x v = 0 ∧ T v = T e) :
    ∃ (φ : LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ) → E)
      (ψ : E →L[ℝ] LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ)),
      φ 0 = x ∧ ContDiffAt ℝ 2 φ 0 ∧
      (∀ᶠ u in 𝓝 0, φ u ∈ M ∧ ψ (φ u - x) = u ∧ T (φ u) = T x + T (u : E)) ∧
      ∀ᶠ y in 𝓝 x, y ∈ M → φ (ψ (y - x)) = y := by
  have hx0 : F x = 0 := hF.isLocalDefiningSubmersion.apply_eq_zero hx
  obtain ⟨U, hU, hxU, hsm, hMU, s₀, hs₀⟩ := hF.isLocalDefiningSubmersion
  have hs₀' : ∀ y, fderiv ℝ F x (s₀ y) = y := fun y => congrArg (fun g => g y) hs₀
  obtain ⟨σ, hσ, hσT⟩ : ∃ σ : ℝ →L[ℝ] E, (∀ a, fderiv ℝ F x (σ a) = 0) ∧
      ∀ e, T (σ (T e)) = T e := by
    by_cases h : ∀ e, T e = 0
    · exact ⟨0, by simp, by simp [h]⟩
    · obtain ⟨e₀, he₀⟩ := not_forall.1 h
      obtain ⟨v, hv, hTv⟩ := hT e₀
      refine ⟨(ContinuousLinearMap.id ℝ ℝ).smulRight ((T v)⁻¹ • v), fun a => by simp [hv],
        fun e => ?_⟩
      simp [hTv, he₀]
  -- a right inverse with values killed by `T`
  let s : (Fin c → ℝ) →L[ℝ] E := s₀ - σ.comp (T.comp s₀)
  have hs : ∀ y, fderiv ℝ F x (s y) = y := fun y => by simp [s, hs₀', hσ]
  have hsT : ∀ y, T (s y) = 0 := fun y => by simp [s, hσT]
  let L := fderiv ℝ F x
  let Φ : E → E := fun e => e + s (F e - L (e - x))
  have hΦ : ContDiffAt ℝ ∞ Φ x := by
    refine contDiffAt_id.add (s.contDiff.contDiffAt.comp x ?_)
    exact ((hsm x hxU).contDiffAt (hU.mem_nhds hxU)).sub
      (L.contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const))
  have hΦx : Φ x = x := by simp [Φ, hx0]
  have hΦ' : HasFDerivAt Φ ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) x := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) x).add (s.hasFDerivAt.comp x
      (((hsm x hxU).contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp) |>.hasFDerivAt.sub
        (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x))))
    refine h.congr_fderiv ?_
    ext e
    simp [L]
  let P : OpenPartialHomeomorph E E := hΦ.toOpenPartialHomeomorph Φ hΦ' (by simp)
  have hP : ∀ e, P e = Φ e := fun e => rfl
  have hxs : x ∈ P.source := hΦ.mem_toOpenPartialHomeomorph_source hΦ' (by simp)
  have hxt : x ∈ P.target := by
    simpa [hΦx] using hΦ.image_mem_toOpenPartialHomeomorph_target hΦ' (by simp)
  have hPx : P.symm x = x := by
    simpa [hP, hΦx] using P.left_inv hxs
  let ψ : E →L[ℝ] LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ) :=
    (ContinuousLinearMap.id ℝ E - s.comp L).codRestrict _ fun e => by simp [L, hs]
  let ι := (LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ)).subtypeL
  have hι : ∀ u : LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ), L (ι u) = 0 :=
    fun u => LinearMap.mem_ker.1 u.2
  have hψ : ∀ e, F e = 0 → Φ e = x + ι (ψ (e - x)) := fun e he => by
    show e + s (F e - L (e - x)) = x + ((e - x) - s (L (e - x)))
    rw [he, zero_sub, map_neg]
    abel
  refine ⟨fun u => P.symm (x + ι u), ψ, by simp [hPx], ?_, ?_, ?_⟩
  · have h : ContDiffAt ℝ ∞ P.symm x :=
      P.contDiffAt_symm hxt (f₀' := ContinuousLinearEquiv.refl ℝ E) (hPx.symm ▸ hΦ')
        (hPx.symm ▸ hΦ)
    have h' : ContDiffAt ℝ ∞ (fun u => P.symm (x + ι u)) 0 := by
      refine ContDiffAt.comp (g := P.symm) 0 (by simpa using h) ?_
      exact contDiffAt_const.add ι.contDiff.contDiffAt
    exact h'.of_le (WithTop.coe_le_coe.2 le_top)
  · have hc : ContinuousAt P.symm x := P.continuousAt_symm hxt
    have hu : Tendsto (fun u => x + ι u) (𝓝 0) (𝓝 x) := by
      simpa [Pi.add_def] using (continuous_const.add ι.continuous).tendsto
        (0 : LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ))
    have hc' : Tendsto (fun u => P.symm (x + ι u)) (𝓝 0) (𝓝 x) := by
      simpa [hPx, Function.comp_def] using hc.tendsto.comp hu
    filter_upwards [hu (P.open_target.mem_nhds hxt), hc' (hU.mem_nhds hxU)] with u hut huU
    set e := P.symm (x + ι u) with he
    have hΦe : Φ e = x + ι u := P.right_inv hut
    have hLΦ : L (Φ e - x) = F e := by
      simp [Φ, add_sub_right_comm, L, hs]
    have hFe : F e = 0 := by rw [← hLΦ, hΦe, add_sub_cancel_left, hι]
    have heM : e ∈ M := by
      have : e ∈ F ⁻¹' {0} ∩ U := ⟨hFe, huU⟩
      rw [← hMU] at this
      exact this.1
    refine ⟨heM, Subtype.ext ?_, ?_⟩
    · exact (add_left_cancel ((hψ e hFe).symm.trans hΦe) :)
    · have : T (Φ e) = T e := by simp [Φ, hsT]
      rw [← this, hΦe, map_add]
      rfl
  · filter_upwards [P.open_source.mem_nhds hxs, hU.mem_nhds hxU] with y hys hyU hyM
    have : y ∈ F ⁻¹' {0} ∩ U := hMU ▸ ⟨hyM, hyU⟩
    show P.symm (x + ι (ψ (y - x))) = y
    rw [← hψ y this.1, ← hP, P.left_inv hys]

end Chart

section Convex

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A function with an affine minorant through each of its values on a convex set is convex
there. -/
theorem convexOn_of_forall_exists_affine_le {S : Set H} (hS : Convex ℝ S) {h : H → ℝ}
    (hh : ∀ z ∈ S, ∃ g : H →L[ℝ] ℝ, ∀ w ∈ S, h z + g (w - z) ≤ h w) : ConvexOn ℝ S h := by
  refine ⟨hS, fun u hu w hw a b ha hb hab => ?_⟩
  obtain ⟨g, hg⟩ := hh _ (hS hu hw ha hb hab)
  have h₁ := mul_le_mul_of_nonneg_left (hg u hu) ha
  have h₂ := mul_le_mul_of_nonneg_left (hg w hw) hb
  simp only [map_sub, map_add, map_smul, smul_eq_mul] at h₁ h₂
  simp only [smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  nlinarith

/-- **Small balls are convex in a chart.** For a twice differentiable chart `φ` of a set `A` at
`x` with a linear left inverse, and an open set `L` whose trace in small coordinate balls is
convex, the finite intersections of small balls about centres near `x` meet `A ∩ L` in empty or
contractible sets. -/
theorem exists_forall_contractibleSpace_inter_ball {A L : Set E} {x : E} (φ : H → E)
    (ψ : E →L[ℝ] H) (hx : φ 0 = x) (hφ : ContDiffAt ℝ 2 φ 0)
    (hleft : ∀ᶠ u in 𝓝 0, φ u ∈ A ∧ ψ (φ u - x) = u)
    (hright : ∀ᶠ y in 𝓝 x, y ∈ A → φ (ψ (y - x)) = y)
    (hL : ∃ ρ₀ > 0, ∀ ρ ≤ ρ₀, Convex ℝ (ball (0 : H) ρ ∩ φ ⁻¹' L)) :
    ∃ δ > 0, ∀ (C : Set E), C.Nonempty → C ⊆ ball x δ → ∀ r ≤ δ,
      IsEmpty ↥(A ∩ L ∩ ⋂ c ∈ C, ball c r) ∨ ContractibleSpace ↥(A ∩ L ∩ ⋂ c ∈ C, ball c r) := by
  obtain ⟨ρ₀, hρ₀, hL⟩ := hL
  obtain ⟨K, t, ht, hK⟩ :=
    (hφ.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have hd : ∀ᶠ u in 𝓝 (0 : H), HasFDerivAt φ (fderiv ℝ φ u) u :=
    (hφ.eventually (by simp)).mono fun u hu => (hu.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem ht (hd.and hleft))
  let ρ := min ρ₀ ρ₁
  have hρ : 0 < ρ := lt_min hρ₀ hρ₁
  have hmem : ∀ {u : H}, u ∈ ball (0 : H) ρ →
      u ∈ t ∧ HasFDerivAt φ (fderiv ℝ φ u) u ∧ φ u ∈ A ∧ ψ (φ u - x) = u :=
    fun {u} hu => hball (ball_subset_ball (min_le_right _ _) hu)
  set N := ‖ψ‖ + 1 with hN
  have hN0 : 0 < N := by positivity
  have hψN : ∀ e, ‖ψ e‖ ≤ N * ‖e‖ := fun e =>
    (ψ.le_opNorm e).trans (mul_le_mul_of_nonneg_right (by simp [N]) (norm_nonneg e))
  have hinv : ∀ {u w : H}, u ∈ ball (0 : H) ρ → w ∈ ball (0 : H) ρ →
      ‖w - u‖ ≤ N * ‖φ w - φ u‖ := fun {u w} hu hw => by
    have : w - u = ψ (φ w - φ u) := by
      rw [← sub_sub_sub_cancel_right (φ w) (φ u) x, map_sub, (hmem hw).2.2.2, (hmem hu).2.2.2]
    rw [this]
    exact hψN _
  -- a region of small radius, in the domain of the chart
  obtain ⟨δ₀, hδ₀, hright⟩ := Metric.mem_nhds_iff.1 hright
  obtain ⟨η, hη, hφη⟩ := Metric.mem_nhds_iff.1
    (hφ.continuousAt.preimage_mem_nhds (ball_mem_nhds (φ 0)
      (show (0 : ℝ) < 1 / (4 * (N ^ 2 * ((K : ℝ) + 1))) by positivity)))
  let ρ' := min ρ η
  have hρ' : 0 < ρ' := lt_min hρ hη
  let δ := min (1 / (4 * (N ^ 2 * ((K : ℝ) + 1)))) (min (δ₀ / 2) (ρ' / (2 * N)))
  refine ⟨δ, by positivity, fun C hC hCx r hr => ?_⟩
  let S : Set H := (ball (0 : H) ρ' ∩ φ ⁻¹' L) ∩
    ⋂ c ∈ C, {u ∈ ball (0 : H) ρ' | ‖φ u - c‖ ^ 2 < r ^ 2 ∧ 0 < r}
  have hconv : Convex ℝ S := by
    refine (hL ρ' ((min_le_left _ _).trans (min_le_left _ _))).inter
      (convex_iInter₂ fun c hc => ?_)
    by_cases hr0 : 0 < r
    · simp only [hr0, and_true]
      refine (convexOn_of_forall_exists_affine_le (h := fun u => ‖φ u - c‖ ^ 2)
        (convex_ball (0 : H) ρ') fun u hu => ?_).convex_lt (r ^ 2)
      refine ⟨(2 : ℝ) • (innerSL ℝ (φ u - c)).comp (fderiv ℝ φ u), fun w hw => ?_⟩
      have hu' := ball_subset_ball (show ρ' ≤ ρ from min_le_left _ _) hu
      have hw' := ball_subset_ball (show ρ' ≤ ρ from min_le_left _ _) hw
      have hsub : segment ℝ u w ⊆ ball (0 : H) ρ := (convex_ball _ _).segment_subset hu' hw'
      have hmvt : ‖φ w - φ u - fderiv ℝ φ u (w - u)‖ ≤ K * ‖w - u‖ * ‖w - u‖ :=
        Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := φ) (f' := fderiv ℝ φ)
          (fun z hz => (hmem (hsub hz)).2.1.hasFDerivWithinAt)
          (fun z hz => (hK.norm_sub_le (hmem (hsub hz)).1 (hmem hu').1).trans
            (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) K.2))
          (convex_segment u w) (left_mem_segment ℝ u w) (right_mem_segment ℝ u w)
      have hR : ‖φ u - c‖ ≤ 1 / (2 * (N ^ 2 * ((K : ℝ) + 1))) := by
        have h₁ := mem_ball_iff_norm.1
          (hφη (ball_subset_ball (show ρ' ≤ η from min_le_right _ _) hu))
        have h₂ := mem_ball_iff_norm.1 (hCx hc)
        have h₃ : δ ≤ 1 / (4 * (N ^ 2 * ((K : ℝ) + 1))) := min_le_left _ _
        rw [hx] at h₁
        calc ‖φ u - c‖ ≤ ‖φ u - x‖ + ‖c - x‖ := by
              rw [← sub_sub_sub_cancel_right (φ u) c x]; exact norm_sub_le _ _
          _ ≤ 1 / (4 * (N ^ 2 * ((K : ℝ) + 1))) + 1 / (4 * (N ^ 2 * ((K : ℝ) + 1))) := by linarith
          _ = _ := by field_simp; ring
      have hexp : ‖φ w - c‖ ^ 2 = ‖φ u - c‖ ^ 2 + 2 * inner ℝ (φ u - c) (φ w - φ u) +
          ‖φ w - φ u‖ ^ 2 := by
        rw [← sub_add_sub_cancel (φ w) (φ u) c, add_comm, norm_add_sq_real]
      have hin : inner ℝ (φ u - c) (φ w - φ u) ≥
          inner ℝ (φ u - c) (fderiv ℝ φ u (w - u)) -
            1 / (2 * (N ^ 2 * ((K : ℝ) + 1))) * (K * ‖w - u‖ * ‖w - u‖) := by
        have h := (abs_real_inner_le_norm (φ u - c)
          (φ w - φ u - fderiv ℝ φ u (w - u))).trans
            (mul_le_mul hR hmvt (norm_nonneg _) (by positivity))
        rw [inner_sub_right, abs_le] at h
        linarith [h.1]
      have hkey : 2 * (1 / (2 * (N ^ 2 * ((K : ℝ) + 1))) * (K * ‖w - u‖ * ‖w - u‖)) ≤
          ‖φ w - φ u‖ ^ 2 := by
        have h1 : ‖w - u‖ ^ 2 ≤ N ^ 2 * ‖φ w - φ u‖ ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hinv hu' hw') 2
        have h2 : (K : ℝ) * ‖w - u‖ ^ 2 ≤ ((K : ℝ) + 1) * (N ^ 2 * ‖φ w - φ u‖ ^ 2) :=
          mul_le_mul (by linarith) h1 (sq_nonneg _) (by positivity)
        calc 2 * (1 / (2 * (N ^ 2 * ((K : ℝ) + 1))) * (K * ‖w - u‖ * ‖w - u‖))
            = (K : ℝ) * ‖w - u‖ ^ 2 / (N ^ 2 * ((K : ℝ) + 1)) := by field_simp
          _ ≤ ‖φ w - φ u‖ ^ 2 := by
              rw [div_le_iff₀ (by positivity)]
              linarith
      simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        innerSL_apply_apply, smul_eq_mul]
      linarith
    · simp [hr0, convex_empty]
  let g : H → E := φ
  have hto : ∀ u ∈ S, g u ∈ A ∩ L ∩ ⋂ c ∈ C, ball c r := fun u hu => by
    refine ⟨⟨(hmem (ball_subset_ball (min_le_left _ _) hu.1.1)).2.2.1, hu.1.2⟩,
      mem_iInter₂.2 fun c hc => ?_⟩
    obtain ⟨-, h, hr0⟩ := mem_iInter₂.1 hu.2 c hc
    rw [mem_ball_iff_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hr0.le h
  have hfrom : ∀ y ∈ A ∩ L ∩ ⋂ c ∈ C, ball c r,
      ψ (y - x) ∈ S ∧ φ (ψ (y - x)) = y := fun y hy => by
    obtain ⟨c₀, hc₀⟩ := hC
    have hy₀ := mem_ball_iff_norm.1 (mem_iInter₂.1 hy.2 c₀ hc₀)
    have hx₀ := mem_ball_iff_norm.1 (hCx hc₀)
    have hyx : ‖y - x‖ < 2 * δ := by
      calc ‖y - x‖ ≤ ‖y - c₀‖ + ‖c₀ - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < 2 * δ := by linarith
    have hδ₀' : δ ≤ δ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδρ : δ ≤ ρ' / (2 * N) := (min_le_right _ _).trans (min_le_right _ _)
    have hφy : φ (ψ (y - x)) = y :=
      hright (mem_ball_iff_norm.2 (by linarith)) hy.1.1
    have hψy : ψ (y - x) ∈ ball (0 : H) ρ' := by
      rw [mem_ball_zero_iff]
      refine (hψN _).trans_lt ?_
      rw [le_div_iff₀ (by positivity)] at hδρ
      nlinarith
    refine ⟨⟨⟨hψy, by simpa only [mem_preimage, hφy] using hy.1.2⟩,
      mem_iInter₂.2 fun c hc => ⟨hψy, ?_, ?_⟩⟩, hφy⟩
    · rw [hφy]
      exact pow_lt_pow_left₀ (mem_ball_iff_norm.1 (mem_iInter₂.1 hy.2 c hc)) (norm_nonneg _)
        two_ne_zero
    · exact (norm_nonneg _).trans_lt (mem_ball_iff_norm.1 (mem_iInter₂.1 hy.2 c hc))
  rcases isEmpty_or_nonempty ↥(A ∩ L ∩ ⋂ c ∈ C, ball c r) with h | ⟨⟨y, hy⟩⟩
  · exact .inl h
  let e : ↥(A ∩ L ∩ ⋂ c ∈ C, ball c r) ≃ₜ ↥S :=
    { toFun := fun y => ⟨ψ (y.1 - x), (hfrom y.1 y.2).1⟩
      invFun := fun u => ⟨φ u.1, hto u.1 u.2⟩
      left_inv := fun y => Subtype.ext (hfrom y.1 y.2).2
      right_inv := fun u =>
        Subtype.ext (hmem (ball_subset_ball (min_le_left _ _) u.2.1.1)).2.2.2
      continuous_toFun := (ψ.continuous.comp
        (continuous_subtype_val.sub continuous_const)).subtype_mk _
      continuous_invFun := (continuous_iff_continuousAt.2 fun u =>
        ((hmem (ball_subset_ball (min_le_left _ _) u.2.1.1)).2.1.continuousAt.comp
          continuous_subtype_val.continuousAt)).subtype_mk _ }
  have := hconv.contractibleSpace ⟨_, (hfrom y hy).1⟩
  exact .inr e.contractibleSpace

end Convex

section Cover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Finite contractible covers of strips.** If every point of a compact part `K` of `A` that
holds the strip `A ∩ {p < T < q}` has a local equation, on the kernel of whose derivative `T` is
onto at the two walls, the strip has a finite open cover with empty or contractible
intersections. -/
theorem exists_finite_contractible_cover {A K : Set E} (T : E →L[ℝ] ℝ) {p q : ℝ}
    (hK : IsCompact K) (hKA : K ⊆ A) (hAK : A ∩ T ⁻¹' Ioo p q ⊆ K)
    (heq : ∀ x ∈ K, ∃ (c : ℕ) (F : E → Fin c → ℝ), IsLocalEquation A x F ∧
      ((T x = p ∨ T x = q) → ∀ e : E, ∃ v, fderiv ℝ F x v = 0 ∧ T v = T e)) :
    ∃ (ι : Type) (_ : Finite ι) (U : ι → Set ↥(A ∩ T ⁻¹' Ioo p q)),
      (∀ i, IsOpen (U i)) ∧ ⋃ i, U i = univ ∧
        ∀ s : Set ι, s.Nonempty → IsEmpty ↥(⋂ i ∈ s, U i) ∨ ContractibleSpace ↥(⋂ i ∈ s, U i) := by
  classical
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  let B : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    e '' (A ∩ T ⁻¹' Ioo p q)
  have key : ∀ x ∈ K, ∃ δ > 0, ∀ (C : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))),
      C.Nonempty → C ⊆ ball (e x) δ → ∀ r ≤ δ,
        IsEmpty ↥(B ∩ ⋂ c ∈ C, ball c r) ∨ ContractibleSpace ↥(B ∩ ⋂ c ∈ C, ball c r) := by
    intro x hx
    obtain ⟨c, F, hF, hw⟩ := heq x hx
    -- the linear form to straighten: `T` at the walls, zero elsewhere
    let T' : E →L[ℝ] ℝ := if T x = p ∨ T x = q then T else 0
    obtain ⟨φ, ψ, h0, hφ, hleft, hright⟩ := hF.exists_graphChart (hKA hx) T' (fun v => by
      by_cases h : T x = p ∨ T x = q
      · simpa only [T', if_pos h] using hw h v
      · exact ⟨0, by simp, by simp [T', if_neg h]⟩)
    obtain ⟨δ, hδ, h⟩ := exists_forall_contractibleSpace_inter_ball
      (A := e '' A) (L := e '' (T ⁻¹' Ioo p q)) (x := e x) (e ∘ φ)
      (ψ.comp (e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E))
      (congrArg e h0) (e.contDiff.contDiffAt.comp 0 hφ)
      (hleft.mono fun u hu => ⟨⟨_, hu.1, rfl⟩, by simpa [← map_sub] using hu.2.1⟩)
      (by
        have hc : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
          simpa using e.symm.continuous.tendsto (e x)
        filter_upwards [hc hright] with y hy hyA
        obtain ⟨y, hy', rfl⟩ := hyA
        simp only [Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply] at hy
        simpa [← map_sub] using hy hy')
      (by
        have hT : ∀ u, (e ∘ φ) u ∈ e '' (T ⁻¹' Ioo p q) ↔ T (φ u) ∈ Ioo p q := fun u =>
          e.injective.mem_set_image
        by_cases h : T x = p ∨ T x = q
        · obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hleft
          refine ⟨ρ, hρ, fun ρ' hρ' => ?_⟩
          have e' : ball (0 : LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ)) ρ' ∩
              (e ∘ φ) ⁻¹' (e '' (T ⁻¹' Ioo p q)) =
              ball 0 ρ' ∩ {u : LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ) |
                T x + T (u : E) ∈ Ioo p q} := by
            ext u
            refine and_congr_right fun hu => ?_
            have := (hball (ball_subset_ball hρ' hu)).2.2
            simp only [T', if_pos h] at this
            rw [mem_preimage, hT, this]
            rfl
          rw [e']
          refine (convex_ball _ _).inter ?_
          exact ((convex_Ioo p q).translate_preimage_right (T x)).linear_preimage
            ((T : E →ₗ[ℝ] ℝ).comp
              (LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ)).subtype)
        · obtain ⟨h₁, h₂⟩ := not_or.1 h
          have hnb : {t : ℝ | t ∈ Ioo p q ↔ T x ∈ Ioo p q} ∈ 𝓝 (T x) := by
            rcases lt_or_gt_of_ne h₁ with hp | hp
            · exact mem_of_superset (Iio_mem_nhds hp) fun t ht =>
                iff_of_false (fun h => lt_asymm h.1 ht) fun h => lt_asymm h.1 hp
            rcases lt_or_gt_of_ne h₂ with hq | hq
            · exact mem_of_superset (Ioo_mem_nhds hp hq) fun t ht =>
                iff_of_true ht ⟨hp, hq⟩
            · exact mem_of_superset (Ioi_mem_nhds hq) fun t ht =>
                iff_of_false (fun h => lt_asymm h.2 ht) fun h => lt_asymm h.2 hq
          obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
            ((T.continuous.continuousAt.comp hφ.continuousAt).preimage_mem_nhds
              (show _ ∈ 𝓝 (T (φ 0)) by rwa [h0]))
          refine ⟨ρ, hρ, fun ρ' hρ' => ?_⟩
          by_cases hxm : T x ∈ Ioo p q
          · exact fun u hu w hw a b ha hb hab =>
              have hm := convex_ball _ _ hu.1 hw.1 ha hb hab
              ⟨hm, (hT _).2 ((hball (ball_subset_ball hρ' hm)).2 hxm)⟩
          · exact fun u hu =>
              absurd ((hball (ball_subset_ball hρ' hu.1)).1 ((hT u).1 hu.2)) hxm)
    refine ⟨δ, hδ, fun C hC hCx r hr => ?_⟩
    have hB : e '' A ∩ e '' (T ⁻¹' Ioo p q) = B := (image_inter e.injective).symm
    have h' := h C hC hCx r hr
    rwa [hB] at h'
  choose! δ hδ hδC using key
  obtain ⟨N, hNK, hcov⟩ := (hK.image e.continuous).elim_finite_subcover_image
    (b := K) (c := fun x => ball (e x) (δ x / 2)) (fun _ _ => isOpen_ball) (by
      rintro _ ⟨x, hx, rfl⟩
      exact mem_biUnion hx (mem_ball_self (half_pos (hδ x hx))))
  obtain ⟨hNfin, hcov⟩ := hcov
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε > 0, ∀ x ∈ N, ε ≤ δ x / 4 := by
    rcases N.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := Set.exists_min_image N δ hNfin hne
      exact ⟨δ x₀ / 4, by linarith [hδ x₀ (hNK hx₀)], fun x hx => by linarith [hmin x hx]⟩
  obtain ⟨Z, hZK, hZfin, hZcov⟩ :=
    finite_cover_balls_of_compact (hK.image e.continuous) hε
  refine ⟨Fin hZfin.toFinset.card, inferInstance,
    fun i => {y | e y.1 ∈ ball (hZfin.toFinset.equivFin.symm i).1 ε},
    fun i => isOpen_ball.preimage (e.continuous.comp continuous_subtype_val),
    eq_univ_of_forall fun y => ?_, fun s hs => ?_⟩
  · obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hZcov ⟨y.1, hAK y.2, rfl⟩)
    exact mem_iUnion.2 ⟨hZfin.toFinset.equivFin ⟨z, hZfin.mem_toFinset.2 hz⟩, by simpa using hyz⟩
  · let C := (fun i => (hZfin.toFinset.equivFin.symm i).1) '' s
    rcases isEmpty_or_nonempty ↥(⋂ i ∈ s, {y : ↥(A ∩ T ⁻¹' Ioo p q) |
        e y.1 ∈ ball (hZfin.toFinset.equivFin.symm i).1 ε}) with h | ⟨⟨y, hy⟩⟩
    · exact .inl h
    obtain ⟨i₀, hi₀⟩ := hs
    have hy₀ : e y.1 ∈ ball (hZfin.toFinset.equivFin.symm i₀).1 ε := mem_iInter₂.1 hy i₀ hi₀
    obtain ⟨x, hxN, hyx⟩ := mem_iUnion₂.1 (hcov ⟨y.1, hAK y.2, rfl⟩)
    have hCx : C ⊆ ball (e x) (δ x) := by
      rintro _ ⟨i, hi, rfl⟩
      have hyi : e y.1 ∈ ball (hZfin.toFinset.equivFin.symm i).1 ε := mem_iInter₂.1 hy i hi
      rw [mem_ball] at hyi hyx ⊢
      rw [dist_comm] at hyi
      linarith [dist_triangle (hZfin.toFinset.equivFin.symm i).1 (e y.1) (e x), hεδ x hxN,
        hδ x (hNK hxN)]
    have hh := (hδC x (hNK hxN) C ⟨_, i₀, hi₀, rfl⟩ hCx ε
      (by linarith [hεδ x hxN, hδ x (hNK hxN)]))
    let θ : ↥(⋂ i ∈ s, {y : ↥(A ∩ T ⁻¹' Ioo p q) |
        e y.1 ∈ ball (hZfin.toFinset.equivFin.symm i).1 ε}) ≃ₜ ↥(B ∩ ⋂ c ∈ C, ball c ε) :=
      { toFun := fun z => ⟨e z.1.1, ⟨_, z.1.2, rfl⟩, mem_iInter₂.2 fun c hc => by
          obtain ⟨i, hi, rfl⟩ := hc
          exact mem_iInter₂.1 z.2 i hi⟩
        invFun := fun w => ⟨⟨e.symm w.1, by
            obtain ⟨z, hz, hzw⟩ := w.2.1
            simpa [← hzw] using hz⟩, mem_iInter₂.2 fun i hi => by
            simpa using mem_iInter₂.1 w.2.2 _ ⟨i, hi, rfl⟩⟩
        left_inv := fun z => Subtype.ext (Subtype.ext (e.symm_apply_apply _))
        right_inv := fun w => Subtype.ext (e.apply_symm_apply _)
        continuous_toFun := (e.continuous.comp
          (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
        continuous_invFun := by
          exact Continuous.subtype_mk (Continuous.subtype_mk
            (e.symm.continuous.comp continuous_subtype_val) _) _ }
    rcases hh with h | h
    · exact .inl (θ.toEquiv.isEmpty)
    · exact .inr θ.contractibleSpace

end Cover

end HigherBord
