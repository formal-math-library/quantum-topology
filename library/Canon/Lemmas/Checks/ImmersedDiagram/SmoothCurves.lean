/-
The curves of a link diagram on a surface are smooth curves in general position.
-/
import Canon.Lemmas.SharedLemmasB.SmoothArcs
import Canon.Lemmas.Checks.ImmersedDiagram.Ends
import Canon.Lemmas.Checks.ImmersedDiagram.LinkDiagram
import Canon.Lemmas.Checks.ImmersedDiagram.Smooth
import Canon.Lemmas.MarkedSurface.SimpleLoops

/-!
# Link diagrams on a surface as smooth curves in general position

A link diagram on a marked surface is recorded by its image, which near each of its points is a
smooth arc, a transverse crossing, or the end of a smooth arc on the boundary.  It is the image of
immersed circles and intervals; a change of parameter makes them smooth.

## Main results

* `Checks.ImmersedDiagram.exists_isSmoothImmersed_carrier`: the image of a link diagram is the image
  of smooth closed curves and arcs in general position.
* `Checks.ImmersedDiagram.exists_carrier_eq_iff`: the images of the link diagrams are exactly the
  images of such curves.
-/

open Set Filter Topology MarkedSurface Skein
open Skein.SurfaceDiagram hiding image_inter_source_eq_iff
open scoped Manifold ContDiff Real

noncomputable section

namespace Checks.ImmersedDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {K B : Set F}

/-- At a crossing of a diagram there is a smooth chart onto the whole plane, over a given open set,
in which the diagram is the cross. -/
theorem exists_smooth_crossChart {p : F} (h : ∃ μ, IsCrossingAt K p μ) {O : Set F} (hO : IsOpen O)
    (hp : p ∈ O) : ∃ e : OpenPartialHomeomorph F ℂ, e.source ⊆ O ∧ p ∈ e.source ∧ e p = 0 ∧
      (∀ x ∈ e.source, (x ∈ K ↔ e x ∈ cross)) ∧ e.target = univ ∧ IsSmoothChart 𝓘(ℝ, ℂ) e := by
  obtain ⟨μ, hμ⟩ := h
  obtain ⟨e₀, he₀, hp₀, h0, hK, -⟩ := isCrossingAt_iff.1 hμ
  let L := Complex.orthonormalBasisOneI.repr.symm
  let e₁ : OpenPartialHomeomorph F ℂ := e₀.transHomeomorph toComplex
  have he₁ : IsSmoothChart 𝓘(ℝ, ℂ) e₁ :=
    ⟨L.contDiff.contMDiff.comp_contMDiffOn he₀.1, he₀.2.comp L.symm.contDiff.contMDiff.contMDiffOn
      fun z hz => hz⟩
  have h1 : e₁ p = 0 := by
    show L (e₀ p) = 0
    rw [h0, map_zero]
  have hO' : e₁.target ∩ e₁.symm ⁻¹' O ∈ 𝓝 (0 : ℂ) := by
    rw [← h1]
    exact inter_mem (e₁.open_target.mem_nhds (e₁.map_source hp₀))
      ((e₁.continuousAt_symm (e₁.map_source hp₀)).preimage_mem_nhds
        (by rw [e₁.left_inv hp₀]; exact hO.mem_nhds hp))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hO'
  let u : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall 0 r
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hut : u.target = Metric.ball 0 r := OpenPartialHomeomorph.univBall_target _ hr
  have hu : ∀ w, ∃ c : ℝ, 0 < c ∧ u w = c • w := fun w => by
    refine ⟨r * (√(1 + ‖w‖ ^ 2))⁻¹, by positivity, ?_⟩
    simp only [u, OpenPartialHomeomorph.univBall, dif_pos hr]
    show r • ((√(1 + ‖w‖ ^ 2))⁻¹ • w) + 0 = _
    rw [add_zero, smul_smul]
  have hsrc : ∀ x, x ∈ (e₁.trans u.symm).source ↔ x ∈ e₁.source ∧ e₁ x ∈ Metric.ball (0 : ℂ) r :=
    fun x => by
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hut]
      rfl
  refine ⟨e₁.trans u.symm, fun x hx => ?_, (hsrc p).2 ⟨hp₀, h1 ▸ Metric.mem_ball_self hr⟩, ?_,
    fun x hx => ?_, eq_univ_of_forall fun z => ?_, he₁.trans ?_ ?_⟩
  · obtain ⟨h2, h3⟩ := (hsrc x).1 hx
    have := (hsub h3).2
    rwa [mem_preimage, e₁.left_inv h2] at this
  · show u.symm (e₁ p) = 0
    rw [h1]
    exact OpenPartialHomeomorph.univBall_symm_apply_center _ _
  · obtain ⟨h2, h3⟩ := (hsrc x).1 hx
    obtain ⟨c, hc, hcu⟩ := hu (u.symm (e₁ x))
    rw [u.right_inv (hut ▸ h3)] at hcu
    show x ∈ K ↔ u.symm (e₁ x) ∈ cross
    rw [← smul_mem_cross hc, ← hcu, hK x h2]
    show _ ↔ (toComplex (e₀ x)).re = 0 ∨ (toComplex (e₀ x)).im = 0
    rw [re_toComplex, im_toComplex]
  · rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target, hus]
    refine ⟨mem_univ z, (hsub ?_).1⟩
    rw [← hut]
    exact u.map_source (hus ▸ mem_univ z)
  · rw [contMDiffOn_iff_contDiffOn]
    exact (OpenPartialHomeomorph.contDiffOn_univBall_symm).mono (by
      rw [OpenPartialHomeomorph.symm_source, hut])
  · exact (OpenPartialHomeomorph.contDiff_univBall).contMDiff.contMDiffOn

/-- The real axis of a smooth chart is a smooth arc. -/
private theorem isArcAt_im {p : F} {e : OpenPartialHomeomorph F ℂ} (he : IsSmoothChart 𝓘(ℝ, ℂ) e)
    (hp : p ∈ e.source) (h0 : e p = 0) : IsArcAt {q | q ∈ e.source ∧ (e q).im = 0} p := by
  let L := Complex.orthonormalBasisOneI.repr
  refine isArcAt_iff.2 ⟨e.transHomeomorph toComplex.symm,
    ⟨L.contDiff.contMDiff.comp_contMDiffOn he.1, he.2.comp L.symm.contDiff.contMDiff.contMDiffOn
      fun z hz => hz⟩, hp, ?_, fun q hq => ?_⟩
  · show L (e p) = 0
    rw [h0, map_zero]
  · rw [← im_toComplex]
    show _ ↔ (toComplex (toComplex.symm (e q))).im = 0
    rw [Homeomorph.apply_symm_apply]
    exact and_iff_right hq

/-- The imaginary axis of a smooth chart is a smooth arc. -/
private theorem isArcAt_re {p : F} {e : OpenPartialHomeomorph F ℂ} (he : IsSmoothChart 𝓘(ℝ, ℂ) e)
    (hp : p ∈ e.source) (h0 : e p = 0) : IsArcAt {q | q ∈ e.source ∧ (e q).re = 0} p := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => Complex.I * z := contDiff_const.mul contDiff_id
  have h2 : ContDiff ℝ ∞ fun z : ℂ => Complex.I⁻¹ * z := contDiff_const.mul contDiff_id
  have h := isArcAt_im (e := e.transHomeomorph (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero))
    ⟨h1.contMDiff.comp_contMDiffOn he.1, he.2.comp h2.contMDiff.contMDiffOn fun z hz => hz⟩ hp
    (by
      show Complex.I * e p = 0
      rw [h0, mul_zero])
  have h3 : {q | q ∈ e.source ∧ (e q).re = 0} = {q | q ∈ e.source ∧ (Complex.I * e q).im = 0} := by
    simp
  rw [h3]
  exact h

/-- A change of parameter of the line that commutes with the translation by `1` gives a change of
parameter of the circle. -/
private theorem exists_circle_homeomorph {τ : ℝ ≃ₜ ℝ} (hτ : ∀ x, ∀ k : ℤ, τ (x + k) = τ x + k) :
    ∃ f : Circle ≃ₜ Circle, ∀ t, f (Circle.exp t) = Circle.exp (2 * π * τ (t / (2 * π))) := by
  have key : ∀ σ : ℝ ≃ₜ ℝ, (∀ x, ∀ k : ℤ, σ (x + k) = σ x + k) → ∃ f : Circle → Circle,
      Continuous f ∧ ∀ t, f (Circle.exp t) = Circle.exp (2 * π * σ (t / (2 * π))) := fun σ hσ => by
    have h1 : ∀ t, Circle.exp (2 * π * σ (Complex.arg (Circle.exp t) / (2 * π))) =
        Circle.exp (2 * π * σ (t / (2 * π))) := fun t => by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
      rw [hk, add_div, mul_div_cancel_right₀ _ Real.two_pi_pos.ne', hσ, mul_add, mul_comm _ (k : ℝ)]
      exact Circle.periodic_exp.int_mul k _
    refine ⟨fun z => Circle.exp (2 * π * σ (Complex.arg z / (2 * π))),
      (isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap isLocalHomeomorph_circleExp.continuous
        Circle.exp_surjective).continuous_iff.2 ?_, h1⟩
    exact (show Continuous fun t => Circle.exp (2 * π * σ (t / (2 * π))) by fun_prop).congr
      fun t => (h1 t).symm
  obtain ⟨f, hf, hfe⟩ := key τ hτ
  obtain ⟨g, hg, hge⟩ := key τ.symm fun x k => by
    rw [Homeomorph.symm_apply_eq, hτ, Homeomorph.apply_symm_apply]
  refine ⟨⟨⟨f, g, fun z => ?_, fun z => ?_⟩, hf, hg⟩, hfe⟩
  · rw [← Circle.exp_arg z, hfe, hge, mul_div_cancel_left₀ _ Real.two_pi_pos.ne',
      τ.symm_apply_apply, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  · rw [← Circle.exp_arg z, hge, hfe, mul_div_cancel_left₀ _ Real.two_pi_pos.ne',
      τ.apply_symm_apply, mul_div_cancel₀ _ Real.two_pi_pos.ne']

variable {n m : ℕ} {φ : Curves n m → F}

/-- A closed curve that runs along smooth arcs is smooth after a change of parameter. -/
private theorem exists_smooth_circle (hφ : Continuous φ) (hi : ∀ x, ∃ U ∈ 𝓝 x, InjOn φ U)
    (hs : ∀ x ∉ ends n m, ∃ K, IsArcAt K (φ x) ∧ ∀ᶠ z in 𝓝 x, φ z ∈ K) (i : Fin n) :
    ∃ f : Circle ≃ₜ Circle,
      ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t => φ (.inl (i, f (Circle.exp t)))) ∧
      ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => φ (.inl (i, f (Circle.exp t)))) t (1 : ℝ) ≠ 0 := by
  let p : ℝ → Curves n m := fun u => .inl (i, Circle.exp (2 * π * u))
  have hp : Continuous p := continuous_inl.comp (by fun_prop)
  obtain ⟨τ, -, hτ, hsm, hne⟩ := exists_smooth_periodic_parametrisation (g := fun u => φ (p u))
    (hφ.comp hp) (fun u => by simp only [p, mul_add, mul_one, Circle.periodic_exp _]) fun t => by
      obtain ⟨K, hK, h1⟩ := hs (p t) (inl_notMem_ends _)
      obtain ⟨U, hU, h2⟩ := hi (p t)
      refine ⟨K, hK, p ⁻¹' (U ∩ {z | φ z ∈ K}) ∩ Ioo (t - 1 / 2) (t + 1 / 2),
        inter_mem (hp.continuousAt.preimage_mem_nhds (inter_mem hU h1))
          (Ioo_mem_nhds (by linarith) (by linarith)), fun u hu v hv huv => ?_, fun u hu => hu.1.2⟩
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
        (Prod.ext_iff.1 (Sum.inl.inj (h2 hu.1.1 hv.1.1 huv))).2
      have h3 : u = v + k := mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [hk]; ring)
      have h4 : |(k : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [hu.2.1, hu.2.2, hv.2.1, hv.2.2]
      have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
      rw [h3, hk0, Int.cast_zero, add_zero]
  obtain ⟨f, hf⟩ := exists_circle_homeomorph hτ
  have hd : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => t / (2 * π) :=
    (contDiff_id.div_const _).contMDiff
  refine ⟨f, (hsm.comp hd).congr fun t => by simp only [hf, p, Function.comp_apply], fun t => ?_⟩
  have h5 : (fun t => φ (.inl (i, f (Circle.exp t)))) =
      (fun u => φ (p (τ u))) ∘ fun t => t / (2 * π) :=
    funext fun t => by simp only [hf, p, Function.comp_apply]
  rw [h5, mfderiv_comp t (hsm.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))]
  intro h0
  have h6 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t / (2 * π)) t (1 : ℝ) = 1 / (2 * π) := by
    rw [mfderiv_eq_fderiv]
    exact ((hasDerivAt_id t).div_const (2 * π)).deriv
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => φ (p (τ u))) (t / (2 * π))
  have h7 : L (1 / (2 * π)) = 0 := h6 ▸ h0
  refine hne (t / (2 * π)) (ContinuousLinearMap.ext_ring (f := L) (g := 0) ?_)
  rw [← mul_one (1 / (2 * π)), ← smul_eq_mul, map_smul] at h7
  exact (smul_eq_zero.1 h7).resolve_left (one_div_pos.2 Real.two_pi_pos).ne'

/-- An arc that runs along smooth arcs is smooth after a change of parameter, and transverse to the
boundary if it ends there in a smooth arc. -/
private theorem exists_smooth_interval (hφ : Continuous φ) (hi : ∀ x, ∃ U ∈ 𝓝 x, InjOn φ U)
    (hs : ∀ x ∉ ends n m, ∃ K, IsArcAt K (φ x) ∧ ∀ᶠ z in 𝓝 x, φ z ∈ K)
    (he : ∀ x ∈ ends n m, IsEndAt (range φ) (φ x)) (i : Fin m) :
    ∃ f : unitInterval ≃ₜ unitInterval, f 0 = 0 ∧ f 1 = 1 ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t => φ (.inr (i, f (projIcc 0 1 zero_le_one t))))
        (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
        (fun t => φ (.inr (i, f (projIcc 0 1 zero_le_one t)))) (Icc 0 1) t (1 : ℝ) ≠ 0) ∧
      ∀ t ∈ ({0, 1} : Set unitInterval), mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2)
        (fun t => φ (.inr (i, f (projIcc 0 1 zero_le_one t)))) (Icc 0 1) t (1 : ℝ) ∉
          Manifold.boundaryTangentSpace (𝓡∂ 2) (φ (.inr (i, t))) := by
  let p : ℝ → Curves n m := fun t => .inr (i, projIcc 0 1 zero_le_one t)
  have hp : Continuous p := continuous_inr.comp (by fun_prop)
  have hpi : InjOn p (Icc 0 1) := fun u hu v hv huv => by
    have := (Prod.ext_iff.1 (Sum.inr.inj huv)).2
    rwa [projIcc_of_mem _ hu, projIcc_of_mem _ hv, Subtype.mk_eq_mk] at this
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), ∀ l ≤ 𝓝 t, Icc 0 1 ∈ l → ∃ K, IsEndAt K (φ (p t)) ∧
      ∃ O ∈ l, InjOn (fun t => φ (p t)) O ∧ MapsTo (fun t => φ (p t)) O K := fun t ht l hl hI => by
    obtain ⟨U, hU, h2⟩ := hi (p t)
    refine ⟨range φ, he _ ?_, p ⁻¹' U ∩ Icc 0 1,
      inter_mem (hl (hp.continuousAt.preimage_mem_nhds hU)) hI,
      fun u hu v hv huv => hpi hu.2 hv.2 (h2 hu.1 hv.1 huv), fun u _ => mem_range_self _⟩
    rcases ht with rfl | rfl
    exacts [⟨i, Or.inl (by simp [p])⟩, ⟨i, Or.inr (by simp [p])⟩]
  obtain ⟨τ, hτ, hτ0, hτ1, hsm, hne, htr⟩ := SharedLemmasB.exists_smooth_parametrisation
    (g := fun t => φ (p t)) (hφ.comp hp).continuousOn (fun t ht => by
      obtain ⟨K, hK, h1⟩ := hs (p t) (by
        rw [inr_mem_ends, projIcc_of_mem _ (Ioo_subset_Icc_self ht), not_or]
        exact ⟨fun h => ht.1.ne' (congrArg Subtype.val h),
          fun h => ht.2.ne (congrArg Subtype.val h)⟩)
      obtain ⟨U, hU, h2⟩ := hi (p t)
      exact ⟨K, hK, p ⁻¹' (U ∩ {z | φ z ∈ K}) ∩ Icc 0 1,
        inter_mem (hp.continuousAt.preimage_mem_nhds (inter_mem hU h1)) (Icc_mem_nhds ht.1 ht.2),
        fun u hu v hv huv => hpi hu.2 hv.2 (h2 hu.1.1 hv.1.1 huv), fun u hu => hu.1.2⟩)
    (hend 0 (by simp) _ nhdsWithin_le_nhds (Icc_mem_nhdsGE zero_lt_one))
    (hend 1 (by simp) _ nhdsWithin_le_nhds (Icc_mem_nhdsLE zero_lt_one))
  let f : unitInterval ≃ₜ unitInterval := τ.subtype fun x => by
    rw [mem_Icc, mem_Icc, ← hτ.le_iff_le (a := 0), ← hτ.le_iff_le (b := 1), hτ0, hτ1]
  have hf : ∀ t ∈ Icc (0 : ℝ) 1, φ (.inr (i, f (projIcc 0 1 zero_le_one t))) = φ (p (τ t)) :=
    fun t ht => by
      rw [projIcc_of_mem _ ht]
      show _ = φ (.inr (i, projIcc 0 1 zero_le_one (f ⟨t, ht⟩ : ℝ)))
      rw [projIcc_val]
  let L : (ℝ → F) → ℝ → ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun c t =>
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c (Icc 0 1) t
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, L (fun t => φ (.inr (i, f (projIcc 0 1 zero_le_one t)))) t =
      L (fun t => φ (p (τ t))) t := fun t ht => mfderivWithin_congr hf (hf t ht)
  refine ⟨f, Subtype.ext hτ0, Subtype.ext hτ1, hsm.congr hf, fun t ht h0 => hne t ht ?_,
    fun t ht => ?_⟩
  · refine ContinuousLinearMap.ext_ring (f := L (fun t => φ (p (τ t))) t) (g := 0) ?_
    rw [← hd t ht]
    exact h0
  · have ht' : (t : ℝ) ∈ ({0, 1} : Set ℝ) := ht.imp (congrArg Subtype.val) (congrArg Subtype.val)
    have h1 : τ t = t := by rcases ht with rfl | rfl <;> assumption
    have h2 := htr t ht'
    have h3 : p (τ t) = .inr (i, t) := by simp only [p, h1, projIcc_val]
    rw [h3] at h2
    show L _ t 1 ∉ _
    rw [hd t t.2]
    exact h2

/-- If a function vanishes along the curves near a point, its differential vanishes on the
velocity. -/
private theorem apply_velocity_eq_zero (h1 : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (closedCurve φ i))
    (h2 : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (arc φ i) (Icc 0 1)) {x : Curves n m} {p : F}
    (hp : φ x = p) {e : F → ℂ} (he : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) e p) (a : ℂ →L[ℝ] ℝ)
    (h : ∀ᶠ z in 𝓝 x, a (e (φ z)) = 0) :
    a (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) e p (velocity φ x)) = 0 := by
  have key : ∀ {c : ℝ → F} {t : ℝ} {D : Set ℝ}, UniqueDiffWithinAt ℝ D t → t ∈ D → c t = p →
      MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c D t → (∀ᶠ u in 𝓝[D] t, a (e (c u)) = 0) →
      a (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) e p (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c D t (1 : ℝ))) = 0 := by
    rintro c t D hD ht rfl hc h0
    have h3 := a.hasMFDerivAt.comp_hasMFDerivWithinAt t
      (he.hasMFDerivAt.comp_hasMFDerivWithinAt t hc.hasMFDerivWithinAt)
    have h4 : HasFDerivWithinAt (a ∘ e ∘ c) (0 : ℝ →L[ℝ] ℝ) D t :=
      (hasFDerivWithinAt_const (0 : ℝ) t D).congr_of_eventuallyEq h0 (h0.self_of_nhdsWithin ht)
    exact congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (hD.eq h3.hasFDerivWithinAt h4)
  rcases x with ⟨i, z⟩ | ⟨i, t⟩
  · have hc : Continuous fun u : ℝ => (.inl (i, Circle.exp u) : Curves n m) :=
      continuous_inl.comp (by fun_prop)
    have h3 := key uniqueDiffWithinAt_univ (mem_univ (Complex.arg z)) (c := closedCurve φ i)
      (by rw [closedCurve, Circle.exp_arg, hp])
      ((h1 i).mdifferentiableAt (by simp)).mdifferentiableWithinAt (by
        rw [nhdsWithin_univ]
        exact (hc.tendsto' (Complex.arg z) (.inl (i, z)) (by rw [Circle.exp_arg])).eventually h)
    rwa [mfderivWithin_univ] at h3
  · have hc : Continuous fun u : ℝ => (.inr (i, projIcc 0 1 zero_le_one u) : Curves n m) :=
      continuous_inr.comp (by fun_prop)
    exact key (uniqueDiffOn_Icc_zero_one t t.2) t.2 (c := arc φ i) (by rw [arc, projIcc_val, hp])
      ((h2 i t t.2).mdifferentiableWithinAt (by simp))
      (((hc.tendsto' t (.inr (i, t)) (by rw [projIcc_val])).mono_left nhdsWithin_le_nhds).eventually
        h)

/-- Vectors which an injective map carries to the two axes are linearly independent. -/
private theorem linearIndependent_of_axes {E : Type*} [AddCommGroup E] [Module ℝ E] {L : E →ₗ[ℝ] ℂ}
    (hL : Function.Injective L) {v w : E} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : (L v).im = 0 ∧ (L w).re = 0 ∨ (L v).re = 0 ∧ (L w).im = 0) :
    LinearIndependent ℝ ![v, w] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 : s • L v + t • L w = 0 := by rw [← map_smul, ← map_smul, ← map_add, hst, map_zero]
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  have hv' : L v ≠ 0 := (map_ne_zero_iff L hL).2 hv
  have hw' : L w ≠ 0 := (map_ne_zero_iff L hL).2 hw
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Complex.zero_re, Complex.zero_im] at hre him
  rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h3, mul_zero, add_zero] at hre
    rw [h2, mul_zero, zero_add] at him
    exact ⟨(mul_eq_zero.1 hre).resolve_right fun h => hv' (Complex.ext h h2),
      (mul_eq_zero.1 him).resolve_right fun h => hw' (Complex.ext h3 h)⟩
  · rw [h2, mul_zero, zero_add] at hre
    rw [h3, mul_zero, add_zero] at him
    exact ⟨(mul_eq_zero.1 him).resolve_right fun h => hv' (Complex.ext h2 h),
      (mul_eq_zero.1 hre).resolve_right fun h => hw' (Complex.ext h h3)⟩

variable [T2Space F] [IsManifold (𝓡∂ 2) ∞ F]

/-- The curves of a link diagram are immersed circles and intervals whose strands run along smooth
arcs; the two strands of a crossing run along the two axes of a smooth chart. -/
theorem exists_isImmersed_strands (D : SurfaceDiagram B) :
    ∃ (n m : ℕ) (φ : Curves n m → F), IsImmersed (D.carrier ∩ (𝓡∂ 2).boundary F) φ ∧
      range φ = D.carrier ∧ (∀ x ∉ ends n m, ∃ K, IsArcAt K (φ x) ∧ ∀ᶠ z in 𝓝 x, φ z ∈ K) ∧
      ∀ x ∉ ends n m, ∀ y, y ≠ x → φ y = φ x → ∃ e : OpenPartialHomeomorph F ℂ,
        IsSmoothChart 𝓘(ℝ, ℂ) e ∧ φ x ∈ e.source ∧ ((∀ᶠ z in 𝓝 x, (e (φ z)).im = 0) ∧
          (∀ᶠ z in 𝓝 y, (e (φ z)).re = 0) ∨ (∀ᶠ z in 𝓝 x, (e (φ z)).re = 0) ∧
            ∀ᶠ z in 𝓝 y, (e (φ z)).im = 0) := by
  have hK := isCurveDiagram_carrier D
  have hint : ∀ p ∈ D.carrier, p ∉ D.carrier ∩ (𝓡∂ 2).boundary F → ¬ IsEndAt D.carrier p :=
    fun p hp hpM h => hpM ⟨hp, isBoundaryPoint_of_isEndAt h⟩
  obtain ⟨k, C, hC⟩ := exists_crossCharts hK (P := IsSmoothChart 𝓘(ℝ, ℂ)) fun p hp O hO hpO =>
    exists_smooth_crossChart ⟨D.mark p, ((D.local_model p hp.1).resolve_left fun h =>
      not_isCrossing_of_planarAt_line (planarAt_of_isArcAt h) hp).resolve_right
        (hint p hp.1 hp.2.1)⟩ hO hpO
  obtain ⟨n, m, φ, hφ, hr, h1, h2⟩ := C.exists_isImmersed hK
  refine ⟨n, m, φ, hφ, hr, fun x hx => ?_, fun x hx y hyx hxy => ?_⟩
  · have hxK : φ x ∈ D.carrier := hr ▸ mem_range_self x
    have hxM : φ x ∉ D.carrier ∩ (𝓡∂ 2).boundary F := fun h => hx ((hφ.mem_iff x).1 h)
    rcases D.local_model _ hxK with h | h | h
    · exact ⟨_, h, Eventually.of_forall fun z => hr ▸ mem_range_self z⟩
    · obtain ⟨c, hxc, h0⟩ := (C.isCrossing_iff _).1 ⟨hxK, hxM, planarAt_of_isCrossingAt h⟩
      have hev := hφ.continuous.continuousAt.preimage_mem_nhds
        ((C.chart c).open_source.mem_nhds hxc)
      rcases h1 x c hxc with h3 | h3
      · exact ⟨_, isArcAt_im (hC c) hxc h0, inter_mem hev h3⟩
      · exact ⟨_, isArcAt_re (hC c) hxc h0, inter_mem hev h3⟩
    · exact absurd h (hint _ hxK hxM)
  · obtain ⟨c, hxc, -, h3⟩ := h2 x hx y hyx hxy
    exact ⟨C.chart c, hC c, hxc, h3⟩

/-- **The curves of a link diagram.**  The image of a link diagram on a marked surface is the image
of smooth closed curves and arcs in general position. -/
theorem exists_isSmoothImmersed_carrier (D : SurfaceDiagram B) :
    ∃ (n m : ℕ) (φ : Curves n m → F), IsSmoothImmersed φ ∧ range φ = D.carrier := by
  obtain ⟨n, m, φ, hφ, hr, hs, hcr⟩ := exists_isImmersed_strands D
  have hend : ∀ x ∈ ends n m, IsEndAt (range φ) (φ x) := fun x hx => by
    obtain ⟨hK, hb⟩ := (hφ.mem_iff x).2 hx
    have hb' := (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint (φ x)
    rw [hr]
    exact ((D.local_model _ hK).resolve_left fun h => hb'.1 (isInteriorPoint_of_isArcAt h) hb)
      |>.resolve_left fun h => hb'.1 (isInteriorPoint_of_isCrossingAt h) hb
  choose f hf hf' using exists_smooth_circle hφ.continuous hφ.injOn_nhds hs
  choose f' h0 h1 hsm hne htr using exists_smooth_interval hφ.continuous hφ.injOn_nhds hs hend
  let H : Curves n m → Curves n m := Sum.map (fun p => (p.1, f p.1 p.2)) fun p => (p.1, f' p.1 p.2)
  have hHc : Continuous H :=
    (continuous_prod_of_discrete_left.2 fun i =>
      (Continuous.prodMk_right i).comp (f i).continuous).sumMap
    (continuous_prod_of_discrete_left.2 fun i => (Continuous.prodMk_right i).comp (f' i).continuous)
  have hHi : Function.Injective H := by
    rintro (⟨i, z⟩ | ⟨i, z⟩) (⟨j, w⟩ | ⟨j, w⟩) h <;> simp [H] at h ⊢
    · obtain ⟨rfl, h⟩ := h
      exact ⟨rfl, (f i).injective h⟩
    · obtain ⟨rfl, h⟩ := h
      exact ⟨rfl, (f' i).injective h⟩
  have hHs : Function.Surjective H := by
    rintro (⟨i, z⟩ | ⟨i, z⟩)
    exacts [⟨.inl (i, (f i).symm z), by simp [H]⟩, ⟨.inr (i, (f' i).symm z), by simp [H]⟩]
  have hHe : ∀ x, H x ∈ ends n m ↔ x ∈ ends n m := by
    rintro (⟨i, z⟩ | ⟨i, t⟩)
    · exact iff_of_false (inl_notMem_ends _) (inl_notMem_ends _)
    · show .inr (i, f' i t) ∈ ends n m ↔ _
      rw [inr_mem_ends, inr_mem_ends]
      exact or_congr ((f' i).injective.eq_iff' (h0 i)) ((f' i).injective.eq_iff' (h1 i))
  have hb : ∀ x, φ x ∈ (𝓡∂ 2).boundary F ↔ x ∈ ends n m := fun x =>
    ⟨fun h => (hφ.mem_iff x).1 ⟨hr ▸ mem_range_self x, h⟩, fun h => ((hφ.mem_iff x).2 h).2⟩
  have hne' : ∀ x, velocity (φ ∘ H) x ≠ 0 := by
    rintro (⟨i, z⟩ | ⟨i, t⟩)
    exacts [hf' i _, hne i t t.2]
  refine ⟨n, m, φ ∘ H, ⟨hf, hsm, hne', fun x => (hb _).trans (hHe x), ?_, fun x y hxy hφxy => ?_⟩,
    (hHs.range_comp φ).trans hr⟩
  · rintro _ ⟨i, rfl | rfl⟩
    · show _ ∉ Manifold.boundaryTangentSpace (𝓡∂ 2) (φ (.inr (i, f' i 0)))
      rw [h0 i]
      exact htr i 0 (by simp)
    · show _ ∉ Manifold.boundaryTangentSpace (𝓡∂ 2) (φ (.inr (i, f' i 1)))
      rw [h1 i]
      exact htr i 1 (by simp)
  · have hx : H x ∉ ends n m := fun hx => hxy (hHi (hφ.eq_of_isEndAt hx (hend _ hx) hφxy.symm)).symm
    have hyx : H y ≠ H x := fun h => hxy (hHi h).symm
    obtain ⟨e, he, hxe, hax⟩ := hcr (H x) hx (H y) hyx hφxy.symm
    refine ⟨fun h => hx ((hHe x).2 h), ?_, fun z hz => ?_⟩
    · have hd : e.MDifferentiable (𝓡∂ 2) 𝓘(ℝ, ℂ) :=
        ⟨he.1.mdifferentiableOn (by simp), he.2.mdifferentiableOn (by simp)⟩
      have hv := fun (a : ℂ →L[ℝ] ℝ) z (hz : (φ ∘ H) z = φ (H x))
          (h : ∀ᶠ w in 𝓝 (H z), a (e (φ w)) = 0) =>
        apply_velocity_eq_zero hf hsm hz (hd.mdifferentiableAt hxe) a
          (hHc.continuousAt.eventually h)
      refine linearIndependent_of_axes (L := (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) e (φ (H x))).toLinearMap)
        (hd.mfderiv_injective hxe) (hne' x) (hne' y) (hax.imp (fun h => ?_) fun h => ?_)
      exacts [⟨hv Complex.imCLM x rfl h.1, hv Complex.reCLM y hφxy.symm h.2⟩,
        ⟨hv Complex.reCLM x rfl h.1, hv Complex.imCLM y hφxy.symm h.2⟩]
    · exact ((hφ.crossing (H x) hx (H y) hyx hφxy.symm).1 (H z) hz).imp (fun h => hHi h)
        fun h => hHi h

/-- **Link diagrams are smooth curves in general position.**  A subset of a marked surface is the
image of a link diagram exactly if it is the image of smooth closed curves and arcs in general
position, whose ends avoid the marked points and lie on marked boundary components. -/
theorem exists_carrier_eq_iff : (∃ D : SurfaceDiagram B, D.carrier = K) ↔
    ∃ (n m : ℕ) (φ : Curves n m → F), IsSmoothImmersed φ ∧ range φ = K ∧
      ∀ x ∈ ends n m, φ x ∉ B ∧ ∃ b ∈ B, b ∈ connectedComponentIn ((𝓡∂ 2).boundary F) (φ x) := by
  constructor
  · rintro ⟨D, rfl⟩
    obtain ⟨n, m, φ, hφ, hr⟩ := exists_isSmoothImmersed_carrier D
    exact ⟨n, m, φ, hφ, hr, fun x hx =>
      D.end_mem _ (hr ▸ mem_range_self x) ((hφ.mem_boundary_iff x).2 hx)⟩
  · rintro ⟨n, m, φ, hφ, rfl, hB⟩
    exact hφ.exists_carrier_eq hB

end Checks.ImmersedDiagram
