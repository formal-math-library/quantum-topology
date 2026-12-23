/-
Orbits of a sheet flow stay on the sheet and end on the rim or at saddles.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.BackwardLimit
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Orbits
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Mathlib.Analysis.ODE.Gronwall

/-!
# Orbits of a sheet flow

As long as it is in the open side, an orbit through the sheet stays on the sheet.  At a zero of
`s` on the rim it touches the side from outside.  An orbit that does not come out of a saddle
meets the rim backwards, where `s < 0`.

## Main results

* `Canon.Sutured.SheetFlow.flow_mem_sheet`
* `Canon.Sutured.SheetFlow.eventually_neg`
* `Canon.Sutured.SheetFlow.exists_rim_backward`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.SheetFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {P : Piece N} {s : N → ℝ}
  {φ : N → ℂ} {θ : ℝ → N → N}

omit [IsManifold (𝓡 3) ∞ N] in
/-- The differential of a function read in a chart. -/
theorem mfderiv_eq_fderiv_comp_symm {u : N → ℝ}
    {e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N) {q : N} (hq : q ∈ e.source)
    (hu : DifferentiableAt ℝ (u ∘ e.symm) (e q)) (w : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u q w : ℝ) =
      fderiv ℝ (u ∘ e.symm) (e q) (mfderiv (𝓡 3) (𝓡 3) e q w) := by
  have hev : u =ᶠ[𝓝 q] (u ∘ e.symm) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hq] with y hy
    simp [e.left_inv hy]
  rw [hev.mfderiv_eq, mfderiv_comp q hu.mdifferentiableAt
    ((contMDiffAt_of_mem_maximalAtlas he hq).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  rfl

omit [IsManifold (𝓡 3) ∞ N] in
/-- A smooth function read in a chart is smooth. -/
theorem contDiffAt_comp_symm {u : N → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    {e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N) {q : N} (hq : q ∈ e.source) :
    ContDiffAt ℝ ∞ (u ∘ e.symm) (e q) :=
  ((hu.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).contDiffAt
    (e.open_target.mem_nhds (e.map_source hq))

variable {X : N → EuclideanSpace ℝ (Fin 3)}

/-- At the start an orbit from a point of the open sheet stays on the sheet. -/
theorem eventually_flow_eq_one_of_tangent (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (htan : ∀ x, 0 ≤ P.height x → φ x = 1 → rateAlong X (fun y => (φ y).im) x = 0)
    (hφ : P.IsSheet φ) (hθ : IsFlowOf θ X) {x : N}
    (hx : 0 < P.height x) (hx1 : φ x = 1) : ∀ᶠ t in 𝓝 (0 : ℝ), φ (θ t x) = 1 := by
  set I : N → ℝ := fun y => (φ y).im
  have hI : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ I := hφ.contMDiff_im
  obtain ⟨e, he, hxe, -, -, hev⟩ := exists_chart_function hI (hφ.regular x hx.le hx1)
  set R := rateAlong X I
  obtain ⟨C, U, hU, hlip⟩ :=
    ((contDiffAt_comp_symm (contMDiff_rateAlong hI hX) he hxe).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  -- where the estimate holds
  set O : Set N := {y | 0 < P.height y ∧ 0 < (φ y).re}
  have hO : IsOpen O := (isOpen_lt continuous_const P.isCompactSide.contMDiff.continuous).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous))
  have hxO : x ∈ O := ⟨hx, by simp [hx1]⟩
  let pr : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p => p - EuclideanSpace.single 0 (p 0)
  have hpr : Continuous pr :=
    continuous_id.sub ((PiLp.continuous_toLp 2 _).comp
      ((continuous_single 0).comp (PiLp.continuous_apply 2 _ 0)))
  have hpx : pr (e x) = e x := by
    simp [pr, show e x 0 = 0 by rw [hev x hxe]; simp [I, hx1]]
  have hV : U ∩ e.target ∩ e.symm ⁻¹' O ∈ 𝓝 (e x) := by
    refine inter_mem (inter_mem hU (e.open_target.mem_nhds (e.map_source hxe))) ?_
    exact (e.continuousAt_symm (e.map_source hxe)).preimage_mem_nhds
      (hO.mem_nhds (by rwa [e.left_inv hxe]))
  have hbound : ∀ᶠ y in 𝓝 x, |R y| ≤ C * |I y| := by
    have h1 : ∀ᶠ y in 𝓝 x, e y ∈ U ∧ pr (e y) ∈ U ∩ e.target ∩ e.symm ⁻¹' O := by
      refine Filter.Eventually.and ((e.continuousAt hxe).preimage_mem_nhds hU) ?_
      exact (hpr.continuousAt.comp (e.continuousAt hxe)).preimage_mem_nhds
        (show U ∩ e.target ∩ e.symm ⁻¹' O ∈ 𝓝 (pr (e x)) by rwa [hpx])
    filter_upwards [e.open_source.mem_nhds hxe, h1] with y hy ⟨hyU, ⟨hpU, hpt⟩, hpO⟩
    set y' := e.symm (pr (e y))
    have hy' : I y' = 0 := by
      rw [← hev y' (e.map_target hpt), e.right_inv hpt]
      simp [pr]
    have hR : R y' = 0 := htan y' hpO.1.le
      (hφ.eq_one_of_im_eq_zero hpO.1.le hy' hpO.2.le)
    have h2 := hlip.dist_le_mul (e y) hyU (pr (e y)) hpU
    rw [comp_apply, comp_apply, e.left_inv hy,
      show rateAlong X I (e.symm (pr (e y))) = 0 from hR, dist_zero_right, Real.norm_eq_abs,
      dist_eq_norm, show e y - pr (e y) = EuclideanSpace.single 0 (e y 0) from sub_sub_cancel _ _,
      PiLp.norm_single, Real.norm_eq_abs, hev y hy] at h2
    exact h2
  have hcont : Continuous fun t => θ t x :=
    hθ.continuous.comp (continuous_id.prodMk continuous_const)
  have hd : ∀ t, HasDerivAt (fun u => I (θ u x)) (R (θ t x)) t := fun t =>
    hθ.hasDerivAt_comp (hI.mdifferentiable (by simp)) x t
  have h0 : θ 0 x = x := hθ.map_zero x
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hcont.tendsto' 0 x h0).eventually (hbound.and (hO.mem_nhds hxO)))
  refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun {t} ht => ?_⟩
  have habs : |t| < δ := by simpa [Real.dist_eq] using ht
  suffices hI0 : I (θ t x) = 0 from
    hφ.eq_one_of_im_eq_zero (hball ht).2.1.le hI0 (hball ht).2.2.le
  have key : ∀ (g g' : ℝ → ℝ) (T : ℝ), 0 ≤ T → (∀ u ∈ Icc 0 T, HasDerivAt g (g' u) u) →
      g 0 = 0 → (∀ u ∈ Icc 0 T, |g' u| ≤ C * |g u|) → g T = 0 := fun g g' T hT hg hg0 hb => by
    have := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := C) (ε := 0)
      (f := g) (f' := g') (a := 0) (b := T)
      (fun u hu => (hg u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hg u (Ico_subset_Icc_self hu)).hasDerivWithinAt) (by simp [hg0])
      (fun u hu => by simpa [Real.norm_eq_abs] using hb u (Ico_subset_Icc_self hu))
      T ⟨hT, le_rfl⟩
    simpa [gronwallBound] using this
  rcases le_total 0 t with htp | htn
  · refine key (fun u => I (θ u x)) (fun u => R (θ u x)) t htp (fun u _ => hd u)
      (by simp [h0, I, hx1]) fun u hu => (hball ?_).1
    simp only [Real.dist_eq, sub_zero]
    rw [abs_of_nonneg hu.1]
    exact (hu.2.trans (le_abs_self t)).trans_lt habs
  · have := key (fun u => I (θ (-u) x)) (fun u => -R (θ (-u) x)) (-t) (neg_nonneg.2 htn)
      (fun u _ => ((hd (-u)).comp u (hasDerivAt_neg u)).congr_deriv (by ring))
      (by simp [h0, I, hx1]) fun u hu => by
        rw [abs_neg]
        refine (hball ?_).1
        simp only [Real.dist_eq, sub_zero, abs_neg]
        rw [abs_of_nonneg hu.1]
        exact (hu.2.trans (neg_le_abs t)).trans_lt habs
    simpa using this

/-- An orbit segment in the open side from a point of the sheet is on the sheet. -/
theorem flow_mem_sheet_of_tangent (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (htan : ∀ x, 0 ≤ P.height x → φ x = 1 → rateAlong X (fun y => (φ y).im) x = 0)
    (hφ : P.IsSheet φ) (hθ : IsFlowOf θ X) {x : N} (hx1 : φ x = 1)
    {t : ℝ} (hseg : ∀ u ∈ uIcc 0 t, 0 < P.height (θ u x)) : φ (θ t x) = 1 := by
  have hc : Continuous fun u => φ (θ u x) :=
    hφ.contMDiff.continuous.comp (hθ.continuous.comp (continuous_id.prodMk continuous_const))
  have hA : IsClosed {u | φ (θ u x) = 1} := isClosed_eq hc continuous_const
  have hsub : uIcc 0 t ⊆ interior {u | φ (θ u x) = 1} := by
    refine isPreconnected_uIcc.subset_left_of_subset_union
      (v := {u | φ (θ u x) = 1}ᶜ) isOpen_interior hA.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) (fun u hu => ?_) ⟨0, left_mem_uIcc, ?_⟩
    · by_cases h1 : φ (θ u x) = 1
      · refine Or.inl (mem_interior_iff_mem_nhds.2 ?_)
        have h2 := eventually_flow_eq_one_of_tangent hX htan hφ hθ (hseg u hu) h1
        have h3 : Tendsto (fun v => v - u) (𝓝 u) (𝓝 0) := by
          have hc0 : Continuous fun v : ℝ => v - u := by fun_prop
          simpa using hc0.tendsto u
        filter_upwards [h3.eventually h2] with v hv
        rwa [← hθ.map_add, sub_add_cancel] at hv
      · exact Or.inr h1
    · refine mem_interior_iff_mem_nhds.2 ?_
      exact eventually_flow_eq_one_of_tangent hX htan hφ hθ
        (by simpa [hθ.map_zero] using hseg 0 left_mem_uIcc) hx1
  exact interior_subset (s := {u | φ (θ u x) = 1}) (hsub right_mem_uIcc)

variable (G : SheetFlow o P.height s φ)

/-- The rate of a function along the field is smooth. -/
theorem contMDiff_rate {u : N → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (rateAlong G.field u) :=
  contMDiff_rateAlong hu G.contMDiff_field

/-- An orbit segment in the open side from a point of the sheet is on the sheet. -/
theorem flow_mem_sheet (hφ : P.IsSheet φ) (hθ : IsFlowOf θ G.field) {x : N} (hx1 : φ x = 1)
    {t : ℝ} (hseg : ∀ u ∈ uIcc 0 t, 0 < P.height (θ u x)) : φ (θ t x) = 1 :=
  flow_mem_sheet_of_tangent G.contMDiff_field G.tangent hφ hθ hx1 hseg

/-- At a zero of `s` on the rim the orbit touches the side from outside. -/
theorem eventually_neg (hφ : P.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hθ : IsFlowOf θ G.field) {q : N} (hq : P.height q = 0) (hq1 : φ q = 1) (hsq : s q = 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), P.height (θ t q) < 0 := by
  have hI := hφ.contMDiff_im
  have hh := P.isCompactSide.contMDiff
  set O : Set N := {y | 0 < (φ y).re}
  have hO : IsOpen O :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)
  obtain ⟨e, he, hqe, -, -, hev⟩ := exists_chart_two_functions hO (by simp [O, hq1]) hh.contMDiffOn
    hI.contMDiffOn (hφ.transverse q hq hq1)
  obtain ⟨c, hc, hr⟩ := G.rate_rim
  set R := rateAlong G.field P.height
  have hRq : R q = 0 := by rw [(hr q hq hq1).2, hsq, mul_zero, neg_zero]
  have hd : ∀ {u : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → rateAlong G.field u q =
      fderiv ℝ (u ∘ e.symm) (e q) (mfderiv (𝓡 3) (𝓡 3) e q (G.field q)) := fun hu =>
    mfderiv_eq_fderiv_comp_symm he hqe
      ((contDiffAt_comp_symm hu he hqe).differentiableAt (by simp)) _
  set v : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) e q (G.field q)
  have hcoord : ∀ {u : N → ℝ} (l : Fin 3), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
      (∀ y ∈ e.source, e y l = u y) → rateAlong G.field u q = v l := fun {u} l hu heq => by
    have h1 : u ∘ e.symm =ᶠ[𝓝 (e q)] EuclideanSpace.proj (𝕜 := ℝ) l := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hqe)] with p hp
      show u (e.symm p) = p l
      rw [← heq _ (e.map_target hp), e.right_inv hp]
    rw [hd hu, h1.fderiv_eq, ContinuousLinearMap.fderiv]
    rfl
  have hv0 : v 0 = 0 := by rw [← hcoord 0 hh fun y hy => (hev y hy).1]; exact hRq
  have hv1 : v 1 = 0 := by
    rw [← hcoord 1 hI fun y hy => (hev y hy).2]
    exact G.tangent q hq.ge hq1
  -- the rate along the rim
  let L : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => e q + t • v
  have hL : HasDerivAt L v 0 := by
    simpa [L] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (e q)
  have hLc : Continuous L := by fun_prop
  have hL0 : L 0 = e q := by simp [L]
  have hrim : ∀ᶠ t in 𝓝 (0 : ℝ), (R ∘ e.symm) (L t) =
      -(c (e.symm (L t)) * (s ∘ e.symm) (L t)) := by
    have h1 : ∀ᶠ p in 𝓝 (e q), p ∈ e.target ∧ e.symm p ∈ O :=
      Filter.Eventually.and (e.open_target.mem_nhds (e.map_source hqe))
        ((e.continuousAt_symm (e.map_source hqe)).preimage_mem_nhds
          (hO.mem_nhds (by simp [O, e.left_inv hqe, hq1])))
    filter_upwards [(hLc.tendsto' 0 _ hL0).eventually h1] with t ⟨ht, htO⟩
    have h2 := hev _ (e.map_target ht)
    rw [e.right_inv ht] at h2
    have h0 : P.height (e.symm (L t)) = 0 := by
      rw [← h2.1]; simp [L, hv0, (hev q hqe).1, hq]
    have h0' : φ (e.symm (L t)) = 1 := hφ.eq_one_of_im_eq_zero h0.ge
      (by rw [← h2.2]; simp [L, hv1, (hev q hqe).2, hq1]) htO.le
    exact (hr _ h0 h0').2
  have hdR : HasDerivAt ((R ∘ e.symm) ∘ L) (rateAlong G.field R q) 0 := by
    rw [hd (G.contMDiff_rate hh)]
    exact ((contDiffAt_comp_symm (G.contMDiff_rate hh) he hqe).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hL hL0.symm
  have hds : HasDerivAt ((s ∘ e.symm) ∘ L) (rateAlong G.field s q) 0 := by
    rw [hd hs]
    exact ((contDiffAt_comp_symm hs he hqe).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hL hL0.symm
  have hcl : Tendsto (fun t => c (e.symm (L t))) (𝓝[≠] 0) (𝓝 (c q)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have h1 := (e.continuousAt_symm (e.map_source hqe)).tendsto
    rw [e.left_inv hqe] at h1
    exact (hc.tendsto q).comp (h1.comp (hLc.tendsto' 0 _ hL0))
  have hval : rateAlong G.field R q = -(c q * rateAlong G.field s q) := by
    refine tendsto_nhds_unique (hasDerivAt_iff_tendsto_slope.1 hdR) ?_
    refine ((hcl.mul (hasDerivAt_iff_tendsto_slope.1 hds)).neg).congr' ?_
    filter_upwards [nhdsWithin_le_nhds hrim] with t ht
    simp only [slope_def_field, comp_apply, hL0, e.left_inv hqe, hRq, hsq] at ht ⊢
    rw [ht]; ring
  have hneg : rateAlong G.field R q < 0 := by
    rw [hval]
    exact neg_lt_zero.2 (mul_pos (hr q hq hq1).1 (G.rate_sign q hq hq1 hsq))
  -- the height along the orbit
  have h2 : HasDerivAt (fun t => R (θ t q)) (rateAlong G.field R q) 0 := by
    have h := hθ.hasDerivAt_comp ((G.contMDiff_rate hh).mdifferentiable (by simp)) q 0
    rwa [hθ.map_zero] at h
  have h1 : ∀ t, HasDerivAt (fun u => P.height (θ u q)) (R (θ t q)) t := fun t =>
    hθ.hasDerivAt_comp (hh.mdifferentiable (by simp)) q t
  have hev' : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ * R (θ t q) < 0 := by
    filter_upwards [h2.tendsto_slope_zero.eventually (eventually_lt_nhds hneg)] with t ht
    simpa [hθ.map_zero, hRq] using ht
  obtain ⟨δ, hδ, hδev⟩ := Metric.mem_nhdsWithin_iff.1 hev'
  refine Metric.mem_nhdsWithin_iff.2 ⟨δ, hδ, fun t ⟨ht, ht0⟩ => ?_⟩
  have hsign : ∀ u, |u| < δ → u ≠ 0 → u⁻¹ * R (θ u q) < 0 := fun u hu hu0 =>
    hδev ⟨by simpa [Real.dist_eq] using hu, hu0⟩
  have htd : |t| < δ := by simpa [Real.dist_eq] using ht
  obtain ⟨ξ, hξ, hslope⟩ : ∃ ξ ∈ uIoo 0 t, R (θ ξ q) * t = P.height (θ t q) := by
    rcases lt_or_gt_of_ne (show t ≠ 0 from ht0) with htn | htp
    · obtain ⟨ξ, hξ, e1⟩ := exists_hasDerivAt_eq_slope _ _ htn
        (fun u _ => (h1 u).continuousAt.continuousWithinAt) fun u _ => h1 u
      refine ⟨ξ, by rwa [uIoo_of_ge htn.le], ?_⟩
      simp only [hθ.map_zero, hq] at e1
      rw [e1]; simp [htn.ne]
    · obtain ⟨ξ, hξ, e1⟩ := exists_hasDerivAt_eq_slope _ _ htp
        (fun u _ => (h1 u).continuousAt.continuousWithinAt) fun u _ => h1 u
      refine ⟨ξ, by rwa [uIoo_of_le htp.le], ?_⟩
      simp only [hθ.map_zero, hq] at e1
      rw [e1]; simp [htp.ne']
  show P.height (θ t q) < 0
  rw [← hslope]
  rcases lt_or_gt_of_ne (show t ≠ 0 from ht0) with htn | htp
  · rw [uIoo_of_ge htn.le] at hξ
    rw [abs_of_neg htn] at htd
    have hs' := hsign ξ (by rw [abs_of_neg hξ.2]; linarith [hξ.1]) hξ.2.ne
    exact mul_neg_of_pos_of_neg (pos_of_mul_neg_right hs' (inv_lt_zero.2 hξ.2).le) htn
  · rw [uIoo_of_le htp.le] at hξ
    rw [abs_of_pos htp] at htd
    have hs' := hsign ξ (by rw [abs_of_pos hξ.1]; linarith [hξ.2]) hξ.1.ne'
    exact mul_neg_of_neg_of_pos (neg_of_mul_neg_right hs' (inv_pos.2 hξ.1).le) htp

/-- A point of the open sheet on no arc out of a saddle meets the rim backwards, where `s < 0`. -/
theorem exists_rim_backward [T2Space N] [CompactSpace N] (hφ : P.IsSheet φ)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hθ : IsFlowOf θ G.field) {x : N} (hx : 0 < P.height x)
    (hx1 : φ x = 1) (hno : ∀ z, x ∉ unstableIn P.height G.field (G.saddle z)) :
    ∃ T < 0, P.height (θ T x) = 0 ∧ φ (θ T x) = 1 ∧ s (θ T x) < 0 ∧
      ∀ u ∈ Ioc T 0, 0 < P.height (θ u x) := by
  have hhc := P.isCompactSide.contMDiff.continuous
  have hoc : Continuous fun t => θ t x :=
    hθ.continuous.comp (continuous_id.prodMk continuous_const)
  have hd : ∀ {u : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → ∀ (y : N) t,
      HasDerivAt (fun r => u (θ r y)) (rateAlong G.field u (θ t y)) t := fun hu y t =>
    hθ.hasDerivAt_comp (hu.mdifferentiable (by simp)) y t
  obtain ⟨t₀, ht₀, hle₀⟩ : ∃ t ≤ (0 : ℝ), P.height (θ t x) ≤ 0 := by
    by_contra! hpos
    have hsheet : ∀ t ≤ (0 : ℝ), φ (θ t x) = 1 := fun t ht =>
      G.flow_mem_sheet hφ hθ hx1 fun u hu => hpos u (by rw [uIcc_of_ge ht] at hu; exact hu.2)
    have hnn : ∀ t, 0 ≤ rateAlong G.field G.height (θ (min t 0) x) := fun t => by
      by_cases hz : θ (min t 0) x ∈ range G.saddle
      · obtain ⟨z, hz⟩ := hz
        rw [← hz, rateAlong, (G.saddle_mem z).2.2]
        exact le_of_eq (map_zero (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G.height _)).symm
      · exact (G.increases _ (hpos _ (min_le_right t 0)).le (hsheet _ (min_le_right t 0)) hz).le
    have hmI : MonotoneOn (fun t => G.height (θ t x)) (Iic 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
        (fun t _ => (hd G.contMDiff_height x t).continuousAt.continuousWithinAt)
        (fun t _ => (hd G.contMDiff_height x t).hasDerivWithinAt)
        fun t ht => by
          have h := hnn t
          rwa [min_eq_left (mem_Iic.1 (interior_subset ht))] at h
    set g : ℝ → ℝ := fun t => G.height (θ (min t 0) x) with hg
    have hm : Monotone g := fun a b hab =>
      hmI (mem_Iic.2 (min_le_right a 0)) (mem_Iic.2 (min_le_right b 0)) (min_le_min_right 0 hab)
    have hbdd : BddBelow (range g) :=
      (isCompact_range G.contMDiff_height.continuous).bddBelow.mono
        (range_comp_subset_range (fun t => θ (min t 0) x) G.height)
    have hL : Tendsto (fun t => G.height (θ t x)) atBot (𝓝 (⨅ t, g t)) :=
      (tendsto_atBot_ciInf hm hbdd).congr'
        ((eventually_le_atBot 0).mono fun t ht => by simp [hg, min_eq_left ht])
    obtain ⟨p, ⟨z, rfl⟩, hp⟩ := exists_tendsto_atBot_of_cluster hoc
      (finite_range G.saddle) fun y hy => by
      have hyu : ∀ u, MapClusterPt (θ u y) atBot (fun t => θ (u + t) x) := fun u => by
        simp only [hθ.map_add]
        exact hy.continuousAt_comp
          (hθ.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
      have hclosed : IsClosed {y | 0 ≤ P.height y ∧ φ y = 1} :=
        (isClosed_le continuous_const hhc).inter
          (isClosed_eq hφ.contMDiff.continuous continuous_const)
      have hside : 0 ≤ P.height y ∧ φ y = 1 := by
        refine hclosed.closure_subset (mem_closure_iff_clusterPt.2
          (ClusterPt.mono hy (le_principal_iff.2 (mem_map.2 ?_))))
        filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
        exact ⟨(hpos t ht).le, hsheet t ht⟩
      have hval : ∀ u, G.height (θ u y) = ⨅ t, g t := fun u =>
        eq_of_nhds_neBot (ClusterPt.mono
          ((hyu u).continuousAt_comp G.contMDiff_height.continuous.continuousAt)
          (hL.comp (tendsto_atBot_add_const_left _ u tendsto_id)))
      by_contra hyz
      have h1 := G.increases y hside.1 hside.2 hyz
      have h2 : HasDerivAt (fun r => G.height (θ r y)) 0 0 := by
        simp only [hval]
        exact hasDerivAt_const _ _
      have h3 := h2.unique (hd G.contMDiff_height y 0)
      rw [hθ.map_zero] at h3
      exact h1.ne h3
    exact hno z (mem_unstableIn_of_flow hθ hpos hp)
  -- the last time outside
  set S := {t : ℝ | t ≤ 0 ∧ P.height (θ t x) ≤ 0}
  have hS : IsClosed S :=
    (isClosed_le continuous_id continuous_const).inter
      (isClosed_le (hhc.comp hoc) continuous_const)
  have hbd : BddAbove S := ⟨0, fun t ht => ht.1⟩
  set T := sSup S
  have hT : T ∈ S := hS.csSup_mem ⟨t₀, ht₀, hle₀⟩ hbd
  have hT0 : T < 0 := hT.1.lt_of_ne fun h0 => by
    have := hT.2
    rw [h0, hθ.map_zero] at this
    exact this.not_gt hx
  have hafter : ∀ u ∈ Ioc T 0, 0 < P.height (θ u x) := fun u hu => by
    by_contra! hle
    exact (le_csSup hbd (show u ∈ S from ⟨hu.2, hle⟩)).not_gt hu.1
  have hnw : (𝓝[Ioc T 0] T).NeBot := left_nhdsWithin_Ioc_neBot hT0
  have hzero : P.height (θ T x) = 0 := hT.2.antisymm <|
    ge_of_tendsto ((hhc.comp hoc).continuousWithinAt (s := Ioc T 0) (x := T))
      (eventually_nhdsWithin_of_forall fun u hu => (hafter u hu).le)
  have hone : φ (θ T x) = 1 := tendsto_nhds_unique
    ((hφ.contMDiff.continuous.comp hoc).continuousWithinAt (s := Ioc T 0) (x := T))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu =>
      (G.flow_mem_sheet hφ hθ hx1 fun r hr => hafter r (by
        rw [uIcc_of_ge hu.2] at hr; exact ⟨hu.1.trans_le hr.1, hr.2⟩)).symm))
  refine ⟨T, hT0, hzero, hone, ?_, hafter⟩
  rcases lt_trichotomy (s (θ T x)) 0 with hlt | heq | hgt
  · exact hlt
  · obtain ⟨u, hu, hu'⟩ := (((G.eventually_neg hφ hs hθ hzero hone heq).filter_mono
      (nhdsWithin_mono (0 : ℝ) fun u (hu : u ∈ Ioi (0 : ℝ)) => ne_of_gt hu)).and
        (Ioo_mem_nhdsGT (neg_pos.2 hT0))).exists
    rw [← hθ.map_add] at hu
    exact absurd (hafter (u + T) ⟨by linarith [hu'.1], by linarith [hu'.2]⟩) hu.not_gt
  · exfalso
    obtain ⟨c, -, hr⟩ := G.rate_rim
    have hneg : rateAlong G.field P.height (θ T x) < 0 := by
      rw [(hr _ hzero hone).2]
      exact neg_lt_zero.2 (mul_pos (hr _ hzero hone).1 hgt)
    obtain ⟨u, hu, hu'⟩ := (((hd P.isCompactSide.contMDiff x T).tendsto_slope_zero_right.eventually
      (eventually_lt_nhds hneg)).and (Ioo_mem_nhdsGT (neg_pos.2 hT0))).exists
    rw [hzero, sub_zero, smul_eq_mul] at hu
    exact absurd (hafter (T + u) ⟨by linarith [hu'.1], by linarith [hu'.2]⟩)
      (neg_of_mul_neg_right hu (inv_pos.2 hu'.1).le).not_gt

end Canon.Sutured.SheetFlow
