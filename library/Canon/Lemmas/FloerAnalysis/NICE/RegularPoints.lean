/-
Families of tuples given by roots in a disc chart and by moving points outside it.
-/
import Canon.Lemmas.FloerAnalysis.NICE.ModelChart
import Canon.Lemmas.FloerAnalysis.NICE.RegularSlots

/-!
# Families given by roots and points

A family of tuples made of the roots of a moving polynomial, placed by a disc chart, and of
moving points outside the chart is holomorphic when the coefficients and the points are.  A
vector that it does not move moves neither the coefficients nor the points, also at multiple
roots, as both are symmetric functions of the tuple.

## Main results

* `FloerAnalysis.NICE.contMDiffAt_of_points`, `FloerAnalysis.NICE.injective_flatDeriv_of_points`.
-/

noncomputable section

open Set Metric Filter Complex SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.NICE

variable {d n : ℕ}

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A function of the points read from the coordinates of a tuple. -/
theorem coefficients_comp_symm {φ : OpenPartialHomeomorph S ℂ} (g : S → ℂ)
    {x : SymmetricProductSpace S d} (hx : ∀ p ∈ points x, p ∈ φ.source) :
    coefficients (g ∘ φ.symm) (ofCoefficients (fun z => z) (coefficients φ x)) =
      coefficients g x := by
  have h : points (ofCoefficients (fun z => z) (coefficients φ x)) = (points x).map φ := by
    rw [points_ofCoefficients, roots_monicPolynomial_coefficients, Multiset.map_id']
  funext i
  show (((points (ofCoefficients (fun z => z) (coefficients φ x))).map
    fun a => Polynomial.X - Polynomial.C ((g ∘ φ.symm) a)).prod).coeff i = _
  rw [h, Multiset.map_map]
  exact congrArg (fun M : Multiset (Polynomial ℂ) => (Multiset.prod M).coeff _)
    (Multiset.map_congr rfl fun p hp => by
    simp [φ.left_inv (hx p hp)])

omit [RiemannSurface S] in
/-- The symmetric functions of a holomorphic function of the points are analytic in the
coordinates of a tuple. -/
theorem analyticAt_coefficients_comp_symm {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {O : Set S} (hO : IsOpen O) {g : S → ℂ}
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g O) {x : SymmetricProductSpace S d}
    (hsrc : ∀ p ∈ points x, p ∈ φ.source) (hxO : ∀ p ∈ points x, p ∈ O) :
    AnalyticAt ℂ (fun c => coefficients (g ∘ φ.symm) (ofCoefficients (fun z => z) c))
      (coefficients φ x) := by
  set Ω := φ.target ∩ φ.symm ⁻¹' O
  have hΩ : IsOpen Ω := φ.isOpen_inter_preimage_symm hO
  have hgd : DifferentiableOn ℂ (g ∘ φ.symm) Ω := by
    rw [← mdifferentiableOn_iff_differentiableOn]
    exact hg.comp (((contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)).mono
      inter_subset_left) fun _ h => h.2
  refine analyticAt_coefficients_ofCoefficients_of_sum fun j =>
    analyticAt_sum_roots hΩ (hgd.pow j) fun w hw => ?_
  rw [roots_monicPolynomial_coefficients] at hw
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hw
  exact ⟨φ.map_source (hsrc p hp), by rw [mem_preimage, φ.left_inv (hsrc p hp)]; exact hxO p hp⟩

variable [Nonempty S] {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (C : DiscChart S) {W : V → SymmetricProductSpace S d} {e : V → Fin n → ℂ} {q : ι → V → S}
  {v₀ : V} (he : AnalyticAt ℂ e v₀)
  (hin : ∀ z ∈ (monicPolynomial (e v₀)).roots, z ∈ ball (0 : ℂ) 1)
  (hq : ∀ k, ContMDiffAt 𝓘(ℂ, V) 𝓘(ℂ) ω (q k) v₀)
  (hW : ∀ᶠ v in 𝓝 v₀, points (W v) =
    (monicPolynomial (e v)).roots.map C.param + Finset.univ.val.map fun k => q k v)

include he hin hq hW in
omit [RiemannSurface S] [Nonempty S] in
/-- Near the parameter the roots stay in an open set of the disc and the points in open sets. -/
theorem eventually_forall_mem_points {O : Set S} (hO : IsOpen O)
    (h₀ : ∀ p ∈ points (W v₀), p ∈ O) :
    ∀ᶠ v in 𝓝 v₀, (∀ p ∈ points (W v), p ∈ O) ∧
      ∀ z ∈ (monicPolynomial (e v)).roots, z ∈ ball (0 : ℂ) 1 := by
  have hΩ : IsOpen (ball (0 : ℂ) 1 ∩ C.param ⁻¹' O) :=
    isOpen_ball.inter (hO.preimage C.continuous_param)
  have hroots := he.continuousAt.preimage_mem_nhds ((isOpen_setOf_roots_subset hΩ).mem_nhds
    (show e v₀ ∈ _ from fun z hz => ⟨hin z hz, h₀ _ (by
      rw [hW.self_of_nhds]
      exact Multiset.mem_add.2 (Or.inl (Multiset.mem_map_of_mem _ hz)))⟩))
  have hqs : ∀ k, ∀ᶠ v in 𝓝 v₀, q k v ∈ O := fun k =>
    (hq k).continuousAt.preimage_mem_nhds (hO.mem_nhds (h₀ _ (by
      rw [hW.self_of_nhds]
      exact Multiset.mem_add.2 (Or.inr (Multiset.mem_map.2 ⟨k, Finset.mem_univ k, rfl⟩)))))
  filter_upwards [hW, hroots, eventually_all.2 hqs] with v hv hr hqv
  refine ⟨fun p hp => ?_, fun z hz => (hr z hz).1⟩
  rw [hv, Multiset.mem_add] at hp
  rcases hp with hp | hp
  · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hp
    exact (hr z hz).2
  · obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hp
    exact hqv k

include he hin hq hW in
omit [RiemannSurface S] [Nonempty S] in
/-- The coordinates of the family are analytic. -/
theorem analyticAt_coefficients_of_points {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hsrc : ∀ p ∈ points (W v₀), p ∈ φ.source) :
    AnalyticAt ℂ (fun v => coefficients φ (W v)) v₀ := by
  set h : ℂ → ℂ := φ ∘ C.param
  set Ω := ball (0 : ℂ) 1 ∩ C.param ⁻¹' φ.source
  have hΩ : IsOpen Ω := isOpen_ball.inter (φ.open_source.preimage C.continuous_param)
  have hhd : DifferentiableOn ℂ h Ω := by
    rw [← mdifferentiableOn_iff_differentiableOn]
    exact ((contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)).comp
      (C.mdifferentiableOn_param.mono inter_subset_left) fun _ hx => hx.2
  have hA : AnalyticAt ℂ (fun c : Fin n → ℂ => coefficients h (ofCoefficients (fun z => z) c))
      (e v₀) :=
    analyticAt_coefficients_ofCoefficients_of_sum fun j =>
      analyticAt_sum_roots hΩ (hhd.pow j) fun r hr => ⟨hin r hr, hsrc _ (by
        rw [hW.self_of_nhds]
        exact Multiset.mem_add.2 (Or.inl (Multiset.mem_map_of_mem _ hr)))⟩
  have hfac : ∀ k, ContDiffAt ℂ ω (fun v => φ (q k v)) v₀ := fun k =>
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas hφ (hsrc _ (by
      rw [hW.self_of_nhds]
      exact Multiset.mem_add.2 (Or.inr (Multiset.mem_map.2 ⟨k, Finset.mem_univ k, rfl⟩))))).comp v₀
        (hq k))
  have key : (fun v => coefficients φ (W v)) =ᶠ[𝓝 v₀] fun v (i : Fin d) =>
      (monicPolynomial (coefficients h (ofCoefficients (fun z => z) (e v))) *
        ∏ k, (Polynomial.X - Polynomial.C (φ (q k v)))).coeff i := by
    filter_upwards [hW] with v hv
    funext i
    rw [monicPolynomial_coefficients, points_ofCoefficients, Finset.prod_eq_multiset_prod]
    simp only [coefficients, hv, Multiset.map_add, Multiset.prod_add, Multiset.map_map]
    rfl
  refine (ContDiffAt.congr_of_eventuallyEq (contDiffAt_pi.2 fun i => ?_) key).analyticAt
  simp only [Polynomial.coeff_mul]
  refine ContDiffAt.sum fun x _ => ContDiffAt.mul ?_
    (Polynomial.contDiffAt_coeff_prod _ _ (fun k _ j => ?_) _)
  · have hAe : ContDiffAt ℂ ω
        (fun v => coefficients h (ofCoefficients (fun z => z) (e v))) v₀ :=
      (hA.comp he).contDiffAt
    simp only [monicPolynomial, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul]
    exact contDiffAt_const.add (ContDiffAt.sum fun j _ =>
      (contDiffAt_pi.1 hAe j).mul contDiffAt_const)
  · simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    refine contDiffAt_const.sub ?_
    by_cases hj : j = 0
    · simp only [hj, if_true]
      exact hfac k
    · simp only [hj, if_false]
      exact contDiffAt_const

include he hin hq hW in
/-- **A family given by roots and points is holomorphic.** -/
theorem contMDiffAt_of_points : ContMDiffAt 𝓘(ℂ, V) 𝓘(ℂ, Fin d → ℂ) ω W v₀ := by
  obtain ⟨hφ, hsrc⟩ := Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source (W v₀))
  set φ := Classical.choose (exists_mem_maximalAtlas_forall_mem_source (W v₀))
  have hF := analyticAt_coefficients_of_points C he hin hq hW hφ hsrc
  have hev := eventually_forall_mem_points C he hin hq hW φ.open_source hsrc
  refine contMDiffAt_iff_target.2 ⟨?_, contMDiffAt_iff_contDiffAt.2 hF.contDiffAt⟩
  have hcont : ContinuousAt (fun v => (chart φ).symm (coefficients φ (W v))) v₀ :=
    ((chart φ).continuousAt_symm ((chart φ).map_source hsrc)).comp
      (f := fun v => coefficients φ (W v)) hF.continuousAt
  exact hcont.congr_of_eventuallyEq (hev.mono fun v hv => ((chart φ).left_inv hv.1).symm)

variable [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

include he hin hq hW in
/-- **A family given by roots and points moves every vector that moves a coefficient or a
point.** -/
theorem injective_flatDeriv_of_points (hqi : Function.Injective fun k => q k v₀)
    (hout : ∀ k, q k v₀ ∉ C.param '' closedBall 0 1) {ψ : ι → OpenPartialHomeomorph S ℂ}
    (hψ : ∀ k, ψ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hsrcψ : ∀ k, q k v₀ ∈ (ψ k).source)
    (hker : ∀ u, fderiv ℂ e v₀ u = 0 →
      (∀ k, fderiv ℂ (fun v => ψ k (q k v)) v₀ u = 0) → u = 0) :
    Function.Injective (GLUB.flatDeriv W v₀ : V →L[ℝ] (Fin d → ℂ)) := by
  classical
  obtain ⟨hφ, hsrc⟩ := Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source (W v₀))
  set φ := Classical.choose (exists_mem_maximalAtlas_forall_mem_source (W v₀))
  set F := fun v => coefficients φ (W v)
  have hF := analyticAt_coefficients_of_points C he hin hq hW hφ hsrc
  have hFr : DifferentiableAt ℝ F v₀ := hF.differentiableAt.restrictScalars ℝ
  have hflat : (GLUB.flatDeriv W v₀ : V →L[ℝ] (Fin d → ℂ)) = fderiv ℝ F v₀ := by
    have hd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, Fin d → ℂ) W v₀ :=
      mdifferentiableAt_iff_target.2 ⟨(contMDiffAt_of_points C he hin hq hW).continuousAt,
        mdifferentiableAt_iff_differentiableAt.2 hFr⟩
    rw [GLUB.flatDeriv, hd.mfderiv]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, ModelWithCorners.range_eq_univ, fderivWithin_univ, id_eq,
      Function.comp_def]
    rfl
  rw [injective_iff_map_eq_zero]
  intro u hu
  rw [hflat, hF.differentiableAt.fderiv_restrictScalars ℝ] at hu
  have hcard : n + Fintype.card ι = d := by
    have h := congrArg Multiset.card hW.self_of_nhds
    rw [card_points, Multiset.card_add, Multiset.card_map, Multiset.card_map,
      card_roots_monicPolynomial] at h
    simpa using h.symm
  have hK : IsClosed (C.param '' closedBall 0 1) := C.isClosed_image
  -- a symmetric function of the points is constant to first order in the direction `u`
  have kill : ∀ (O : Set S) (g : S → ℂ), IsOpen O → MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g O →
      (∀ p ∈ points (W v₀), p ∈ O) → ∀ (i : Fin d) (X : V → ℂ),
      (fun v => coefficients g (W v) i) =ᶠ[𝓝 v₀] X → fderiv ℂ X v₀ u = 0 := by
    intro O g hO hg hpO i X hX
    set A := fun c => coefficients (g ∘ φ.symm) (ofCoefficients (fun z => z) c) i
    have hA : DifferentiableAt ℂ A (F v₀) :=
      differentiableAt_pi.1 (analyticAt_coefficients_comp_symm hφ hO hg hsrc hpO).differentiableAt i
    have hXA : X =ᶠ[𝓝 v₀] A ∘ F := by
      filter_upwards [hX, eventually_forall_mem_points C he hin hq hW φ.open_source hsrc]
        with v hv hs
      exact hv.symm.trans (congrFun (coefficients_comp_symm g hs.1) i).symm
    rw [hXA.fderiv_eq, fderiv_comp v₀ hA hF.differentiableAt, ContinuousLinearMap.comp_apply,
      show fderiv ℂ F v₀ u = 0 from hu, map_zero]
  have hpts₀ := hW.self_of_nhds
  refine hker u ?_ fun k => ?_
  · -- the coefficients
    set O := C.param '' ball 0 1 ∪ (C.param '' closedBall 0 1)ᶜ
    have hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (C.coordPow 1) O := by
      rintro p (hp | hp)
      · refine ((C.mdifferentiableOn_coord.mdifferentiableAt
          (C.isOpen_image.mem_nhds hp)).congr_of_eventuallyEq ?_).mdifferentiableWithinAt
        filter_upwards [C.isOpen_image.mem_nhds hp] with r hr
        rw [DiscChart.coordPow, if_pos (image_mono ball_subset_closedBall hr), pow_one]
      · refine ((mdifferentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
          ?_).mdifferentiableWithinAt
        filter_upwards [hK.isOpen_compl.mem_nhds hp] with r hr
        rw [DiscChart.coordPow, if_neg hr]
    have hpO : ∀ p ∈ points (W v₀), p ∈ O := fun p hp => by
      rw [hpts₀, Multiset.mem_add] at hp
      rcases hp with hp | hp
      · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hp
        exact Or.inl (mem_image_of_mem _ (hin z hz))
      · obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 hp
        exact Or.inr (hout l)
    have hqout : ∀ l, ∀ᶠ v in 𝓝 v₀, q l v ∉ C.param '' closedBall 0 1 := fun l =>
      (hq l).continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds (hout l))
    refine funext fun i => ?_
    have hi : (i : ℕ) + Fintype.card ι < d := by omega
    have hed : DifferentiableAt ℂ e v₀ := he.differentiableAt
    have hsplit : (fderiv ℂ e v₀ u) i = fderiv ℂ (fun v => e v i) v₀ u := by
      rw [fderiv_apply hed i]; rfl
    rw [hsplit]
    refine kill O _ (C.isOpen_image.union hK.isOpen_compl) hg hpO ⟨_, hi⟩ _ ?_
    filter_upwards [hW, eventually_forall_mem_points C he hin hq hW isOpen_univ
      (fun p _ => mem_univ p), eventually_all.2 hqout] with v hv hball hqv
    have hmap : (points (W v)).map (C.coordPow 1) =
        (monicPolynomial (e v)).roots + Multiset.replicate (Fintype.card ι) 0 := by
      rw [hv, Multiset.map_add, Multiset.map_map, Multiset.map_map,
        Multiset.map_congr rfl fun z hz => (show (C.coordPow 1 ∘ C.param) z = z from
          (C.coordPow_param 1 (ball_subset_closedBall (hball.2 z hz))).trans (pow_one z)),
        Multiset.map_id']
      refine congrArg _ (Multiset.eq_replicate.2 ⟨by simp, fun b hb => ?_⟩)
      obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 hb
      simp [DiscChart.coordPow, hqv l]
    simp only [coefficients]
    rw [show (fun x => Polynomial.X - Polynomial.C (C.coordPow 1 x)) =
        (fun a => Polynomial.X - Polynomial.C a) ∘ C.coordPow 1 from rfl,
      ← Multiset.map_map, hmap, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.prod_replicate, prod_roots_monicPolynomial, Polynomial.C_0, sub_zero,
      Polynomial.coeff_mul_X_pow, coeff_monicPolynomial]
  · -- a point
    set T := C.param '' closedBall 0 1 ∪ (fun l => q l v₀) '' {l | l ≠ k}
    have hT : IsCompact T := ((isCompact_closedBall (0 : ℂ) 1).image C.continuous_param).union
      (toFinite _).isCompact
    have hkT : Disjoint ({q k v₀} : Set S) T := by
      rw [disjoint_singleton_left]
      rintro (h | ⟨l, hl, h⟩)
      exacts [hout k h, hl (hqi h)]
    obtain ⟨U, U', hU, hU', hkU, hTU', hdisj⟩ :=
      SeparatedNhds.of_isCompact_isCompact isCompact_singleton hT hkT
    set U₁ := U ∩ (ψ k).source
    have hU₁ : IsOpen U₁ := hU.inter (ψ k).open_source
    have hk₁ : q k v₀ ∈ U₁ := ⟨hkU rfl, hsrcψ k⟩
    set g := U₁.piecewise (ψ k) fun _ => 0
    have hg₀ : ∀ p ∈ U', g p = 0 := fun p hp =>
      piecewise_eq_of_notMem _ _ _ fun h => disjoint_left.1 hdisj h.1 hp
    have hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (U₁ ∪ U') := by
      rintro p (hp | hp)
      · refine ((((contMDiffOn_of_mem_maximalAtlas (hψ k)).mdifferentiableOn
          (by simp)).mdifferentiableAt ((ψ k).open_source.mem_nhds hp.2)).congr_of_eventuallyEq
            ?_).mdifferentiableWithinAt
        filter_upwards [hU₁.mem_nhds hp] with r hr
        exact piecewise_eq_of_mem _ _ _ hr
      · refine ((mdifferentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
          ?_).mdifferentiableWithinAt
        filter_upwards [hU'.mem_nhds hp] with r hr
        exact hg₀ r hr
    have hpO : ∀ p ∈ points (W v₀), p ∈ U₁ ∪ U' := fun p hp => by
      rw [hpts₀, Multiset.mem_add] at hp
      rcases hp with hp | hp
      · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hp
        exact Or.inr (hTU' (Or.inl ⟨z, ball_subset_closedBall (hin z hz), rfl⟩))
      · obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 hp
        by_cases hl : l = k
        · exact Or.inl (hl ▸ hk₁)
        · exact Or.inr (hTU' (Or.inr ⟨l, hl, rfl⟩))
    have hd : 0 < d := by
      have := Fintype.card_pos_iff.2 ⟨k⟩
      omega
    have hothers : ∀ l, l ≠ k → ∀ᶠ v in 𝓝 v₀, g (q l v) = 0 := fun l hl =>
      (show ∀ᶠ v in 𝓝 v₀, q l v ∈ U' from (hq l).continuousAt.preimage_mem_nhds
        (hU'.mem_nhds (hTU' (Or.inr ⟨l, hl, rfl⟩)))).mono fun v hv => hg₀ _ hv
    have hkill := kill _ _ (hU₁.union hU') hg hpO ⟨d - 1, by omega⟩ (fun v => -ψ k (q k v)) ?_
    · simpa using hkill
    filter_upwards [hW, eventually_forall_mem_points C he hin hq hW isOpen_univ
      (fun p _ => mem_univ p), (hq k).continuousAt.preimage_mem_nhds (hU₁.mem_nhds hk₁),
      eventually_all.2 fun l => eventually_imp_distrib_left.2 (hothers l)] with v hv hball hkv hlv
    have hroot : ∀ z ∈ (monicPolynomial (e v)).roots, g (C.param z) = 0 := fun z hz =>
      hg₀ _ (hTU' (Or.inl ⟨z, ball_subset_closedBall (hball.2 z hz), rfl⟩))
    have hl : ((Finset.univ.erase k).val.map fun l => Polynomial.X - Polynomial.C (g (q l v))) =
        Multiset.replicate (Fintype.card ι - 1) Polynomial.X := by
      refine Multiset.eq_replicate.2 ⟨by simp, fun b hb => ?_⟩
      obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.1 hb
      simp [hlv l (Finset.ne_of_mem_erase hl)]
    have hr : ((monicPolynomial (e v)).roots.map fun z =>
        Polynomial.X - Polynomial.C (g (C.param z))) = Multiset.replicate n Polynomial.X := by
      refine Multiset.eq_replicate.2 ⟨by simp [card_roots_monicPolynomial], fun b hb => ?_⟩
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hb
      simp [hroot z hz]
    have hprod : ((points (W v)).map fun p => Polynomial.X - Polynomial.C (g p)).prod =
        (Polynomial.X - Polynomial.C (ψ k (q k v))) * Polynomial.X ^ (d - 1) := by
      rw [hv, Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_map]
      change ((monicPolynomial (e v)).roots.map fun z =>
          Polynomial.X - Polynomial.C (g (C.param z))).prod *
        ∏ l, (Polynomial.X - Polynomial.C (g (q l v))) = _
      rw [hr, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Finset.prod_eq_multiset_prod, hl,
        Multiset.prod_replicate, Multiset.prod_replicate,
        show g (q k v) = ψ k (q k v) from piecewise_eq_of_mem _ _ _ hkv, mul_left_comm, ← pow_add]
      congr 2
      have := Fintype.card_pos_iff.2 ⟨k⟩
      omega
    simp only [coefficients, hprod]
    simp [Polynomial.coeff_mul_X_pow']

end FloerAnalysis.NICE
