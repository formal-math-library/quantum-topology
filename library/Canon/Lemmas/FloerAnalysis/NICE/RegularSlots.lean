/-
Maps into a symmetric product given by maps of their slots.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ChartEquation
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Canon.Lemmas.SymmetricProduct.ContinuouslyDifferentiable

/-!
# Slot calculus

A map into a symmetric product of a Riemann surface given by `d` maps into the surface is as
smooth as these are.  Its derivative depends only on their derivatives in charts of the surface,
and near a tuple it is bounded by a multiple of them.

## Main results

* `FloerAnalysis.NICE.contMDiffWithinAt_mk`, `FloerAnalysis.NICE.flatDeriv_mk_apply_eq`.
* `FloerAnalysis.NICE.exists_norm_fderiv_mk_le`: the bound near a tuple.
* `FloerAnalysis.NICE.exists_tangent_curve`: curves in a circle with all multiples of one velocity.
-/

noncomputable section

open Set Metric Filter Complex SymmetricProductSpace HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.NICE

variable {d : ℕ}

/-- The lower coefficients of the monic polynomial with given roots are analytic in the roots. -/
theorem contDiff_coefficients_id_mk {r : ℕ∞ω} :
    ContDiff ℂ r fun w : Fin d → ℂ => coefficients (fun z : ℂ => z) (mk w) := by
  refine contDiff_iff_contDiffAt.2 fun w => contDiffAt_pi.2 fun i => ?_
  simp only [coefficients_mk]
  refine Polynomial.contDiffAt_coeff_prod _ _ (fun k _ j => ?_) _
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  refine contDiffAt_const.sub ?_
  by_cases hj : j = 0
  · simp only [hj, if_true]
    exact contDiffAt_apply (𝕜 := ℂ) (E := ℂ) k _
  · simp only [hj, if_false]
    exact contDiffAt_const

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The coordinates of a tuple of points are the coefficients of its coordinates. -/
theorem coefficients_mk_eq (φ : S → ℂ) (p : Fin d → S) :
    coefficients φ (mk p) = coefficients (fun z : ℂ => z) (mk fun k => φ (p k)) := by
  funext i
  simp only [coefficients_mk]

omit [RiemannSurface S] in
/-- A change of charts is real smooth at a point of both domains. -/
theorem contDiffAt_transition {ψ φ : OpenPartialHomeomorph S ℂ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    {x : S} (hxψ : x ∈ ψ.source) (hxφ : x ∈ φ.source) :
    ContDiffAt ℝ ∞ (fun z => φ (ψ.symm z)) (ψ x) := by
  have hcomp := (contDiffGroupoid ω 𝓘(ℂ)).compatible_of_mem_maximalAtlas hψ hφ
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hcomp
  have h1 : ContDiffOn ℂ ω (φ ∘ ψ.symm) (ψ.symm ≫ₕ φ).source := by
    simpa [contDiffPregroupoid, Function.comp_def] using hcomp.1
  exact ((h1.contDiffAt ((ψ.symm ≫ₕ φ).open_source.mem_nhds
    ⟨ψ.map_source hxψ, show ψ.symm (ψ x) ∈ φ.source by rwa [ψ.left_inv hxψ]⟩)).restrict_scalars
      ℝ).of_le le_top

/-- A holomorphic chart is real smooth. -/
theorem contMDiffAt_real_chart {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {x : S} (hx : x ∈ φ.source) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ x := by
  refine contMDiffAt_iff.2 ⟨φ.continuousAt hx, ContDiffAt.contDiffWithinAt ?_⟩
  simpa [Function.comp_def, chartAt_self_eq] using contDiffAt_transition
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x) hφ (mem_chart_source ℂ x) hx

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A map that is differentiable is so in every holomorphic chart. -/
theorem differentiableAt_chart_comp {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {f : G → S} {a : G}
    (hf : MDifferentiableAt 𝓘(ℝ, G) 𝓘(ℝ, ℂ) f a) (ha : f a ∈ φ.source) :
    DifferentiableAt ℝ (fun b => φ (f b)) a :=
  mdifferentiableAt_iff_differentiableAt.1
    (((contMDiffAt_real_chart hφ ha).mdifferentiableAt (by simp)).comp a hf)

/-- The derivative in one chart from that in another. -/
theorem fderiv_chart_comp {ψ φ : OpenPartialHomeomorph S ℂ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    {f : G → S} {a : G} (hf : MDifferentiableAt 𝓘(ℝ, G) 𝓘(ℝ, ℂ) f a) (haψ : f a ∈ ψ.source)
    (haφ : f a ∈ φ.source) :
    fderiv ℝ (fun b => φ (f b)) a =
      (fderiv ℝ (fun z => φ (ψ.symm z)) (ψ (f a))).comp (fderiv ℝ (fun b => ψ (f b)) a) := by
  have hev : (fun b => φ (f b)) =ᶠ[𝓝 a] (fun z => φ (ψ.symm z)) ∘ fun b => ψ (f b) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds haψ)] with b hb
    simp [ψ.left_inv hb]
  rw [hev.fderiv_eq]
  exact fderiv_comp a ((contDiffAt_transition hψ hφ haψ haφ).differentiableAt (by simp))
    (differentiableAt_chart_comp hψ hf haψ)

variable [Nonempty S] {g : G → Fin d → S} {a : G} {s : Set G}

/-- A map into a symmetric product with smooth slots is smooth. -/
theorem contMDiffWithinAt_mk
    (hg : ∀ k, ContMDiffWithinAt 𝓘(ℝ, G) 𝓘(ℝ, ℂ) ∞ (fun b => g b k) s a) :
    ContMDiffWithinAt 𝓘(ℝ, G) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun b => (mk (g b) : SymmetricProductSpace S d)) s a := by
  refine contMDiffWithinAt_iff_target.2 ⟨mk.continuous.continuousAt.comp_continuousWithinAt
    (continuousWithinAt_pi.2 fun k => (hg k).continuousWithinAt), ?_⟩
  obtain ⟨hφ, hsrc⟩ :=
    Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source (mk (g a)))
  set φ := Classical.choose (exists_mem_maximalAtlas_forall_mem_source (mk (g a)))
  refine contMDiffWithinAt_iff_contDiffWithinAt.2 ?_
  have hslot : ContDiffWithinAt ℝ ∞ (fun b k => φ (g b k)) s a := contDiffWithinAt_pi.2 fun k =>
    contMDiffWithinAt_iff_contDiffWithinAt.1
      ((contMDiffAt_real_chart hφ (hsrc _ (mem_points_mk.2 ⟨k, rfl⟩))).comp_contMDiffWithinAt a
        (hg k))
  exact (((contDiff_coefficients_id_mk (r := ∞)).restrict_scalars ℝ).contDiffAt
    |>.comp_contDiffWithinAt a hslot).congr_of_eventuallyEq (Eventually.of_forall fun b => coefficients_mk_eq φ (g b))
      (coefficients_mk_eq φ (g a))

/-- A map into a symmetric product with differentiable slots is differentiable. -/
theorem mdifferentiableAt_mk (hg : ∀ k, MDifferentiableAt 𝓘(ℝ, G) 𝓘(ℝ, ℂ) (fun b => g b k) a) :
    MDifferentiableAt 𝓘(ℝ, G) 𝓘(ℝ, Fin d → ℂ)
      (fun b => (mk (g b) : SymmetricProductSpace S d)) a := by
  refine mdifferentiableAt_iff_target.2 ⟨mk.continuous.continuousAt.comp
    (continuousAt_pi.2 fun k => (hg k).continuousAt), ?_⟩
  obtain ⟨hφ, hsrc⟩ :=
    Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source (mk (g a)))
  set φ := Classical.choose (exists_mem_maximalAtlas_forall_mem_source (mk (g a)))
  refine mdifferentiableAt_iff_differentiableAt.2 ?_
  have hslot : DifferentiableAt ℝ (fun b k => φ (g b k)) a := differentiableAt_pi.2 fun k =>
    differentiableAt_chart_comp hφ (hg k) (hsrc _ (mem_points_mk.2 ⟨k, rfl⟩))
  exact ((((contDiff_coefficients_id_mk (r := 1)).restrict_scalars ℝ).differentiable
    one_ne_zero).differentiableAt.comp a hslot).congr_of_eventuallyEq
      (Eventually.of_forall fun b => coefficients_mk_eq φ (g b))

omit [Nonempty S] in
/-- The derivative in coordinates of a map with differentiable slots. -/
theorem fderiv_coefficients_mk {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hsrc : ∀ k, g a k ∈ φ.source)
    (hg : ∀ k, MDifferentiableAt 𝓘(ℝ, G) 𝓘(ℝ, ℂ) (fun b => g b k) a) (u : G) :
    fderiv ℝ (fun b => coefficients φ (mk (g b))) a u =
      fderiv ℝ (fun w : Fin d → ℂ => coefficients (fun z : ℂ => z) (mk w)) (fun k => φ (g a k))
        fun k => fderiv ℝ (fun b => φ (g b k)) a u := by
  have hd : ∀ k, DifferentiableAt ℝ (fun b => φ (g b k)) a := fun k =>
    differentiableAt_chart_comp hφ (hg k) (hsrc k)
  have hw : HasFDerivAt (fun b k => φ (g b k))
      (ContinuousLinearMap.pi fun k => fderiv ℝ (fun b => φ (g b k)) a) a :=
    hasFDerivAt_pi.2 fun k => (hd k).hasFDerivAt
  have h := ((((contDiff_coefficients_id_mk (d := d) (r := 1)).restrict_scalars ℝ).differentiable
    one_ne_zero).differentiableAt (x := fun k => φ (g a k))).hasFDerivAt.comp a hw
  rw [(h.congr_of_eventuallyEq
    (Eventually.of_forall fun b => coefficients_mk_eq φ (g b))).fderiv]
  rfl

/-- The derivative of a map with differentiable slots in the chart at its point. -/
theorem flatDeriv_mk_eq (hg : ∀ k, MDifferentiableAt 𝓘(ℝ, G) 𝓘(ℝ, ℂ) (fun b => g b k) a) :
    (GLUB.flatDeriv (fun b => (mk (g b) : SymmetricProductSpace S d)) a : G →L[ℝ] (Fin d → ℂ)) =
      fderiv ℝ (fun b => extChartAt 𝓘(ℝ, Fin d → ℂ) (mk (g a) : SymmetricProductSpace S d)
        (mk (g b))) a := by
  rw [GLUB.flatDeriv, (mdifferentiableAt_mk hg).mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, ModelWithCorners.range_eq_univ, fderivWithin_univ, id_eq,
    Function.comp_def]

/-- Maps with one tuple as value and with the same velocities of their slots have the same
velocity. -/
theorem flatDeriv_mk_apply_eq {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {g' : G' → Fin d → S} {a' : G'}
    (hg : ∀ k, MDifferentiableAt 𝓘(ℝ, G) 𝓘(ℝ, ℂ) (fun b => g b k) a)
    (hg' : ∀ k, MDifferentiableAt 𝓘(ℝ, G') 𝓘(ℝ, ℂ) (fun b => g' b k) a') (h0 : g a = g' a')
    {u : G} {u' : G'} (hd : ∀ k, ∃ ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, g a k ∈ ψ.source ∧
      fderiv ℝ (fun b => ψ (g b k)) a u = fderiv ℝ (fun b => ψ (g' b k)) a' u') :
    (GLUB.flatDeriv (fun b => (mk (g b) : SymmetricProductSpace S d)) a u : Fin d → ℂ) =
      GLUB.flatDeriv (fun b => (mk (g' b) : SymmetricProductSpace S d)) a' u' := by
  rw [flatDeriv_mk_eq hg, flatDeriv_mk_eq hg', ← h0]
  obtain ⟨hφ, hsrc⟩ :=
    Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source (mk (g a)))
  set φ := Classical.choose (exists_mem_maximalAtlas_forall_mem_source (mk (g a)))
  have hsrc' : ∀ k, g a k ∈ φ.source := fun k => hsrc _ (mem_points_mk.2 ⟨k, rfl⟩)
  change fderiv ℝ (fun b => coefficients φ (mk (g b))) a u =
    fderiv ℝ (fun b => coefficients φ (mk (g' b))) a' u'
  rw [fderiv_coefficients_mk hφ hsrc' hg, fderiv_coefficients_mk hφ (h0 ▸ hsrc') hg', ← h0]
  congr 1
  funext k
  obtain ⟨ψ, hψ, hk, he⟩ := hd k
  rw [fderiv_chart_comp hψ hφ (hg k) hk (hsrc' k),
    fderiv_chart_comp hψ hφ (hg' k) (h0 ▸ hk) (h0 ▸ hsrc' k), ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, he, h0]

variable (G) in
/-- Near a tuple the derivative of a map with differentiable slots is bounded by a multiple of
theirs. -/
theorem exists_norm_fderiv_mk_le {p₀ : Fin d → S} {φ : Fin d → OpenPartialHomeomorph S ℂ}
    (hφ : ∀ k, φ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hsrc : ∀ k, p₀ k ∈ (φ k).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N ∈ 𝓝 p₀, ∀ (g : G → Fin d → S) (a : G), g a ∈ N →
      (∀ k, MDifferentiableAt 𝓘(ℝ, G) 𝓘(ℝ, ℂ) (fun b => g b k) a) → ∀ M : ℝ, 0 ≤ M →
      (∀ k, ‖fderiv ℝ (fun b => φ k (g b k)) a‖ ≤ M) →
        ‖fderiv ℝ (fun b => extChartAt 𝓘(ℝ, Fin d → ℂ) (mk p₀ : SymmetricProductSpace S d)
          (mk (g b))) a‖ ≤ C * M := by
  obtain ⟨hχ, hχsrc⟩ := Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source (mk p₀))
  set χ := Classical.choose (exists_mem_maximalAtlas_forall_mem_source (mk p₀))
  have hχ' : ∀ k, p₀ k ∈ χ.source := fun k => hχsrc _ (mem_points_mk.2 ⟨k, rfl⟩)
  set Ψ : (Fin d → ℂ) → Fin d → ℂ := fun w =>
    coefficients (fun z : ℂ => z) (mk fun k => χ ((φ k).symm (w k)))
  set w₀ : Fin d → ℂ := fun k => φ k (p₀ k)
  have hΨ : ContDiffAt ℝ ∞ Ψ w₀ :=
    ((contDiff_coefficients_id_mk (r := ∞)).restrict_scalars ℝ).contDiffAt.comp w₀
      (contDiffAt_pi.2 fun k => ContDiffAt.comp
        (g := fun z => χ ((φ k).symm z)) (f := fun w : Fin d → ℂ => w k) w₀
        (contDiffAt_transition (hφ k) hχ (hsrc k) (hχ' k))
        (contDiffAt_apply (𝕜 := ℝ) (E := ℂ) k _))
  have hev : ∀ᶠ w in 𝓝 w₀, DifferentiableAt ℝ Ψ w ∧
      ‖fderiv ℝ Ψ w‖ ≤ ‖fderiv ℝ Ψ w₀‖ + 1 := by
    obtain ⟨U, hU, hΨU⟩ := hΨ.contDiffOn (m := 1) (by norm_num) (by simp)
    obtain ⟨O, hOU, hO, hwO⟩ := _root_.mem_nhds_iff.1 hU
    have hc := (hΨU.mono hOU).continuousOn_fderiv_of_isOpen hO le_rfl
    filter_upwards [hO.mem_nhds hwO,
      (hc.continuousAt (hO.mem_nhds hwO)).norm.eventually_le_const (lt_add_one _)] with w hw hle
    exact ⟨((hΨU.mono hOU).differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hw), hle⟩
  refine ⟨‖fderiv ℝ Ψ w₀‖ + 1, by positivity, _,
    inter_mem (eventually_all.2 fun k => (continuous_apply k).continuousAt.preimage_mem_nhds
      (((φ k).open_source.inter χ.open_source).mem_nhds ⟨hsrc k, hχ' k⟩))
      ((continuousAt_pi.2 fun k => ((φ k).continuousAt (hsrc k)).comp_of_eq
        (f := fun p : Fin d → S => p k) (continuous_apply k).continuousAt rfl :
          ContinuousAt (fun (p : Fin d → S) k => φ k (p k)) p₀).preimage_mem_nhds hev),
    fun g a ha hg M hM hbd => ?_⟩
  obtain ⟨hs, hΨd, hle⟩ := ha
  have hd : ∀ k, DifferentiableAt ℝ (fun b => φ k (g b k)) a := fun k =>
    differentiableAt_chart_comp (hφ k) (hg k) (hs k).1
  have heq : (fun b => extChartAt 𝓘(ℝ, Fin d → ℂ) (mk p₀ : SymmetricProductSpace S d) (mk (g b)))
      =ᶠ[𝓝 a] Ψ ∘ fun b k => φ k (g b k) := by
    filter_upwards [eventually_all.2 fun k => (hg k).continuousAt.preimage_mem_nhds
      ((φ k).open_source.mem_nhds (hs k).1)] with b hb
    exact (coefficients_mk_eq χ (g b)).trans (congrArg (coefficients (fun z : ℂ => z) ∘ mk)
      (funext fun k => by simp [(φ k).left_inv (hb k)]))
  rw [heq.fderiv_eq, fderiv_comp a hΨd (differentiableAt_pi.2 hd)]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hle ?_ (norm_nonneg _)
    (by positivity))
  rw [(hasFDerivAt_pi.2 fun k => (hd k).hasFDerivAt).fderiv]
  exact ContinuousLinearMap.opNorm_le_bound _ hM fun v =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
      ((fderiv ℝ (fun b => φ k (g b k)) a).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hbd k) (norm_nonneg v))

omit [Nonempty S] in
/-- Through a point of a closed curve there are curves in it with every real multiple of one
nonzero velocity. -/
theorem exists_tangent_curve {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) {p : Circle}
    (hv : velocity c p ≠ 0) {ψ : OpenPartialHomeomorph S ℂ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hp : c p ∈ ψ.source) :
    ∃ τ : ℂ, τ ≠ 0 ∧ ∀ r : ℝ, ∃ γ : ℝ → S, γ 0 = c p ∧ (∀ ε, γ ε ∈ range c) ∧
      MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ 0 ∧ HasDerivAt (fun ε => ψ (γ ε)) ((r : ℂ) * τ) 0 := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective p
  set x := c (Circle.exp θ)
  set e := chartAt ℂ x
  have hxe : x ∈ e.source := mem_chart_source ℂ x
  obtain ⟨hT, hT0⟩ := differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x) hψ hxe hp
  have hder : HasDerivAt (fun φ : ℝ => ψ (c (Circle.exp φ)))
      (deriv (ψ ∘ e.symm) (e x) * velocity c (Circle.exp θ)) θ := by
    have h := (hT.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq θ
      (hasDerivAt_velocity hc θ) rfl
    refine (h.congr_deriv (by simp [e, mul_comm])).congr_of_eventuallyEq ?_
    filter_upwards [(hc θ).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hxe)] with φ hφ
    exact congrArg ψ (e.left_inv hφ).symm
  refine ⟨_, mul_ne_zero hT0 hv, fun r =>
    ⟨fun ε => c (Circle.exp (θ + r * ε)), by simp [x], fun ε => mem_range_self _,
      ((hc.comp (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ 1 fun ε : ℝ => θ + r * ε))) 0
        ).mdifferentiableAt one_ne_zero, ?_⟩⟩
  have h := hder.scomp_of_eq (h := fun ε : ℝ => θ + r * ε) (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).const_mul r).const_add θ) (by simp)
  simpa [Function.comp_def] using h

end FloerAnalysis.NICE
