/-
Limits of holomorphic bare maps whose structures converge in the mean of the area.
-/
import Canon.Lemmas.BareCurves.CoordinateArea
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.BareCurves.LimitEquation
import Canon.Lemmas.BareCurves.MeanInterior

/-!
# The limit equation for structures that converge in the mean

Bare maps that are holomorphic for structures near a tame one tend to a bare map off a finite set.
Their structures need not converge: it is enough that the square of their distance from convergent
ones, integrated over the area, tends to zero.

## Main results

* `BareCurves.exists_forall_isHolomorphicAt_of_tendsto`: the limit is holomorphic inside.
* `BareCurves.isHolomorphic_of_tendsto_mean`: the limit is holomorphic.
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter FloerAnalysis Manifold MeasureTheory Metric
open Set SkeinCount Topology
open TopologicalSpace (Opens)
open scoped ContDiff ENNReal

noncomputable section

namespace BareCurves

/-- The values of maps that tend to `v` are near those of `v`. -/
theorem eventually_forall_toFun_mem {X : Type} [TopologicalSpace X] {L : Set X} {α : Type*}
    {l : Filter α} {v : BareMap L} {P : Finset v.carrier} {u : α → BareMap L}
    {ψ : ∀ k, v.carrier → (u k).carrier}
    (h : Tendsto (fun k => (⟨u k, ψ k⟩ : Σ v' : BareMap L, v.carrier → v'.carrier)) l
      (v.exactApproach P)) {N : Set X} (hN : IsOpen N) (hv : ∀ p, v.toFun p ∈ N) :
    ∀ᶠ k in l, ∀ q, (u k).toFun q ∈ N := by
  filter_upwards [h.eventually (mem_iInf_of_mem univ (mem_iInf_of_mem ⟨isOpen_univ, subset_univ _⟩
    (mem_iInf_of_mem (Prod.snd ⁻¹' N) (mem_iInf_of_mem ⟨hN.preimage continuous_snd, hv⟩
      (mem_principal_self _)))))] with k hk q
  obtain ⟨p, -, hp⟩ := hk.2.2 q (by simp)
  exact hp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X}

/-- Near each point, in a frame of the tangent space, structures near `J` are near to `i`. -/
theorem exists_complexFrame_near (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) {δ : ℕ → ℝ}
    (hδ : ∀ d, 0 < δ d) (x₀ : X) :
    ∃ (d : ℕ) (e : E ≃L[ℝ] (Fin d → ℂ)), ∃ ε > 0, ∀ᶠ x in 𝓝 x₀, ∀ (A : ℝ × ℝ → EndoField E X) (z),
      IsWithin σ J ε x (A z x) (J x) → ∀ y : Fin d → ℂ,
        ‖Complex.I • y - e (chartCoeff (chartAt E x₀) A (z, chartAt E x₀ x) (e.symm y))‖ ≤
          δ d * ‖y‖ := by
  set ψ := chartAt E x₀
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := IsManifold.chart_mem_maximalAtlas x₀
  have hx₀ : x₀ ∈ ψ.source := mem_chart_source E x₀
  let F (y : E) : E →L[ℝ] E := chartCoeff ψ (fun _ => J) (0, y)
  have hF : ContinuousAt F (ψ x₀) := by
    have h := contDiffOn_chartCoeff_of_contMDiffOn (K := fun _ => J) (s := univ) hψ
      (hJ.contMDiff.comp_contMDiffOn (f := fun q : (ℝ × ℝ) × E => ψ.symm q.2)
        ((contMDiffOn_symm_of_mem_maximalAtlas hψ).comp
          (contDiff_snd (E := ℝ × ℝ)).contMDiff.contMDiffOn fun q hq => hq.2))
    have h1 := h.continuousOn.continuousAt (x := ((0 : ℝ × ℝ), ψ x₀))
      ((isOpen_univ.prod ψ.open_target).mem_nhds ⟨mem_univ _, ψ.map_source hx₀⟩)
    exact ContinuousAt.comp (f := fun y : E => ((0 : ℝ × ℝ), y)) h1 (by fun_prop)
  obtain ⟨d, e, he⟩ := GLUA.exists_complexFrame (F (ψ x₀)) (chartCoeff_sq hψ (ψ.map_source hx₀)
    fun v => DFunLike.congr_fun (hJ.comp_self _) v)
  obtain ⟨C, hC⟩ := exists_norm_chartCoeff_sub_le hJ ht hψ hx₀
  set c := ‖(e : E →L[ℝ] (Fin d → ℂ))‖ * ‖(e.symm : (Fin d → ℂ) →L[ℝ] E)‖
  have hc : 0 ≤ c := by positivity
  refine ⟨d, e, δ d / (2 * (c + 1) * (|C| + 1)), div_pos (hδ d) (by positivity), ?_⟩
  filter_upwards [hC, (hF.comp (ψ.continuousAt hx₀)).eventually (Metric.ball_mem_nhds _
    (div_pos (hδ d) (by positivity : 0 < 2 * (c + 1))))] with x hx hx' A z hA y
  have h1 := hx _ (div_nonneg (hδ d).le (by positivity)) A (fun _ => J) z hA
  set A' : E →L[ℝ] E := chartCoeff ψ A (z, ψ x)
  have h2 : ‖F (ψ x₀) - A'‖ ≤ δ d / (c + 1) := by
    have h3 := norm_sub_le_norm_sub_add_norm_sub (F (ψ x₀)) (F (ψ x)) A'
    rw [norm_sub_rev (F (ψ x)) A'] at h3
    have h6 : ‖F (ψ x₀) - F (ψ x)‖ < δ d / (2 * (c + 1)) :=
      (norm_sub_rev _ _).trans_lt ((dist_eq_norm _ _).symm.trans_lt hx')
    have h4 : C * (δ d / (2 * (c + 1) * (|C| + 1))) ≤ δ d / (2 * (c + 1)) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h5 : 0 ≤ δ d * (2 * (c + 1)) := mul_nonneg (hδ d).le (by positivity)
      nlinarith [le_abs_self C]
    have h5 : δ d / (c + 1) = δ d / (2 * (c + 1)) + δ d / (2 * (c + 1)) := by
      field_simp
      norm_num
    rw [h5]
    exact h3.trans (add_le_add h6.le (h1.trans h4))
  have h3 : Complex.I • y - e (A' (e.symm y)) = e ((F (ψ x₀) - A') (e.symm y)) := by
    rw [sub_apply, map_sub, he, e.apply_symm_apply]
  rw [h3]
  calc _ ≤ ‖(e : E →L[ℝ] (Fin d → ℂ))‖ * (δ d / (c + 1) *
        (‖(e.symm : (Fin d → ℂ) →L[ℝ] E)‖ * ‖y‖)) :=
        ((e : E →L[ℝ] (Fin d → ℂ)).le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.le_of_opNorm_le_of_le _ h2
            ((e.symm : (Fin d → ℂ) →L[ℝ] E).le_opNorm y)) (norm_nonneg _))
    _ = δ d * (c / (c + 1)) * ‖y‖ := by
        simp only [c]
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hδ d).le ?_) (norm_nonneg _)
        exact (div_le_one (by positivity)).2 (by linarith)

/-- In a compact set, too, there are frames in which structures near `J` are near to `i`. -/
theorem exists_forall_complexFrame_near (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J)
    {δ : ℕ → ℝ} (hδ : ∀ d, 0 < δ d) {K : Set X} (hK : IsCompact K) :
    ∃ ε > 0, ∀ x ∈ K, ∃ (x₀ : X) (d : ℕ) (e : E ≃L[ℝ] (Fin d → ℂ)), ∀ᶠ y in 𝓝 x,
      y ∈ (chartAt E x₀).source ∧ ∀ (A : ℝ × ℝ → EndoField E X) z,
        IsWithin σ J ε y (A z y) (J y) → ∀ ζ : Fin d → ℂ,
          ‖Complex.I • ζ - e (chartCoeff (chartAt E x₀) A (z, chartAt E x₀ y) (e.symm ζ))‖ ≤
            δ d * ‖ζ‖ := by
  refine hK.induction_on ⟨1, one_pos, by simp⟩ (fun S T hST ⟨ε, hε, h⟩ => ⟨ε, hε, fun x hx =>
    h x (hST hx)⟩) (fun S T ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩ => ?_) fun x _ => ?_
  · refine ⟨min ε ε', lt_min hε hε', fun x hx => ?_⟩
    rcases hx with hx | hx
    · obtain ⟨x₀, d, e, he⟩ := h x hx
      exact ⟨x₀, d, e, he.mono fun y hy => ⟨hy.1, fun A z hA => hy.2 A z
        (isWithin_mono ht (le_min hε.le hε'.le) (min_le_left _ _) hA)⟩⟩
    · obtain ⟨x₀, d, e, he⟩ := h' x hx
      exact ⟨x₀, d, e, he.mono fun y hy => ⟨hy.1, fun A z hA => hy.2 A z
        (isWithin_mono ht (le_min hε.le hε'.le) (min_le_right _ _) hA)⟩⟩
  · obtain ⟨d, e, ε, hε, he⟩ := exists_complexFrame_near hJ ht hδ x
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (((chartAt E x).open_source.eventually_mem
      (mem_chart_source E x)).and he).eventually_nhds, ε, hε, fun y hy => ⟨x, d, e, hy⟩⟩

/-- Square means that tend to zero. -/
theorem tendsto_eLpNorm_of_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : ℕ → α → ℝ} {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (h : ∀ n, ∫⁻ z, ENNReal.ofReal (a n z ^ 2 * b n z ^ 2) ∂μ ≤ ENNReal.ofReal (c n)) (C : ℝ) :
    Tendsto (fun n => eLpNorm (fun z => C * |a n z| * b n z) 2 μ) atTop (𝓝 0) := by
  have h1 (n : ℕ) : ∫⁻ z, ‖C * |a n z| * b n z‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (C ^ 2 * c n) := by
    calc _ = ∫⁻ z, ENNReal.ofReal (C ^ 2) * ENNReal.ofReal (a n z ^ 2 * b n z ^ 2) ∂μ := by
          refine lintegral_congr fun z => ?_
          rw [← ENNReal.ofReal_mul (by positivity), Real.enorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) two_pos.le, Real.rpow_two, sq_abs, mul_pow,
            mul_pow, sq_abs, mul_assoc]
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
          gcongr
          exact h n
  have h2 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal (hc.const_mul (C ^ 2))) (fun n => zero_le) h1
  have h3 := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0 |>.comp h2
  simpa [eLpNorm_eq_lintegral_rpow_enorm_toReal, Function.comp_def] using h3

/-- A chart near one of its points is equal to a smooth map. -/
theorem exists_contMDiff_eventuallyEq_chart [T2Space X] {e : OpenPartialHomeomorph X E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {x : X} (hx : x ∈ e.source) :
    ∃ w : X → E, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ w ∧ w =ᶠ[𝓝 x] e := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x).mem_iff.1
    (e.open_source.mem_nhds hx)
  refine ⟨fun y => f y • e y, fun y => ?_, f.eventuallyEq_one.mono fun y hy => ?_⟩
  · by_cases hy : y ∈ tsupport f
    · exact f.contMDiff.contMDiffAt.smul ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
        (e.open_source.mem_nhds (hf hy)))
    · refine (contMDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hy] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  · exact (congrArg (· • e y) hy).trans (one_smul ℝ _)

/-- **Limits are holomorphic inside**, also if the structures converge only in the mean. -/
theorem exists_forall_isHolomorphicAt_of_tendsto [T2Space X] (hJ : IsAlmostComplexStructure J)
    (ht : σ.IsTamed J) {K : Set X} (hK : IsCompact K) : ∃ ε > 0, ∀ {α : Type*} {l : Filter α}
      [l.NeBot] {L : Set X} {u : α → BareMap L} {J' J'' : ∀ k, (u k).carrier → EndoField E X}
      {h : ∀ k, (u k).carrier → ℝ} {μ : ∀ k, Measure (u k).carrier},
      (∀ k p x, (J' k p x).comp (J' k p x) =
        -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)) →
      (∀ k p, IsWithin σ J ε ((u k).toFun p) (J' k p ((u k).toFun p)) (J ((u k).toFun p))) →
      (∀ k, (u k).IsHolomorphic (J' k)) → (∀ k, IsAreaMeasure (u k) σ (μ k)) →
      (∀ k, Continuous (h k)) → (∀ k p, IsWithin σ J (h k p) ((u k).toFun p)
        (J' k p ((u k).toFun p)) (J'' k p ((u k).toFun p))) →
      Tendsto (fun k => ∫ p, h k p ^ 2 ∂μ k) l (𝓝 0) →
      ∀ {v : BareMap L} {P : Finset v.carrier} {ψ : ∀ k, v.carrier → (u k).carrier},
        Tendsto (fun k => (⟨u k, ψ k⟩ : Σ v' : BareMap L, v.carrier → v'.carrier)) l
          (v.exactApproach P) →
        (∀ p, v.toFun p ∈ K) → ∀ {J₀ : v.carrier → EndoField E X},
          (∀ p x, (J₀ p x).comp (J₀ p x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)) →
          ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
            (fun q : v.carrier × X => Bundle.TotalSpace.mk'
              (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
              (E →L[ℝ] E) q.2 (J₀ q.1 q.2)) →
          (∀ p, IsWithin σ J ε (v.toFun p) (J₀ p (v.toFun p)) (J (v.toFun p))) →
          (∀ O, IsOpen O → ↑P ⊆ O → ∀ δ > 0, ∀ᶠ k in l, ∀ p ∉ O,
            let x := (u k).toFun (ψ k p)
            IsWithin σ J δ x (J'' k (ψ k p) x) (J₀ p x)) →
          ∀ p ∈ (𝓡∂ 2).interior v.carrier, p ∉ P → IsHolomorphicAt v.toFun J₀ p := by
  choose δ hδ0 hδ using exists_forall_contDiffOn_of_tendsto E
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  obtain ⟨M, hM, hMK⟩ := exists_forall_abs_le σ hJ ht (contMDiff_const (c := (0 : ℝ))) hK'
  obtain ⟨ε₁, hε₁, hframe⟩ := exists_forall_complexFrame_near hJ ht hδ0 hK
  have hε₂ : 0 < 1 / (2 * (M + 1)) := by positivity
  refine ⟨min ε₁ (1 / (2 * (M + 1))), lt_min hε₁ hε₂, fun {α l _ L u J' J'' h μ} hJ' hwi hu hμ hh
    hhJ hmean {v P ψ} hψ hvK {J₀} hJ₀ hJ₀' hJ₀w hc p hp hpP => ?_⟩
  obtain ⟨x₀, d, e, hfr⟩ := hframe _ (hvK p)
  set e₀ := chartAt E x₀
  have he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := IsManifold.chart_mem_maximalAtlas x₀
  have hpe : v.toFun p ∈ e₀.source := hfr.self_of_nhds.1
  obtain ⟨w, hw, hwe⟩ := exists_contMDiff_eventuallyEq_chart he₀ hpe
  obtain ⟨B, hB, hBK⟩ := exists_forall_abs_le σ hJ ht hw hK'
  obtain ⟨C, hC⟩ := exists_norm_chartCoeff_sub_le hJ ht he₀ hpe
  obtain ⟨N, hN, hNo, hpN⟩ := mem_nhds_iff.1 ((hfr.and (hC.and hwe.eventually_nhds)))
  set c := chartAt (EuclideanHalfSpace 2) p with hcp
  have hca : c ∈ atlas (EuclideanHalfSpace 2) v.carrier := chart_mem_atlas _ p
  -- a disc round the point
  obtain ⟨z₀, hz₀c, hz₀⟩ := exists_edgePoint_eq (mem_chart_source (EuclideanHalfSpace 2) p)
  have hz₀0 : 0 < z₀.1 := (edgePoint_mem_interior_iff hca hz₀c).1 (hz₀ ▸ hp)
  set D : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ ofComplex ⟨-z.2, z.1⟩ ∈ c.target}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_fst).inter
    (c.open_target.preimage continuous_edge)
  have hDc : ContinuousOn (edgePoint c) D := fun z hz =>
    (continuousAt_edgePoint ⟨hz.1.le, hz.2⟩).continuousWithinAt
  obtain ⟨r, hr, hrD⟩ := nhds_basis_closedBall.mem_iff.1 ((hDc.isOpen_inter_preimage hD
    (P.finite_toSet.isClosed.isOpen_compl.inter (hNo.preimage v.continuous_toFun))).mem_nhds
      ⟨⟨hz₀0, hz₀c.2⟩, by rw [mem_preimage, hz₀]; exact ⟨hpP, hpN⟩⟩)
  set Q := edgePoint c '' closedBall z₀ r
  have hQ : IsClosed Q := ((isCompact_closedBall _ _).image_of_continuousOn
    (hDc.mono (hrD.trans inter_subset_left))).isClosed
  have hQP : ∀ p ∈ Q, p ∉ P := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hrD hz).2.1
  have hQN : MapsTo v.toFun Q N := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hrD hz).2.2
  have hb : ∀ z ∈ ball z₀ r, z ∈ D ∧ edgePoint c z ∈ Q := fun z hz =>
    ⟨(hrD (ball_subset_closedBall hz)).1, z, ball_subset_closedBall hz, rfl⟩
  have hQ' : IsOpen Qᶜ ∧ ↑P ⊆ Qᶜ := ⟨hQ.isOpen_compl, fun p hp hpQ => hQP p hpQ hp⟩
  -- a sequence of near curves
  have h1 (n : ℕ) := (((eventually_isHolomorphic_and_dist_lt hψ hQ hQP hNo (f := e₀)
    (e₀.continuousOn.mono fun x hx => (hN hx).1.1) hQN (ε := 1 / (n + 1 : ℝ)) (by positivity)).and
      (hc Qᶜ hQ'.1 hQ'.2 (1 / (n + 1)) (by positivity))).and
        ((hψ.eventually (mem_iInf_of_mem Qᶜ (mem_iInf_of_mem hQ' (mem_iInf_of_mem univ
          (mem_iInf_of_mem ⟨isOpen_univ, fun _ => mem_univ _⟩ (mem_principal_self _)))))).and
            ((eventually_forall_toFun_mem hψ isOpen_interior fun p => hKK' (hvK p)).and
              (hmean.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (n + 1) by positivity)))))).exists
  choose k hk hkO using h1
  choose O hO hOo hOh using fun n => (hkO n).1.1
  rw [compl_compl] at hO
  have hi (n) : InjOn (ψ (k n)) (O n) := fun q hq q' hq' hqq =>
    congrArg Subtype.val ((hOo n).injective (a₁ := ⟨q, hq⟩) (a₂ := ⟨q', hq'⟩) hqq)
  have hpO (n) : p ∈ O n := hO n ⟨z₀, mem_closedBall_self hr.le, hz₀⟩
  let x (n : ℕ) (z : ℝ × ℝ) : X := (u (k n)).toFun (ψ (k n) (edgePoint c z))
  have hxN (n) (z) (hz : z ∈ ball z₀ r) : x n z ∈ N := ((hk n).1.2 _ (hb z hz).2).1
  have h2 (n : ℕ) (z : ℝ × ℝ) (hz : z ∈ ball z₀ r) := equation_edgePoint_comp (hOh n) (hi n)
    (hpO n) he₀ (u (k n)).continuous_toFun (hJ' (k n)) hcp ⟨(hb z hz).1.1.le, (hb z hz).1.2⟩
    (hb z hz).1.1 (hO n (hb z hz).2) ⟨(hu (k n)).1 _, (hu (k n)).2 _⟩ (hN (hxN n z hz)).1.1
  have h3 : ∀ z ∈ ball z₀ r, (z, e₀ (v.toFun (edgePoint c z))) ∈ D ×ˢ e₀.target := fun z hz =>
    ⟨(hb z hz).1, e₀.map_source (hN (hQN (hb z hz).2)).1.1⟩
  have hr2 : closedBall z₀ (r / 2) ⊆ ball z₀ r := closedBall_subset_ball (half_lt_self hr)
  have h4 : TendstoUniformlyOn (fun n z => e₀ (x n z)) (fun z => e₀ (v.toFun (edgePoint c z)))
      atTop (ball z₀ r) := tendstoUniformlyOn_iff.2 fun ε hε => by
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn z
      hz
    exact ((hk n).1.2 _ (hb z hz).2).2.trans hn
  have h5 : ContDiffOn ℝ ∞ (chartCoeff e₀ fun z => J₀ (edgePoint c z)) (D ×ˢ e₀.target) :=
    (contDiffOn_chartCoeff hca he₀ hJ₀').mono fun y hy => ⟨⟨hy.1.1.le, hy.1.2⟩, hy.2⟩
  have h6 : ContinuousOn (fun z => e₀ (v.toFun (edgePoint c z))) (ball z₀ r) :=
    e₀.continuousOn.comp (v.continuous_toFun.comp_continuousOn (hDc.mono fun z hz => (hb z hz).1))
      fun z hz => (hN (hQN (hb z hz).2)).1.1
  have h7 : Tendsto (fun n : ℕ => C * (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  have h8 := tendstoLocallyUniformlyOn_coeff (hD.prod e₀.open_target) h5.continuousOn h6 h3
    h4.tendstoLocallyUniformlyOn (T := fun n z => chartCoeff e₀ (fun z => J'' (k n) (ψ (k n)
      (edgePoint c z))) (z, e₀ (x n z))) h7 fun n z hz => (hN (hxN n z hz)).2.1 _ (by positivity)
        _ _ _ ((hk n).2 _ (not_not_intro (hb z hz).2))
  -- the difference of the structures
  have h9 (n : ℕ) (z : ℝ × ℝ) (hz : z ∈ closedBall z₀ (r / 2)) (ζ : Fin d → ℂ) :
      ‖Complex.I • ζ - e (chartCoeff e₀ (fun z => J' (k n) (ψ (k n) (edgePoint c z)))
        (z, e₀ (x n z)) (e.symm ζ))‖ ≤ δ d * ‖ζ‖ :=
    (hN (hxN n z (hr2 hz))).1.2 (fun z => J' (k n) (ψ (k n) (edgePoint c z))) z
      (isWithin_mono ht (lt_min hε₁ hε₂).le (min_le_left _ _) (hwi _ _)) ζ
  have h10 (z : ℝ × ℝ) (hz : z ∈ closedBall z₀ (r / 2)) (ζ : Fin d → ℂ) :
      ‖Complex.I • ζ - e (chartCoeff e₀ (fun z => J₀ (edgePoint c z))
        (z, e₀ (v.toFun (edgePoint c z))) (e.symm ζ))‖ ≤ δ d * ‖ζ‖ :=
    (hN (hQN (hb z (hr2 hz)).2)).1.2 (fun z => J₀ (edgePoint c z)) z
      (isWithin_mono ht (lt_min hε₁ hε₂).le (min_le_left _ _) (hJ₀w _)) ζ
  let η (n : ℕ) (z : ℝ × ℝ) : ℝ := |C| * |h (k n) (ψ (k n) (edgePoint c z))|
  have hψc (n : ℕ) : ContinuousOn (ψ (k n)) (O n) :=
    continuousOn_iff_continuous_domRestrict.2 (hOo n).continuous
  have h11 (n : ℕ) : ContinuousOn (η n) (closedBall z₀ (r / 2)) :=
    continuousOn_const.mul ((hh (k n)).abs.comp_continuousOn ((hψc n).comp
      (hDc.mono fun z hz => (hb z (hr2 hz)).1) fun z hz => hO n (hb z (hr2 hz)).2))
  have h12 (n : ℕ) (z : ℝ × ℝ) (hz : z ∈ closedBall z₀ (r / 2)) :
      ‖chartCoeff e₀ (fun z => J' (k n) (ψ (k n) (edgePoint c z))) (z, e₀ (x n z)) -
        chartCoeff e₀ (fun z => J'' (k n) (ψ (k n) (edgePoint c z))) (z, e₀ (x n z))‖ ≤ η n z := by
    have h1 : IsWithin σ J |h (k n) (ψ (k n) (edgePoint c z))| (x n z)
        (J' (k n) (ψ (k n) (edgePoint c z)) (x n z))
        (J'' (k n) (ψ (k n) (edgePoint c z)) (x n z)) := fun v => by
      rw [sq_abs]
      exact hhJ _ _ v
    exact ((hN (hxN n z (hr2 hz))).2.1 _ (abs_nonneg _) (fun z => J' (k n) (ψ (k n)
      (edgePoint c z))) (fun z => J'' (k n) (ψ (k n) (edgePoint c z))) z h1).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _))
  have h13 : Tendsto (fun n => eLpNorm (fun z => η n z *
      ‖fderiv ℝ (fun z => e₀ (x n z)) z (0, 1)‖) 2 (volume.restrict (closedBall z₀ (r / 2)))) atTop
        (𝓝 0) := by
    have hε : 0 ≤ min ε₁ (1 / (2 * (M + 1))) := (lt_min hε₁ hε₂).le
    have hεM : min ε₁ (1 / (2 * (M + 1))) ≤ 1 / (2 * (M + 1)) := min_le_right _ _
    have h1 (n : ℕ) : IsTameMap σ (u (k n)) w (10 * B) :=
      isTameMap_of_isHolomorphic σ hJ ht hw hM hB hε (hεM.trans ((div_le_one (by positivity)).2
        (by linarith))) ((mul_le_mul_of_nonneg_right hεM hM).trans (by
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) two_pos]
          linarith)) (hwi (k n)) (hu (k n)) (fun q => (hMK _ (interior_subset ((hkO n).2.1 q))).1)
            fun q => (hBK _ (interior_subset ((hkO n).2.1 q))).2
    have h2 (n : ℕ) (z) (hz : z ∈ closedBall z₀ (r / 2)) :
        fderiv ℝ (fun z => w (x n z)) z = fderiv ℝ (fun z => e₀ (x n z)) z := by
      have h1 : ContinuousOn (x n) (ball z₀ r) := (u (k n)).continuous_toFun.comp_continuousOn
        ((hψc n).comp (hDc.mono fun z hz => (hb z hz).1) fun z hz => hO n (hb z hz).2)
      exact Filter.EventuallyEq.fderiv_eq ((h1.continuousAt (isOpen_ball.mem_nhds
        (hr2 hz))).eventually (hN (hxN n z (hr2 hz))).2.2)
    have h3 : Tendsto (fun n : ℕ => 10 * B * (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (10 * B)
    refine tendsto_eLpNorm_of_lintegral_le (μ := volume.restrict (closedBall z₀ (r / 2)))
      (a := fun n z => h (k n) (ψ (k n) (edgePoint c z)))
      (b := fun n z => ‖fderiv ℝ (fun z => e₀ (x n z)) z (0, 1)‖) h3 (fun n => ?_) |C|
    refine (setLIntegral_congr_fun isClosed_closedBall.measurableSet fun z hz => ?_).trans_le
      (((h1 n).setLIntegral_edgePoint_le hw (by positivity) (hμ (k n)) (hOo n) (hOh n)
        (hpO n) isOpen_ball (isCompact_closedBall _ _) hr2 (fun z hz => ⟨(hb z hz).1.1,
          ⟨(hb z hz).1.1.le, (hb z hz).1.2⟩, hO n (hb z hz).2⟩) (f := fun p => h (k n) p ^ 2)
            ((hh (k n)).pow 2) (fun p => sq_nonneg _) (v := (0, 1)) (by simp)).trans
              (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hkO n).2.2.le (by positivity))))
    rw [← h2 n z hz]
  obtain ⟨r', hr', h14, h15⟩ := hδ d e (half_pos hr) isOpen_ball hr2 (hD.prod e₀.open_target) h5
    (fun y hy => chartCoeff_sq he₀ hy.2 fun v => DFunLike.congr_fun (hJ₀ _ _) v)
    (fun n z hz => ((h2 n z hz).1.of_le (by simp)).contDiffWithinAt)
    (fun n z hz => (h2 n z (hr2 hz)).2) (fun z hz => h3 z (hr2 hz)) (h4.mono hr2) h9 h10
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 h8 _ hr2
      (isCompact_closedBall _ _)) h11 h12 h13
  rw [← hz₀]
  exact (isHolomorphicAt_edgePoint_iff hca he₀ v.continuous_toFun hJ₀ hz₀c hz₀0 (hz₀ ▸ hpe)).2
    ⟨h14.contDiffAt (ball_mem_nhds _ hr'), h15 _ (mem_ball_self hr')⟩

/-- **The limit equation in the mean**: the limit of curves is holomorphic also if their structures
tend to a smooth family only in the mean of the area. -/
theorem isHolomorphic_of_tendsto_mean [T2Space X] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) {i : M → X}
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) {K : Set X} (hK : IsCompact K) :
    ∃ ε > 0, ∀ {α : Type*} (l : Filter α) [l.NeBot] (u : α → BareMap (range i))
      (J' J'' : ∀ k, (u k).carrier → EndoField E X) (h : ∀ k, (u k).carrier → ℝ)
      (μ : ∀ k, Measure (u k).carrier),
      (∀ k p x, (J' k p x).comp (J' k p x) =
        -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)) →
      (∀ k p, IsWithin σ J ε ((u k).toFun p) (J' k p ((u k).toFun p)) (J ((u k).toFun p))) →
      (∀ k p, IsWithin σ J ε ((u k).toFun p) (J'' k p ((u k).toFun p)) (J ((u k).toFun p))) →
      (∀ k, (u k).IsHolomorphic (J' k)) → (∀ k, IsAreaMeasure (u k) σ (μ k)) →
      (∀ k, Continuous (h k)) → (∀ k p, IsWithin σ J (h k p) ((u k).toFun p)
        (J' k p ((u k).toFun p)) (J'' k p ((u k).toFun p))) →
      Tendsto (fun k => ∫ p, h k p ^ 2 ∂μ k) l (𝓝 0) →
      ∀ (v : BareMap (range i)) (P : Finset v.carrier) (ψ : ∀ k, v.carrier → (u k).carrier),
        Tendsto (fun k => (⟨u k, ψ k⟩ : Σ v' : BareMap (range i), v.carrier → v'.carrier)) l
          (v.exactApproach P) →
        (∀ p, v.toFun p ∈ K) →
        ∀ (J₀ : v.carrier → EndoField E X),
          (∀ p x, (J₀ p x).comp (J₀ p x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)) →
          ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
            (fun q : v.carrier × X => Bundle.TotalSpace.mk'
              (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
              (E →L[ℝ] E) q.2 (J₀ q.1 q.2)) →
          (∀ O, IsOpen O → ↑P ⊆ O → ∀ δ > 0, ∀ᶠ k in l, ∀ p ∉ O,
            let x := (u k).toFun (ψ k p)
            IsWithin σ J δ x (J'' k (ψ k p) x) (J₀ p x)) →
          v.IsHolomorphic J₀ := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_pos_of_isWithin hJ ht hK
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_isHolomorphicAt_of_tendsto hJ ht hK
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  refine ⟨min ε₁ ε₂ / 2, half_pos hε, fun l _ u J' J'' h μ hJ' hw hw' hu hμ hh hhJ hmean v P ψ hψ
    hvK J₀ hJ₀ hJ₀' hc => ?_⟩
  have h3 (p : v.carrier) : IsWithin σ J (min ε₁ ε₂) (v.toFun p) (J₀ p (v.toFun p))
      (J (v.toFun p)) := by
    have h4 := isWithin_of_tendsto hJ ht (half_pos hε) hw' hψ hJ₀' hc p
    rwa [mul_div_cancel₀ _ two_ne_zero] at h4
  refine isHolomorphic_of_interior hi hJ₀ hJ₀' (fun p _ => h₁ _ (hvK p) _
    (isWithin_mono ht hε.le (min_le_left _ _) (h3 p))) fun p hp =>
      isHolomorphicAt_of_forall_notMem v.continuous_toFun hJ₀ hJ₀' (P := P) (fun q hq hqP => ?_) hp
  exact h₂ hJ' (fun k p => isWithin_mono ht (half_pos hε).le ((half_le_self hε.le).trans
    (min_le_right _ _)) (hw k p)) hu hμ hh hhJ hmean hψ hvK hJ₀ hJ₀' (fun p => isWithin_mono ht
      hε.le (min_le_right _ _) (h3 p)) hc q hq hqP

end BareCurves
