/-
Points of a holomorphic triangle at which the structure can be perturbed.
-/
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Coordinates
import Canon.Lemmas.FloerAnalysis.TR.Perturbation
import Canon.Lemmas.FloerAnalysis.TR.UniqueContinuation
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients

/-!
# Free points of a holomorphic polygon

A solution `u` of `du (i v) = J_z (du v)` on a connected open subset of the plane, for a family of
structures depending on the point, is constant if its differential vanishes on a non-empty open
set: by unique continuation the set where it is locally equal to one value is closed.  So a
non-constant polygon has, in every open set of interior points, points where the differential does
not vanish; near an edge in a free part of the boundary these give the perturbations.

## Main results

* `FloerAnalysis.eqOn_const_of_solution`: unique continuation for a constant.
* `FloerAnalysis.exists_isOpen_mfderiv_ne_zero`: points with non-vanishing differential.
* `FloerAnalysis.exists_free_point`: such a point off the ends, with value off a closed set.
-/

open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {U : Set ℂ} {u : ℂ → X}

omit [FiniteDimensional ℝ E] in
/-- In a chart a solution solves the equation of the coefficients. -/
theorem fderiv_chart_equation {z : ℂ} (hu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z)
    (heq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z Complex.I = J z (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (1 : ℂ)))
    {x₀ : X} (hx₀ : u z ∈ (chartAt E x₀).source) :
    fderiv ℝ (extChartAt 𝓘(ℝ, E) x₀ ∘ u) z Complex.I =
      coefficients (fun _ => J z) x₀ (0, extChartAt 𝓘(ℝ, E) x₀ (u z))
        (fderiv ℝ (extChartAt 𝓘(ℝ, E) x₀ ∘ u) z 1) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) (u z) :=
    mdifferentiableAt_extChartAt hx₀
  have h2 := mfderiv_extChartAt_symm_comp hx₀
  have hl : (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ (u z)) = u z :=
    (extChartAt 𝓘(ℝ, E) x₀).left_inv (by rwa [extChartAt_source])
  rw [← mfderiv_eq_fderiv, mfderiv_comp z hc hu]
  show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) (u z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z Complex.I) = _
  rw [heq]
  simp only [coefficients]
  revert h2
  rw [hl]
  intro h2
  exact congrArg (fun w => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) (u z) (J z (u z) w))
    (DFunLike.congr_fun h2 _).symm

/-- **Unique continuation for a constant.**  A solution on a connected open set that is constant
on a non-empty open subset is constant. -/
theorem eqOn_const_of_solution [T2Space X] (hU : IsOpen U) (hc : IsPreconnected U)
    (hJ : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : ℂ × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) (U ×ˢ univ))
    (hsq : ∀ z ∈ U, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), J z x (J z x v) = -v)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u U)
    (heq : ∀ z ∈ U,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z Complex.I = J z (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (1 : ℂ)))
    {O : Set ℂ} (hO : IsOpen O) (hOne : O.Nonempty) (hOU : O ⊆ U) {c : X}
    (hOc : ∀ z ∈ O, u z = c) : ∀ z ∈ U, u z = c := by
  set S := interior {z | u z = c}
  have hsub : U ⊆ S := by
    refine hc.subset_of_closure_inter_subset isOpen_interior ?_ ?_
    · obtain ⟨z, hz⟩ := hOne
      exact ⟨z, hOU hz, mem_interior.2 ⟨O, hOc, hO, hz⟩⟩
    rintro z ⟨hz, hzU⟩
    have hUn := hU.mem_nhds hzU
    have hzc : u z = c := by
      by_contra hne
      obtain ⟨w, hw, hwS⟩ := mem_closure_iff_nhds.1 hz _
        ((hu.continuousOn.continuousAt hUn).eventually_ne hne)
      exact hw (interior_subset (s := {z | u z = c}) hwS)
    set φ := extChartAt 𝓘(ℝ, E) c with hφ
    set g : ℂ → E := fun q => φ (u q) - φ c with hg
    have hsrc : ∀ᶠ q in 𝓝 z, q ∈ U ∧ u q ∈ (chartAt E c).source := by
      refine (eventually_of_mem hUn fun q hq => hq).and
        ((hu.continuousOn.continuousAt hUn).eventually ((chartAt E c).open_source.mem_nhds ?_))
      rw [hzc]
      exact mem_chart_source E c
    have hgs : ∀ q, q ∈ U → u q ∈ (chartAt E c).source → ContDiffAt ℝ ∞ (φ ∘ u) q :=
      fun q hqU hq => contMDiffAt_iff_contDiffAt.1
        ((contMDiffAt_extChartAt' hq).comp q (hu.contMDiffAt (hU.mem_nhds hqU)))
    have hA : ∀ q, q ∈ U → u q ∈ (chartAt E c).source →
        ContDiffAt ℝ 2 (fun q => coefficients (fun _ => J q) c (0, φ (u q))) q := by
      intro q hqU hq
      have hmem : (q, φ (u q)) ∈ U ×ˢ φ.target :=
        ⟨hqU, φ.map_source (by rwa [hφ, extChartAt_source])⟩
      exact (((contDiffOn_coefficients_family hJ c).contDiffAt
        ((hU.prod (isOpen_extChartAt_target c)).mem_nhds hmem)).comp q
        (contDiffAt_id.prodMk (hgs q hqU hq))).of_le (WithTop.coe_le_coe.2 le_top)
    have hev := eventually_zero_of_dbar_le (J := fun q => coefficients (fun _ => J q) c (0, φ (u q)))
      (w := g) (z := z) (C := 0) (hsrc.mono fun q hq => hA q hq.1 hq.2) ?_
      (hsrc.mono fun q hq => ((hgs q hq.1 hq.2).of_le (WithTop.coe_le_coe.2 le_top)).sub
        contDiffAt_const) ?_ (closure_mono (interior_mono fun q hq => ?_) hz)
    · refine mem_interior_iff_mem_nhds.2 ?_
      filter_upwards [hev, hsrc] with q hq hq'
      exact φ.injOn (by rw [hφ, extChartAt_source]; exact hq'.2) (mem_extChartAt_source c)
        (sub_eq_zero.1 hq)
    · filter_upwards [hsrc] with q hq v
      exact TorusChart.coefficients_sq (J := fun _ => J q) (hsq q hq.1)
        (φ.map_source (by rw [hφ, extChartAt_source]; exact hq.2)) v
    · filter_upwards [hsrc] with q hq
      have he := fderiv_chart_equation
        ((hu.contMDiffAt (hU.mem_nhds hq.1)).mdifferentiableAt (by simp)) (heq q hq.1) hq.2
      have hd : fderiv ℝ g q = fderiv ℝ (φ ∘ u) q := fderiv_sub_const _
      have hA2 := TorusChart.coefficients_sq (J := fun _ => J q) (s := 0) (x₀ := c) (hsq q hq.1)
        (φ.map_source (by rw [hφ, extChartAt_source]; exact hq.2)) (fderiv ℝ (φ ∘ u) q 1)
      rw [hd, he, hA2, add_neg_cancel, norm_zero, zero_mul]
    · simp only [mem_ofPred_eq] at hq ⊢
      simp [hg, hq]
  exact fun z hz => interior_subset (s := {z | u z = c}) (hsub hz)

/-- A non-constant solution has non-vanishing differential somewhere in every open set. -/
theorem exists_isOpen_mfderiv_ne_zero [T2Space X] (hU : IsOpen U) (hc : IsPreconnected U)
    (hJ : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : ℂ × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) (U ×ˢ univ))
    (hsq : ∀ z ∈ U, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), J z x (J z x v) = -v)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u U)
    (heq : ∀ z ∈ U,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z Complex.I = J z (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (1 : ℂ)))
    (hne : ∃ z ∈ U, ∃ z' ∈ U, u z ≠ u z') {O : Set ℂ} (hO : IsOpen O) (hOne : O.Nonempty)
    (hOU : O ⊆ U) :
    ∃ z ∈ O, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (1 : ℂ) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨z₀, hz₀⟩ := hOne
  set φ := extChartAt 𝓘(ℝ, E) (u z₀) with hφ
  have hev : ∀ᶠ q in 𝓝 z₀, q ∈ O ∧ u q ∈ (chartAt E (u z₀)).source :=
    (eventually_of_mem (hO.mem_nhds hz₀) fun q hq => hq).and
      ((hu.continuousOn.continuousAt (hU.mem_nhds (hOU hz₀))).eventually
        ((chartAt E (u z₀)).open_source.mem_nhds (mem_chart_source E _)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hd : ∀ q ∈ Metric.ball z₀ r, HasFDerivAt (φ ∘ u) (0 : ℂ →L[ℝ] E) q := by
    intro q hq
    obtain ⟨hqO, hqs⟩ := hball q hq
    have hqU := hOU hqO
    have hm := (hu.contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
    have hφd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (u q) := mdifferentiableAt_extChartAt hqs
    have hdiff : DifferentiableAt ℝ (φ ∘ u) q := (hφd.comp q hm).differentiableAt
    have h1 : fderiv ℝ (φ ∘ u) q 1 = 0 := by
      rw [← mfderiv_eq_fderiv, mfderiv_comp q hφd hm]
      exact (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (u q)) (hcon q hqO)).trans (map_zero _)
    have h2 : fderiv ℝ (φ ∘ u) q Complex.I = 0 := by
      rw [fderiv_chart_equation hm (heq q hqU) hqs, h1, map_zero]
    have h0 : fderiv ℝ (φ ∘ u) q = 0 := by
      ext v
      rw [← Complex.re_add_im v, map_add, show (v.re : ℂ) = v.re • (1 : ℂ) by simp,
        show (v.im : ℂ) * Complex.I = v.im • Complex.I by simp, map_smul, map_smul, h1, h2]
      simp
    exact h0 ▸ hdiff.hasFDerivAt
  have hconst : ∀ q ∈ Metric.ball z₀ r, u q = u z₀ := fun q hq => by
    refine φ.injOn (by rw [hφ, extChartAt_source]; exact (hball q hq).2)
      (mem_extChartAt_source _) ?_
    exact (convex_ball z₀ r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun p hp => (hd p hp).differentiableAt.differentiableWithinAt)
      (fun p hp => ((hd p hp).hasFDerivWithinAt.fderivWithin
        (Metric.isOpen_ball.uniqueDiffWithinAt hp))) hq (Metric.mem_ball_self hr)
  have hall := eqOn_const_of_solution hU hc hJ hsq hu heq Metric.isOpen_ball
    ⟨z₀, Metric.mem_ball_self hr⟩ (fun q hq => hOU (hball q hq).1) hconst
  obtain ⟨z, hz, z', hz', hzz⟩ := hne
  exact hzz ((hall z hz).trans (hall z' hz').symm)

/-- For a map of the closed disc whose value at `1` is off the closed set `C` there is an open set
of interior points that keeps a positive distance from the three ends of size `T`, whose values
are off `C`; if the map is a non-constant solution in the interior it contains a point with
non-vanishing differential. -/
theorem exists_free_point [T2Space X]
    (hJ : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : ℂ × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) (Metric.ball 0 1 ×ˢ univ))
    (hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      J z x (J z x v) = -v)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u (Metric.ball 0 1))
    (huc : ContinuousOn u (Metric.closedBall 0 1))
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z Complex.I = J z (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (1 : ℂ)))
    (hne : ∃ z ∈ Metric.ball (0 : ℂ) 1, ∃ z' ∈ Metric.ball (0 : ℂ) 1, u z ≠ u z')
    {T : ℝ} (hT : 0 < T) {C : Set X} (hC : IsClosed C) (h1 : u 1 ∉ C) :
    ∃ z ∈ Metric.ball (0 : ℂ) 1, u z ∉ C ∧ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z (1 : ℂ) ≠ 0 ∧
      ‖1 + Complex.I * z‖ < Real.exp (Real.pi * T) * ‖1 - Complex.I * z‖ ∧
      ‖1 + Complex.I * (Complex.I * z)‖ <
        Real.exp (Real.pi * T) * ‖1 - Complex.I * (Complex.I * z)‖ ∧
      ‖1 - Complex.I * z‖ < Real.exp (Real.pi * T) * ‖1 + Complex.I * z‖ := by
  have hexp : 1 < Real.exp (Real.pi * T) := Real.one_lt_exp_iff.2 (by positivity)
  set P : Set ℂ := {z | ‖1 + Complex.I * z‖ < Real.exp (Real.pi * T) * ‖1 - Complex.I * z‖ ∧
    ‖1 + Complex.I * (Complex.I * z)‖ <
      Real.exp (Real.pi * T) * ‖1 - Complex.I * (Complex.I * z)‖ ∧
    ‖1 - Complex.I * z‖ < Real.exp (Real.pi * T) * ‖1 + Complex.I * z‖} with hP
  have hlt : ∀ f g : ℂ → ℝ, Continuous f → Continuous g → IsOpen {z | f z < g z} :=
    fun f g hf hg => isOpen_lt hf hg
  have hPo : IsOpen P := by
    rw [hP, ofPred_and, ofPred_and]
    exact (hlt _ _ (by fun_prop) (by fun_prop)).inter
      ((hlt _ _ (by fun_prop) (by fun_prop)).inter (hlt _ _ (by fun_prop) (by fun_prop)))
  have h1P : (1 : ℂ) ∈ P := by
    have ha : ‖1 + Complex.I‖ = ‖1 - Complex.I‖ := by
      simp [Complex.norm_def, Complex.normSq_apply]
    have hb : (0 : ℝ) < ‖1 - Complex.I‖ := norm_pos_iff.2 fun h => by
      simpa using congrArg Complex.re h
    refine ⟨?_, ?_, ?_⟩
    · simpa [ha] using lt_mul_of_one_lt_left hb hexp
    · simp [Real.exp_pos]
    · simpa [ha] using lt_mul_of_one_lt_left hb hexp
  set O := Metric.ball (0 : ℂ) 1 ∩ P ∩ u ⁻¹' Cᶜ with hO
  have hOo : IsOpen O := (hu.continuousOn.mono inter_subset_left).isOpen_inter_preimage
    (Metric.isOpen_ball.inter hPo) hC.isOpen_compl
  have hOne : O.Nonempty := by
    have hev : ∀ᶠ z in 𝓝[Metric.closedBall (0 : ℂ) 1] 1, z ∈ P ∧ u z ∉ C :=
      (eventually_nhdsWithin_of_eventually_nhds (hPo.mem_nhds h1P)).and
        ((huc 1 (by simp)).eventually (hC.isOpen_compl.mem_nhds h1))
    obtain ⟨N, hN, h1N, hsub⟩ := mem_nhdsWithin.1 hev
    have hcl : (1 : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero]; simp
    obtain ⟨z, hzN, hz⟩ := mem_closure_iff_nhds.1 hcl N (hN.mem_nhds h1N)
    have h := hsub ⟨hzN, Metric.ball_subset_closedBall hz⟩
    exact ⟨z, ⟨hz, h.1⟩, h.2⟩
  obtain ⟨z, ⟨⟨hz, hzP⟩, hzC⟩, hd⟩ := exists_isOpen_mfderiv_ne_zero Metric.isOpen_ball
    (convex_ball 0 1).isPreconnected hJ hsq hu heq hne hOo hOne fun z hz => hz.1.1
  exact ⟨z, hz, hzC, hd, hzP⟩

end FloerAnalysis
