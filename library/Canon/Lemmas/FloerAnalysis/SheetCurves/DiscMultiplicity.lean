/-
The points of holomorphic discs in the symmetric product over a point of the surface.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Basic
import Canon.Lemmas.FloerAnalysis.SheetCurves.Crossings
import Canon.Lemmas.FloerAnalysis.SheetCurves.PolynomialOrder
import Canon.Lemmas.FloerAnalysis.SheetCurves.WindingOrders
import Canon.Lemmas.FloerAnalysis.Stab.AppendPointSmooth
import Canon.Lemmas.HeegaardFloer.Positivity
import Canon.Lemmas.HeegaardFloer.StripMap

/-!
# Holomorphic discs over a point of the surface

The winding of a holomorphic disc in the symmetric product about the divisor of a point is the
number of the points of the disc over this point, with multiplicities.

## Main results

* `FloerAnalysis.meetsPlaneAt_count`: the multiplicity at one parameter.
* `FloerAnalysis.HasWindingAt.exists_meetsPlaneAt`: the sum over the disc.
-/

open Complex Filter HeegaardFloer Metric Polynomial Set SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis

/-- The map of the strip onto the disc is a coordinate. -/
theorem analyticAt_stripMap {ζ : ℂ} (hζ : ζ.re ∈ Ioo 0 1) :
    AnalyticAt ℂ stripMap ζ ∧ deriv stripMap ζ ≠ 0 := by
  have h {w : ℂ} (hw : w.re ∈ Ioo 0 1) := exp_pi_I_mul_add_I_ne_zero hw.1.le hw.2.le
  refine ⟨DifferentiableOn.analyticAt (fun w hw =>
    (hasDerivAt_stripMap (h hw)).differentiableAt.differentiableWithinAt)
      ((isOpen_Ioo.preimage continuous_re).mem_nhds hζ), ?_⟩
  rw [(hasDerivAt_stripMap (h hζ)).deriv]
  exact deriv_stripMap_ne_zero (h hζ)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {m : ℕ} {σ₀ : ℂ}
  {z : S}

/-- The multiplicities in another coordinate of the plane. -/
theorem MeetsPlaneAt.comp {N N' : ℂ → S → ℕ∞} {h : ℂ → ℂ} (hN : MeetsPlaneAt N (h σ₀, z) m)
    (hh : AnalyticAt ℂ h σ₀) (hh' : deriv h σ₀ ≠ 0) (hN' : ∀ᶠ σ in 𝓝 σ₀, N (h σ) = N' σ) :
    MeetsPlaneAt N' (σ₀, z) m := by
  obtain ⟨κ, hκ, hz, f, hf, hm, hN⟩ := hN
  have h1 : AnalyticAt ℂ (fun x : ℂ × ℂ => (h x.1, x.2)) (σ₀, κ z) :=
    (AnalyticAt.comp_of_eq hh analyticAt_fst rfl).prod analyticAt_snd
  refine ⟨κ, hκ, hz, fun x => f (h x.1, x.2), hf.comp_of_eq h1 rfl, ?_, ?_⟩
  · rw [← hm]
    exact analyticOrderAt_comp_of_deriv_ne_zero (f := fun σ => f (σ, κ z)) hh hh'
  · filter_upwards [h1.continuousAt.eventually hN,
      (continuous_fst.tendsto (σ₀, κ z)).eventually hN'] with x h2 h3
    rw [← h3, h2]

variable [Nonempty S] {φ : OpenPartialHomeomorph S ℂ} {g : ℕ} {x : SymmetricProductSpace S g}
  {s : ℂ → SymmetricProductSpace S g}

/-- A point and the points of an unordered tuple lie in a chart. -/
theorem exists_chart_points (x : SymmetricProductSpace S g) (z : S) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, z ∈ φ.source ∧ ∀ p ∈ points x, p ∈ φ.source := by
  obtain ⟨φ, hφ, hsub⟩ := IsManifold.exists_mem_maximalAtlas_subset_source (𝕜 := ℂ) (E := ℂ)
    (n := ω) (M := S) (F := insert z {p | p ∈ points x}) ((Multiset.finite_toSet _).insert z)
  exact ⟨φ, hφ, hsub (mem_insert _ _), fun p hp => hsub (mem_insert_of_mem _ hp)⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The roots of the polynomial of an unordered tuple are the points of the tuple. -/
theorem eval_monicPolynomial_eq_zero_iff (hz : z ∈ φ.source) (hx : ∀ p ∈ points x, p ∈ φ.source) :
    (monicPolynomial (coefficients φ x)).eval (φ z) = 0 ↔ z ∈ points x := by
  rw [← mem_roots_monicPolynomial, roots_monicPolynomial_coefficients, Multiset.mem_map]
  exact ⟨fun ⟨p, hp, h⟩ => φ.injOn (hx p hp) hz h ▸ hp, fun h => ⟨z, h, rfl⟩⟩

/-- The coordinates of a holomorphic unordered tuple are holomorphic. -/
theorem analyticAt_coefficients (hs : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω s σ₀)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hsφ : ∀ p ∈ points (s σ₀), p ∈ φ.source) :
    AnalyticAt ℂ (fun σ => coefficients φ (s σ)) σ₀ := by
  have h1 := (contMDiffOn_of_mem_maximalAtlas (n := ω) (I := 𝓘(ℂ, Fin g → ℂ))
    (IsManifold.subset_maximalAtlas (chart_mem_atlas_symmetricProduct hφ))).contMDiffAt
      ((chart φ).open_source.mem_nhds hsφ)
  exact (h1.comp σ₀ hs).contDiffAt.analyticAt

/-- The polynomial of a holomorphic unordered tuple is holomorphic in two variables. -/
theorem analyticAt_eval_monicPolynomial (hs : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω s σ₀)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hsφ : ∀ p ∈ points (s σ₀), p ∈ φ.source) (w : ℂ) :
    AnalyticAt ℂ (fun x : ℂ × ℂ => (monicPolynomial (coefficients φ (s x.1))).eval x.2)
      (σ₀, w) := by
  have hc := analyticAt_pi_iff.1 (analyticAt_coefficients hs hφ hsφ)
  simp only [eval_monicPolynomial]
  exact (analyticAt_snd.pow g).add (Finset.analyticAt_fun_sum _ fun i _ =>
    (AnalyticAt.comp_of_eq (f := Prod.fst) (hc i) analyticAt_fst rfl).mul (analyticAt_snd.pow _))

open Classical in
/-- **The multiplicity of a holomorphic tuple** over a point of the surface is the order of a zero
of the polynomial of the tuple. -/
theorem meetsPlaneAt_count (hs : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω s σ₀)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hz : z ∈ φ.source)
    (hsφ : ∀ p ∈ points (s σ₀), p ∈ φ.source)
    (hm : analyticOrderAt (fun σ => (monicPolynomial (coefficients φ (s σ))).eval (φ z)) σ₀ = m) :
    MeetsPlaneAt (fun σ p => ((points (s σ)).count p : ℕ∞)) (σ₀, z) m := by
  refine ⟨φ, hφ, hz, _, analyticAt_eval_monicPolynomial hs hφ hsφ _, hm, ?_⟩
  have h1 : ∀ᶠ σ in 𝓝 σ₀, ∀ p ∈ points (s σ), p ∈ φ.source :=
    hs.continuousAt.eventually_mem ((isOpen_setOf_forall_mem φ.open_source).mem_nhds hsφ)
  filter_upwards [(continuous_fst.tendsto (σ₀, φ z)).eventually h1,
    continuous_snd.continuousAt.eventually_mem (φ.open_target.mem_nhds (φ.map_source hz))]
    with x h2 h3
  rw [analyticOrderAt_eval (monic_monicPolynomial _).ne_zero, ← count_roots,
    roots_monicPolynomial_coefficients, Multiset.count_map, ← Multiset.countP_eq_card_filter]
  refine congrArg _ (Multiset.countP_congr rfl fun p hp => propext ?_)
  rw [eq_comm, eq_comm (a := x.2), φ.eq_symm_apply (h2 p hp) h3]

open Classical in
/-- The multiplicity is zero over a point that is not in the tuple. -/
theorem meetsPlaneAt_count_zero (hs : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω s σ₀)
    (hz : z ∉ points (s σ₀)) :
    MeetsPlaneAt (fun σ p => ((points (s σ)).count p : ℕ∞)) (σ₀, z) 0 := by
  obtain ⟨φ, hφ, hzφ, hsφ⟩ := exists_chart_points (s σ₀) z
  refine meetsPlaneAt_count hs hφ hzφ hsφ ?_
  exact ((analyticAt_eval_monicPolynomial hs hφ hsφ (φ z)).comp_of_eq
    (analyticAt_id.prod analyticAt_const) rfl).analyticOrderAt_eq_zero.2
      ((eval_monicPolynomial_eq_zero_iff hzφ hsφ).not.2 hz)

open Classical in
/-- **The winding of a holomorphic disc** about the divisor of a point is the number of the points
of the disc over this point. -/
theorem HasWindingAt.exists_meetsPlaneAt
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {n : ℤ} (h : HasWindingAt z u n)
    (hu : ∀ w ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω (diskExtension u) w) :
    ∃ m : ℂ → ℕ, (∀ w ∈ ball (0 : ℂ) 1,
        MeetsPlaneAt (fun w p => ((points (diskExtension u w)).count p : ℕ∞)) (w, z) (m w)) ∧
      ∑ᶠ w ∈ ball (0 : ℂ) 1, m w = n := by
  obtain ⟨G, hG, hGl, hwind⟩ := h
  have hG0 {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
      G w 0 = 0 ↔ z ∈ points (diskExtension u w) := by
    rw [DivisorLift.apply_zero_eq_zero_iff z SymmetricProductSpace.mk_surjective (hGl w hw)]
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (diskExtension u w)
    refine ⟨fun ⟨p, hp, k, hk⟩ => hp ▸ mem_points_mk.2 ⟨k, hk⟩, fun h => ⟨p, hp, ?_⟩⟩
    exact mem_points_mk.1 (hp ▸ h)
  have hGc : ContinuousOn (fun w => G w 0) (closedBall 0 1) :=
    (continuous_apply 0).comp_continuousOn hG
  -- near each point the section is a multiple of the value of a polynomial
  have key (w₀ : ℂ) (hw₀ : w₀ ∈ ball (0 : ℂ) 1) : ∃ f c : ℂ → ℂ, AnalyticAt ℂ f w₀ ∧
      ContinuousAt c w₀ ∧ c w₀ ≠ 0 ∧ (∀ᶠ w in 𝓝 w₀, G w 0 = f w * c w) ∧
        ∀ m : ℕ, analyticOrderAt f w₀ = m → MeetsPlaneAt
          (fun w p => ((points (diskExtension u w)).count p : ℕ∞)) (w₀, z) m := by
    obtain ⟨φ, hφ, hz, hsφ⟩ := exists_chart_points (diskExtension u w₀) z
    let f (w : ℂ) : ℂ := (monicPolynomial (coefficients φ (diskExtension u w))).eval (φ z)
    have hf : AnalyticAt ℂ f w₀ :=
      (analyticAt_eval_monicPolynomial (hu w₀ hw₀) hφ hsφ (φ z)).comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl
    obtain ⟨c, hc, hc0, hGf⟩ : ∃ c : ℂ → ℂ, ContinuousAt c w₀ ∧ c w₀ ≠ 0 ∧
        ∀ᶠ w in 𝓝 w₀, G w 0 = f w * c w := by
      by_cases h0 : G w₀ 0 = 0
      · obtain ⟨p₀, hp₀⟩ := SymmetricProductSpace.mk_surjective (diskExtension u w₀)
        exact (Positivity.exists_factor_of_prod_eq hG hGl hw₀ h0 hφ hp₀
          (fun k => hsφ _ (hp₀ ▸ mem_points_mk.2 ⟨k, rfl⟩)) hz (R := fun _ => 1) (h := f)
          continuousAt_const one_ne_zero (Eventually.of_forall fun p hp => by
            simp only [f, ← hp, mul_one, monicPolynomial_coefficients, points_mk]
            rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn, eval_prod]
            simp)).2
      · have h1 : f w₀ ≠ 0 := (eval_monicPolynomial_eq_zero_iff hz hsφ).not.2
          ((hG0 (ball_subset_closedBall hw₀)).not.1 h0)
        refine ⟨fun w => G w 0 / f w, (hGc.continuousAt (mem_of_superset
          (isOpen_ball.mem_nhds hw₀) ball_subset_closedBall)).div hf.continuousAt h1,
          div_ne_zero h0 h1, ?_⟩
        filter_upwards [hf.continuousAt.eventually_ne h1] with w hw
        rw [mul_div_cancel₀ _ hw]
    exact ⟨f, c, hf, hc, hc0, hGf, fun m hm => meetsPlaneAt_count (hu w₀ hw₀) hφ hz hsφ hm⟩
  choose! f c hf hc hc0 hGf hfm using key
  -- the zeros are isolated
  have hne (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : ∀ᶠ v in 𝓝[≠] w, G v 0 ≠ 0 := by
    revert w
    change ball (0 : ℂ) 1 ⊆ {w | ∀ᶠ v in 𝓝[≠] w, G v 0 ≠ 0}
    refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_left_of_subset_union
      (v := {w | ∀ᶠ v in 𝓝 w, G v 0 = 0}) ?_ isOpen_setOfPred_eventually_nhds ?_ (fun w hw => ?_) ?_
    · refine isOpen_iff_eventually.2 fun w hw => ?_
      filter_upwards [eventually_nhdsWithin_iff.1 (eventually_eventually_nhdsWithin.2 hw)]
        with v hv
      obtain rfl | h1 := eq_or_ne v w
      · exact hw
      · exact (isOpen_compl_singleton.nhdsWithin_eq h1 ▸ hv h1).filter_mono nhdsWithin_le_nhds
    · refine disjoint_left.2 fun w (h1 : ∀ᶠ v in 𝓝[≠] w, G v 0 ≠ 0) h2 => ?_
      obtain ⟨v, h3, h4⟩ := (h1.and (nhdsWithin_le_nhds h2)).exists
      exact h3 h4
    · refine ((hf w hw).eventually_eq_zero_or_eventually_ne_zero.imp (fun h => ?_) fun h => ?_).symm
      · filter_upwards [h, hGf w hw] with v h1 h2 using by rw [h2, h1, zero_mul]
      · filter_upwards [h, nhdsWithin_le_nhds (hGf w hw),
          nhdsWithin_le_nhds ((hc w hw).eventually_ne (hc0 w hw))] with v h1 h2 h3
          using h2 ▸ mul_ne_zero h1 h3
    · have h1 : (1 : ℂ) ∈ closure (ball 0 1) := by
        rw [closure_ball _ one_ne_zero]
        simp
      have h2 := (hGc 1 (by simp)).eventually_ne (hwind.ne_zero (by simp))
      have := mem_closure_iff_nhdsWithin_neBot.1 h1
      obtain ⟨w, h3, hw⟩ := ((h2.filter_mono (nhdsWithin_mono 1 ball_subset_closedBall)).and
        self_mem_nhdsWithin).exists
      exact ⟨w, hw, nhdsWithin_le_nhds ((hGc.continuousAt (mem_of_superset
        (isOpen_ball.mem_nhds hw) ball_subset_closedBall)).eventually_ne h3)⟩
  have hball {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) (h0 : G w 0 = 0) : w ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).lt_of_ne fun h1 => hwind.ne_zero h1 h0)
  have hfin : {w ∈ closedBall (0 : ℂ) 1 | G w 0 = 0}.Finite := by
    by_contra hinf
    obtain ⟨w, hw, h1⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
        (hGc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
        inter_subset_left) subset_rfl
    exact accPt_iff_frequently_nhdsNE.1 h1 ((hne w (hball hw.1 hw.2)).mono
      fun v h2 h3 => h2 h3.2)
  let m (w : ℂ) : ℕ := (analyticOrderAt (f w) w).toNat
  have hm (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : analyticOrderAt (f w) w = m w := by
    refine (ENat.natCast_toNat fun h => ?_).symm
    obtain ⟨v, h1, h2, h3⟩ := ((hne w hw).and (nhdsWithin_le_nhds
      ((analyticOrderAt_eq_top.1 h).and (hGf w hw)))).exists
    exact h1 (by rw [h3, h2, zero_mul])
  have hm0 {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (h : m w ≠ 0) : G w 0 = 0 := by
    refine by_contra fun h0 => h ?_
    have h1 : f w w ≠ 0 := fun h1 => h0 (by rw [(hGf w hw).self_of_nhds, h1, zero_mul])
    simp only [m, (hf w hw).analyticOrderAt_eq_zero.2 h1, ENat.toNat_zero]
  refine ⟨m, fun w hw => hfm w hw _ (hm w hw), ?_⟩
  have h1 := hasWinding_sum_of_pow (G := fun w => G w 0) (Z := hfin.toFinset) (k := m) hGc
    (fun w hw h0 => hfin.mem_toFinset.2 ⟨hw, h0⟩) (fun w hw => ?_) fun w hw => ?_
  · rw [hwind.unique h1, finsum_mem_eq_sum_of_inter_support_eq (t := hfin.toFinset),
      Nat.cast_sum]
    ext w
    simp only [mem_inter_iff, Function.mem_support, Finset.mem_coe, hfin.mem_toFinset]
    exact ⟨fun h => ⟨⟨ball_subset_closedBall h.1, hm0 h.1 h.2⟩, h.2⟩,
      fun h => ⟨hball h.1.1 h.1.2, h.2⟩⟩
  · obtain ⟨hw, h0⟩ := hfin.mem_toFinset.1 hw
    exact mem_ball_zero_iff.1 (hball hw h0)
  · obtain ⟨hw, h0⟩ := hfin.mem_toFinset.1 hw
    have hw' := hball hw h0
    obtain ⟨e, he, he0, hfe⟩ := (hf w hw').analyticOrderAt_eq_natCast.1 (hm w hw')
    refine ⟨fun v => e v * c w v, he.continuousAt.mul (hc w hw'), mul_ne_zero he0 (hc0 w hw'), ?_⟩
    filter_upwards [hGf w hw', hfe] with v h1 h2
    rw [h1, h2, smul_eq_mul, mul_assoc]

end FloerAnalysis
