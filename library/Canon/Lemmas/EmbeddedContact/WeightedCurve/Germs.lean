/-
Germs of holomorphic discs in the support of a curve with multiplicities.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.DiscSurface
import Canon.Lemmas.EmbeddedContact.WeightedCurve.PlaneMaps
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.CriticalPoints
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Canon.Lemmas.Analysis.NormedShortcuts
import Batteries.Tactic.OpenPrivate

/-!
# Germs of discs in a curve

An injective holomorphic disc in the support of a curve with multiplicities runs near each point in
one branch. So two such discs either are disjoint near their centres, except there, or they coincide
near them up to a holomorphic coordinate.

## Main definitions

* `EmbeddedContact.IsSupportDisc X m φ a`: near `a` the map `φ` is a disc in the support of `m`.
* `EmbeddedContact.HasOneBranch X m y`: near `y` the support of `m` is one disc.

## Main results

* `EmbeddedContact.IsSupportDisc.exists_branch`: the disc runs in one branch.
* `EmbeddedContact.IsSupportDisc.disjoint_or_exists`: two discs.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HolomorphicCurve FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

/-- An injective analytic function has an analytic inverse near each point. -/
theorem exists_analyticAt_inverse {θ : ℂ → ℂ} {b : ℂ} {V : Set ℂ} (hθ : AnalyticAt ℂ θ b)
    (hV : V ∈ 𝓝 b) (hi : InjOn θ V) :
    ∃ η : ℂ → ℂ, AnalyticAt ℂ η (θ b) ∧ η (θ b) = b ∧ ∀ᶠ w in 𝓝 (θ b), θ (η w) = w := by
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1
    (hθ.eventually_analyticAt.and (eventually_mem_set.2 hV))
  have h2 : deriv θ b ≠ 0 := StableMappingClass.Moduli.deriv_ne_zero_of_injOn isOpen_ball
    (fun z hz => (h1 z hz).1.differentiableAt.differentiableWithinAt)
    (hi.mono fun z hz => (h1 z hz).2) (mem_ball_self hr)
  have h3 := hθ.differentiableAt.hasDerivAt.hasFDerivAt_equiv h2
  have h4 : ContDiffAt ℂ ω θ b := hθ.contDiffAt
  exact ⟨h4.localInverse h3 (by simp), (h4.to_localInverse h3 (by simp)).analyticAt,
    h4.localInverse_apply_image h3 (by simp),
    (h4.hasStrictFDerivAt' h3 (by simp)).eventually_right_inverse⟩

/-- The differential of an injective map of a disc does not vanish everywhere. -/
private theorem not_forall_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {a : ℂ} {r : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℝ f (ball a r))
    (hi : InjOn f (ball a r \ {a})) (h3 : ∀ z ∈ ball a r, fderiv ℝ f z = 0) : False := by
  have h4 (s : ℝ) (hs : |s| < r) : a + s ∈ ball a r := by simpa using hs
  have h5 : |r / 2| < r := by rw [abs_of_pos (half_pos hr)]; exact half_lt_self hr
  have h6 : |-(r / 2)| < r := by rwa [abs_neg]
  have h7 := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball a r).isPreconnected
    hf (fun z hz => h3 z hz) (h4 _ h5) (h4 _ h6)
  have h8 (s : ℝ) (hs : |s| < r) (h0 : s ≠ 0) : a + s ∈ ball a r \ {a} :=
    ⟨h4 s hs, by simpa using h0⟩
  have h9 := hi (h8 _ h5 (half_pos hr).ne') (h8 _ h6 (neg_ne_zero.2 (half_pos hr).ne')) h7
  have h10 : r / 2 = -(r / 2) := by exact_mod_cast add_left_cancel h9
  linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {X : M → ℝ × Space →L[ℝ] ℝ × Space} {φ ψ : ℂ → ℝ × M} {a b : ℂ}
  {m : ℝ × M → ℕ}

open private IsHolomorphicMap.chartStructure_chartStructure from
  Canon.Lemmas.EmbeddedContact.WeightedCurve.PlaneMaps

/-- The critical points of an injective holomorphic disc in a chart are isolated. -/
private theorem eventually_fderiv_ne_zero_of_injOn {x₀ : M} {f : ℂ → ℝ × Space} {r : ℝ}
    (hX : IsInvariantStructure X) (hr : 0 < r)
    (hf : IsHolomorphicOn (fun p : ℝ × Space => chartStructure X x₀ p.2) f (ball a r))
    (hm : ∀ z ∈ ball a r, f z ∈ (univ : Set ℝ) ×ˢ (extChartAt (𝓡 3) x₀).target)
    (hi : InjOn f (ball a r \ {a})) : ∀ᶠ z in 𝓝[≠] a, fderiv ℝ f z ≠ 0 := by
  have hJ : ContDiffOn ℝ _ (fun p : ℝ × Space => chartStructure X x₀ p.2)
      ((univ : Set ℝ) ×ˢ (extChartAt (𝓡 3) x₀).target) :=
    (hX.contDiffOn x₀).comp contDiffOn_snd fun _ hp => hp.2
  rcases hf.forall_fderiv_eq_zero_or hJ
    (fun _ hp => IsHolomorphicMap.chartStructure_chartStructure hX hp.2) isOpen_ball
    (convex_ball a r).isPreconnected hm with h3 | h3
  · exact (not_forall_fderiv_eq_zero hr (hf.1.differentiableOn (by simp)) hi h3).elim
  · exact h3 a (mem_ball_self hr)

/-- The critical points of an injective holomorphic disc are isolated. -/
theorem IsHolomorphicMap.eventually_curveDeriv_ne_zero {U : Set ℂ} (hX : IsInvariantStructure X)
    (hφ : IsHolomorphicMap X U φ) (hU : IsOpen U) (ha : a ∈ U) (hi : InjOn φ (U \ {a})) :
    ∀ᶠ z in 𝓝[≠] a, curveDeriv (planeMap ∅ φ) z ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : M, (φ a).2 ∈ (extChartAt (𝓡 3) x₀).source :=
    ⟨(φ a).2, mem_extChartAt_source _⟩
  have ha' : a ∈ chartPart x₀ φ U := ⟨ha, hx₀⟩
  obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 (hφ.isOpen_chartPart hU x₀) a ha'
  have h2 := (hφ.isHolomorphicOn_chartMap hU x₀).mono h1
  have h3 (z : ℂ) (hz : z ∈ ball a r) :
      extChartAt (𝓡 3) x₀ (φ z).2 ∈ (extChartAt (𝓡 3) x₀).target :=
    (extChartAt (𝓡 3) x₀).map_source (h1 hz).2
  have h4 : InjOn (fun ζ : ℂ => (((φ ζ).1, extChartAt (𝓡 3) x₀ (φ ζ).2) : ℝ × Space))
      (ball a r \ {a}) := fun z hz w hw h => by
    have h5 := Prod.mk.inj h
    exact hi ⟨(h1 hz.1).1, hz.2⟩ ⟨(h1 hw.1).1, hw.2⟩
      (Prod.ext h5.1 ((extChartAt (𝓡 3) x₀).injOn (h1 hz.1).2 (h1 hw.1).2 h5.2))
  have h7 := eventually_fderiv_ne_zero_of_injOn (x₀ := x₀) hX hr h2
    (fun z hz => ⟨trivial, h3 z hz⟩) h4
  filter_upwards [h7, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr)] with z hz hz1
  exact (hφ.fderiv_chartMap_eq_zero_iff hU (h1 hz1)).not.1 hz

variable (X m) in
/-- Near `a` the map `φ` is an injective holomorphic disc in the support of `m`. -/
def IsSupportDisc (φ : ℂ → ℝ × M) (a : ℂ) : Prop :=
  ∃ U, IsOpen U ∧ a ∈ U ∧ IsHolomorphicMap X U φ ∧ InjOn φ U ∧ ∀ z ∈ U, m (φ z) ≠ 0

variable (X m) in
/-- All discs in the support of `m` through the point `y` have the same germ. -/
def HasOneBranch (y : ℝ × M) : Prop :=
  ∀ φ a ψ b, IsSupportDisc X m φ a → IsSupportDisc X m ψ b → φ a = y → ψ b = y →
    map φ (𝓝[≠] a) = map ψ (𝓝[≠] b)

omit [IsManifold (𝓡 3) ∞ M] in
theorem IsSupportDisc.ne_zero (h : IsSupportDisc X m φ a) : m (φ a) ≠ 0 := by
  obtain ⟨U, -, haU, -, -, h1⟩ := h
  exact h1 a haU

omit [IsManifold (𝓡 3) ∞ M] in
theorem IsSupportDisc.continuousAt (h : IsSupportDisc X m φ a) : ContinuousAt φ a := by
  obtain ⟨U, hU, haU, h1, -⟩ := h
  exact (h1.1.contMDiffAt (hU.mem_nhds haU)).continuousAt

omit [IsManifold (𝓡 3) ∞ M] in
theorem IsSupportDisc.map_le (h : IsSupportDisc X m φ a) : map φ (𝓝[≠] a) ≤ 𝓝 (φ a) :=
  h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- **A disc in the support** runs near its centre in one branch. -/
theorem IsSupportDisc.exists_branch [T2Space M] (hX : IsInvariantStructure X)
    (hφ : IsSupportDisc X m φ a) {n : ℕ} {χ : Fin n → ℂ → ℝ × M}
    (h1 : ∀ j, χ j 0 = φ a ∧ IsHolomorphicMap X (ball 0 1) (χ j))
    (h2 : InjOn (fun x : Fin n × ℂ => χ x.1 x.2) {x | x.2 ∈ ball 0 1 \ {0}})
    (h3 : ∀ j, ∀ z ∈ ball (0 : ℂ) 1 \ {0}, χ j z ≠ φ a)
    (h4 : ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 (φ a), m q ≠ 0 → ∃ j, ∃ z ∈ U, χ j z = q) :
    ∃ (j : Fin n) (θ : ℂ → ℂ), AnalyticAt ℂ θ a ∧ θ a = 0 ∧ ∀ᶠ z in 𝓝 a, φ z = χ j (θ z) := by
  obtain ⟨U, hU, haU, hφU, hφi, hφm⟩ := hφ
  have hc {z : ℂ} (hz : z ∈ U) : ContinuousAt φ z :=
    (hφU.1.contMDiffAt (hU.mem_nhds hz)).continuousAt
  have hχ (j : Fin n) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : ContinuousAt (χ j) w :=
    ((h1 j).2.1.contMDiffAt (isOpen_ball.mem_nhds hw)).continuousAt
  -- the branches are injective
  have hinj {j j' : Fin n} {w w' : ℂ} (hw : w ∈ ball (0 : ℂ) 1 \ {0}) (hw' : w' ∈ ball (0 : ℂ) 1)
      (h : χ j w = χ j' w') : j = j' ∧ w = w' := by
    by_cases h0 : w' = 0
    · exact (h3 j w hw (h.trans (h0 ▸ (h1 j').1))).elim
    · exact Prod.mk.inj (h2 (x₁ := (j, w)) hw (x₂ := (j', w')) ⟨hw', h0⟩ h)
  -- a small disc in which they are immersed
  obtain ⟨ε, hε, hε1, h5⟩ : ∃ ε > 0, ε < 1 ∧ ∀ w ∈ ball (0 : ℂ) ε \ {0}, ∀ j,
      curveDeriv (planeMap ∅ (χ j)) w ≠ 0 := by
    have h5 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ j, curveDeriv (planeMap ∅ (χ j)) w ≠ 0 :=
      eventually_all.2 fun j => (h1 j).2.eventually_curveDeriv_ne_zero hX isOpen_ball
        (mem_ball_self one_pos) fun w hw w' hw' h => (hinj hw hw'.1 h).2
    obtain ⟨r, hr, h6⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h5)
    exact ⟨min r 2⁻¹, by positivity, (min_le_right _ _).trans_lt (by norm_num), fun w hw =>
      h6 w (ball_subset_ball (min_le_left _ _) hw.1) hw.2⟩
  have hε' : ball (0 : ℂ) ε ⊆ ball 0 1 := ball_subset_ball hε1.le
  have hε'' : closedBall (0 : ℂ) ε ⊆ ball 0 1 := closedBall_subset_ball hε1
  obtain ⟨r, hr, h6⟩ : ∃ r > 0, ∀ z ∈ ball a r, z ∈ U ∧ ∃ j, ∃ w ∈ ball (0 : ℂ) ε, χ j w = φ z := by
    refine Metric.eventually_nhds_iff_ball.1 ?_
    filter_upwards [hU.mem_nhds haU, (hc haU).eventually (h4 _ (ball_mem_nhds 0 hε))] with z hz h6
    exact ⟨hz, h6 (hφm z hz)⟩
  have har := mem_ball_self (x := a) hr
  have : Nonempty (Fin n) := ⟨(h6 a har).2.choose⟩
  choose! j w hw hjw using fun z hz => (h6 z hz).2
  have hw0 {z : ℂ} (hz : z ∈ ball a r \ {a}) : w z ∈ ball (0 : ℂ) ε \ {0} := by
    refine ⟨hw z hz.1, fun h => hz.2 (hφi (h6 z hz.1).1 haU ?_)⟩
    rw [← hjw z hz.1, h, (h1 _).1]
  -- the disc does not change the branch
  have h7 : ∃ s, ∀ z ∈ ball a r \ {a}, j z = s := by
    have h7 : ContinuousOn j (ball a r \ {a}) := fun z₀ hz₀ => by
      have h8 : ∀ᶠ z in 𝓝 z₀, ∀ j', j' ≠ j z₀ → φ z ∉ χ j' '' closedBall 0 ε := by
        refine eventually_all.2 fun j' => eventually_imp_distrib_left.2 fun hj' => ?_
        have h9 : IsClosed (χ j' '' closedBall 0 ε) :=
          ((isCompact_closedBall 0 ε).image_of_continuousOn fun w hw =>
            (hχ j' (hε'' hw)).continuousWithinAt).isClosed
        refine (hc (h6 z₀ hz₀.1).1).eventually (h9.isOpen_compl.mem_nhds ?_)
        rintro ⟨w', hw', h⟩
        exact hj' (hinj ⟨hε' (hw0 hz₀).1, (hw0 hz₀).2⟩ (hε'' hw')
          ((hjw z₀ hz₀.1).trans h.symm)).1.symm
      refine (continuousWithinAt_const (b := j z₀)).congr_of_eventuallyEq ?_ rfl
      filter_upwards [mem_nhdsWithin_of_mem_nhds h8, self_mem_nhdsWithin] with z hz hz'
      by_contra hne
      exact hz (j z) hne ⟨w z, ball_subset_closedBall (hw z hz'.1), hjw z hz'.1⟩
    have h8 : a + (r / 2 : ℝ) ∈ ball a r \ {a} := by
      refine ⟨?_, by simpa using hr.ne'⟩
      rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact half_lt_self hr
    exact ⟨_, fun z hz => (SphereArcs.isPreconnected_ball_diff_singleton a r).constant h7 hz h8⟩
  obtain ⟨s, hs⟩ := h7
  let θ := Function.update w a 0
  have h8 (z : ℂ) (hz : z ∈ ball a r) : θ z ∈ ball (0 : ℂ) ε ∧ χ s (θ z) = φ z := by
    rcases eq_or_ne z a with rfl | hza
    · rw [show θ z = 0 from Function.update_self ..]
      exact ⟨mem_ball_self hε, (h1 s).1⟩
    · rw [show θ z = w z from Function.update_of_ne hza ..]
      exact ⟨hw z hz, by rw [← hs z ⟨hz, hza⟩, hjw z hz]⟩
  have h9 (z : ℂ) (hz : z ∈ ball a r) : ContinuousAt θ z := by
    have hb := isOpen_ball.mem_nhds hz
    refine (isCompact_closedBall (0 : ℂ) ε).tendsto_nhds_of_unique_mapClusterPt
      (mem_of_superset hb fun z hz => ball_subset_closedBall (h8 z hz).1) fun y hy hyθ => ?_
    have h10 : χ s y = φ z := by
      have h11 := hyθ.continuousAt_comp (hχ s (hε'' hy))
      have h12 : Tendsto (χ s ∘ θ) (𝓝 z) (𝓝 (φ z)) :=
        (hc (h6 z hz).1).tendsto.congr' (mem_of_superset hb fun z hz => (h8 z hz).2.symm)
      have h13 : (𝓝 (χ s y) ⊓ 𝓝 (φ z)).NeBot := NeBot.mono h11 (inf_le_inf_left _ h12)
      exact eq_of_nhds_neBot h13
    rw [← (h8 z hz).2] at h10
    by_cases h0 : y = 0
    · by_contra hne
      exact hne (hinj ⟨hε' (h8 z hz).1, fun h => hne (h0.trans h.symm)⟩ (hε'' hy) h10.symm).2.symm
    · exact (hinj ⟨hε'' hy, h0⟩ (hε' (h8 z hz).1) h10).2
  refine ⟨s, θ, Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    (h9 a har), Function.update_self .., ?_⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr), eventually_mem_nhdsWithin]
      with z hz hza
    have h10 : θ z ≠ 0 := by
      rw [show θ z = w z from Function.update_of_ne hza ..]
      exact (hw0 ⟨hz, hza⟩).2
    rcases hφU.exists_factor hX hU (h1 s).2 isOpen_ball (h6 z hz).1 (hε' (h8 z hz).1)
      (h8 z hz).2.symm (h5 _ ⟨(h8 z hz).1, h10⟩ s) with ⟨N, hN, N', hN', h11⟩ | ⟨η, h11, h12, h13⟩
    · obtain ⟨z', h11', h12, h13, h14⟩ := ((eventually_mem_nhdsWithin (s := {z}ᶜ)).and
        (eventually_nhdsWithin_of_eventually_nhds ((eventually_mem_set.2 hN).and
          (((h9 z hz).eventually_mem hN').and (isOpen_ball.mem_nhds hz))))).exists
      exact (h11' (h11 z' h12 _ h13 (h8 z' h14).2.symm)).elim
    · refine h11.differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [h13, isOpen_ball.mem_nhds hz, (h9 z hz).eventually_ne h10,
        h11.continuousAt.eventually_mem (isOpen_ball.mem_nhds (h12 ▸ hε' (h8 z hz).1))]
        with z' h14 h15 h16 h17
      exact (hinj ⟨hε' (h8 z' h15).1, h16⟩ h17 ((h8 z' h15).2.trans h14)).2
  · filter_upwards [ball_mem_nhds a hr] with z hz using (h8 z hz).2.symm

/-- **Two discs in the support** are disjoint near their centres, except there, or they coincide
near them up to a holomorphic coordinate. -/
theorem IsSupportDisc.disjoint_or_exists [T2Space M] (hX : IsInvariantStructure X)
    (hm : IsWeightedCurve X univ m) (hφ : IsSupportDisc X m φ a) (hψ : IsSupportDisc X m ψ b) :
    Disjoint (map φ (𝓝[≠] a)) (map ψ (𝓝[≠] b)) ∨
      ∃ θ : ℂ → ℂ, AnalyticAt ℂ θ a ∧ θ a = b ∧ ∀ᶠ z in 𝓝 a, ψ (θ z) = φ z := by
  by_cases hab : φ a = ψ b
  · obtain ⟨n, χ, k, h1, h2, h3, h4, -⟩ := hm (φ a) (mem_univ _)
    have h1' (j : Fin n) := (h1 j).2
    have h3' (j : Fin n) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1 \ {0}) := (h3 j z hz).1
    have hmem {φ : ℂ → ℝ × M} {a : ℂ} (h : IsSupportDisc X m φ a) {j : Fin n} {θ : ℂ → ℂ}
        (hθ : AnalyticAt ℂ θ a) (hθa : θ a = 0) (h5 : ∀ᶠ z in 𝓝 a, φ z = χ j (θ z))
        (h0 : χ j 0 = φ a) : χ j '' (ball 0 1 \ {0}) ∈ map φ (𝓝[≠] a) := by
      obtain ⟨U, hU, haU, -, hi, -⟩ := h
      have hb : ball (0 : ℂ) 1 ∈ 𝓝 (θ a) := hθa ▸ ball_mem_nhds _ one_pos
      refine mem_map.2 ?_
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (h5.and ((hU.eventually_mem haU).and
        (hθ.continuousAt.eventually_mem hb))), eventually_mem_nhdsWithin] with z ⟨hz, hzU, hzb⟩ hza
      exact ⟨θ z, ⟨hzb, fun h => hza (hi hzU haU (by rw [hz, h, h0]))⟩, hz.symm⟩
    obtain ⟨j, θ, hθ, hθa, h5⟩ := hφ.exists_branch hX h1' h2 h3' h4
    rw [hab] at h1' h3' h4
    obtain ⟨j', θ', hθ', hθb, h6⟩ := hψ.exists_branch hX h1' h2 h3' h4
    by_cases hj : j = j'
    · subst hj
      obtain ⟨U, hU, hbU, -, hi, -⟩ := hψ
      obtain ⟨η, h7, h8, h9⟩ := exists_analyticAt_inverse hθ' (inter_mem (hU.mem_nhds hbU) h6)
        fun z hz w hw h => hi hz.1 hw.1 (by
          rw [show ψ z = χ j (θ' z) from hz.2, show ψ w = χ j (θ' w) from hw.2, h])
      rw [hθb, ← hθa] at h7 h8 h9
      have h10 : Tendsto (fun z => η (θ z)) (𝓝 a) (𝓝 b) := by
        have h10 := h7.continuousAt.tendsto.comp hθ.continuousAt
        rwa [h8] at h10
      refine Or.inr ⟨fun z => η (θ z), h7.comp hθ, h8, ?_⟩
      filter_upwards [h5, h10.eventually h6, hθ.continuousAt.eventually h9] with z h11 h12 h13
      rw [h12, h13, h11]
    · refine Or.inl (Filter.disjoint_iff.2 ⟨_, hmem hφ hθ hθa h5 (h1 j).2.1, _,
        hmem hψ hθ' hθb h6 (h1' j').1, disjoint_left.2 ?_⟩)
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
      exact hj (congrArg Prod.fst (h2 (x₁ := (j', w)) hw (x₂ := (j, z)) hz h)).symm
  · exact Or.inl ((disjoint_nhds_nhds.2 hab).mono hφ.map_le hψ.map_le)

/-- **Germs and compact pieces**: if near a point that it does not contain a filter lies in finitely
many compact discs, then it meets the germ of one of them. -/
theorem exists_not_disjoint {Y ι : Type*} [Finite ι] {A : Filter Y} [A.NeBot] (hA : ∀ y, {y}ᶜ ∈ A)
    {f : ι → ℂ → Y} {K : Set ℂ} (hK : IsCompact K) (h : ∀ᶠ y in A, ∃ i, ∃ z ∈ K, f i z = y) :
    ∃ i, ∃ z ∈ K, ¬Disjoint A (map (f i) (𝓝[≠] z)) := by
  let u := Ultrafilter.of A
  have hu : (u : Filter Y) ≤ A := Ultrafilter.of_le A
  obtain ⟨i, hi⟩ : ∃ i, f i '' K ∈ (u : Filter Y) := Ultrafilter.eventually_exists_iff.1 (hu h)
  have := comap_inf_principal_neBot_of_image_mem u.neBot hi
  let v := Ultrafilter.of (comap (f i) u ⊓ 𝓟 K)
  have hv : (v : Filter ℂ) ≤ comap (f i) u ⊓ 𝓟 K := Ultrafilter.of_le _
  obtain ⟨z, hz, hvz⟩ := hK.ultrafilter_le_nhds v (hv.trans inf_le_right)
  refine ⟨i, z, hz, fun hd => ?_⟩
  have h1 : map (f i) (v : Filter ℂ) ≤ A := (map_mono (hv.trans inf_le_left)).trans
    (map_comap_le.trans hu)
  have h2 : (v : Filter ℂ) ≤ 𝓝[≠] z := le_inf hvz (le_principal_iff.2
    (mem_of_superset (h1 (hA (f i z))) fun w hw h => hw (congrArg (f i) h)))
  exact (inferInstance : (map (f i) (v : Filter ℂ)).NeBot).ne (eq_bot_iff.2
    ((le_inf h1 (map_mono h2)).trans hd.le_bot))

namespace IsSupportDisc

omit [IsManifold (𝓡 3) ∞ M] in
theorem compl_singleton_mem [T2Space M] (h : IsSupportDisc X m φ a) (y : ℝ × M) :
    {y}ᶜ ∈ map φ (𝓝[≠] a) := by
  refine mem_map.2 ?_
  by_cases hy : φ a = y
  · obtain ⟨U, hU, haU, -, hi, -⟩ := h
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds haU), eventually_mem_nhdsWithin]
      with z hz hza h
    exact hza (hi hz haU (h.trans hy.symm))
  · exact eventually_nhdsWithin_of_eventually_nhds (h.continuousAt.eventually_ne hy)

omit [IsManifold (𝓡 3) ∞ M] in
theorem tendsto_nhdsNE [T2Space M] (h : IsSupportDisc X m φ a) :
    Tendsto φ (𝓝[≠] a) (𝓝[≠] (φ a)) :=
  tendsto_nhdsWithin_iff.2 ⟨h.map_le, h.compl_singleton_mem _⟩

/-- **Two discs in the support** that are not disjoint near their centres have the same germ. -/
theorem map_eq [T2Space M] (hX : IsInvariantStructure X)
    (hm : IsWeightedCurve X univ m) (hφ : IsSupportDisc X m φ a) (hψ : IsSupportDisc X m ψ b)
    (h : ¬Disjoint (map φ (𝓝[≠] a)) (map ψ (𝓝[≠] b))) :
    map φ (𝓝[≠] a) = map ψ (𝓝[≠] b) := by
  obtain ⟨θ, h1, rfl, h2⟩ := (hφ.disjoint_or_exists hX hm hψ).resolve_left h
  obtain ⟨U, hU, haU, -, hi, -⟩ := hφ
  exact (eventually_map_eq (hU.mem_nhds haU) (hi.mono sdiff_subset) h1
    (eventually_nhdsWithin_of_eventually_nhds h2)).self_of_nhds

end IsSupportDisc

/-- **Discs that cover the support** near a point and meet nowhere: there is one branch. -/
theorem IsWeightedCurve.hasOneBranch [T2Space M] (hX : IsInvariantStructure X)
    (hm : IsWeightedCurve X univ m) {n : ℕ} {χ : Fin n → ℂ → ℝ × M} {y : ℝ × M}
    (h1 : ∀ j, IsHolomorphicMap X (ball 0 1 \ {0}) (χ j))
    (h2 : InjOn (fun x : Fin n × ℂ => χ x.1 x.2) {x | x.2 ∈ ball 0 1 \ {0}})
    (h3 : ∀ j, ∀ z ∈ ball (0 : ℂ) 1 \ {0}, m (χ j z) ≠ 0)
    (h4 : ∀ j, Disjoint (map (χ j) (𝓝[≠] 0)) (𝓝 y))
    (h5 : ∀ᶠ q in 𝓝 y, m q ≠ 0 → ∃ j, ∃ z ∈ closedBall (0 : ℂ) (1 / 2), χ j z = q) :
    HasOneBranch X m y := by
  have hχ {j : Fin n} {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1 \ {0}) : IsSupportDisc X m (χ j) w :=
    ⟨ball 0 1 \ {0}, isOpen_ball.sdiff isClosed_singleton, hw, h1 j,
      fun z hz z' hz' h => congrArg Prod.snd (h2 (x₁ := (j, z)) hz (x₂ := (j, z')) hz' h), h3 j⟩
  have key {φ : ℂ → ℝ × M} {a : ℂ} (hφ : IsSupportDisc X m φ a) (hφy : φ a = y) :
      ∃ j, ∃ w ∈ ball (0 : ℂ) 1 \ {0}, χ j w = y ∧ map φ (𝓝[≠] a) = map (χ j) (𝓝[≠] w) := by
    obtain ⟨j, w, hw, h6⟩ := exists_not_disjoint hφ.compl_singleton_mem
      (isCompact_closedBall (0 : ℂ) (1 / 2)) (f := χ) (by
        have h7 : Tendsto φ (𝓝 a) (𝓝 y) := hφy ▸ hφ.continuousAt
        obtain ⟨U, hU, haU, -, -, hmU⟩ := hφ
        refine eventually_map.2 (eventually_nhdsWithin_of_eventually_nhds ?_)
        filter_upwards [h7.eventually h5, hU.mem_nhds haU] with z hz hzU using hz (hmU z hzU))
    have hw' : w ∈ ball (0 : ℂ) 1 \ {0} := by
      refine ⟨closedBall_subset_ball (by norm_num) hw, ?_⟩
      rintro rfl
      exact h6 ((h4 j).symm.mono_left (hφy ▸ hφ.map_le))
    refine ⟨j, w, hw', ?_, hφ.map_eq hX hm (hχ hw') h6⟩
    by_contra h7
    exact h6 ((disjoint_nhds_nhds.2 (Ne.symm h7)).mono (hφy ▸ hφ.map_le) (hχ hw').map_le)
  intro φ a ψ b hφ hψ hφy hψy
  obtain ⟨j, w, hw, hwy, h6⟩ := key hφ hφy
  obtain ⟨j', w', hw', hwy', h7⟩ := key hψ hψy
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h2 (x₁ := (j, w)) hw (x₂ := (j', w')) hw' (hwy.trans hwy'.symm))
  rw [h6, h7]

/-- **Near a point there is one branch** at every other point. -/
theorem IsWeightedCurve.eventually_hasOneBranch [T2Space M] (hX : IsInvariantStructure X)
    (hm : IsWeightedCurve X univ m) (p : ℝ × M) : ∀ᶠ y in 𝓝[≠] p, HasOneBranch X m y := by
  obtain ⟨n, χ, k, h1, h2, h3, h4, -⟩ := hm p (mem_univ _)
  have h5 := (h4 _ (ball_mem_nhds 0 one_half_pos)).eventually_nhds
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h5, eventually_mem_nhdsWithin]
    with y hy hyp
  refine hm.hasOneBranch hX (fun j => ⟨(h1 j).2.2.1.mono sdiff_subset, fun z hz =>
    (h1 j).2.2.2 z hz.1⟩) h2 (fun j z hz => (h3 j z hz).2 ▸ (h1 j).1.ne') (fun j => ?_)
    (hy.mono fun q hq hmq => ?_)
  · refine (disjoint_nhds_nhds.2 (Ne.symm hyp)).mono_left ((h1 j).2.1 ▸ ?_)
    exact ((h1 j).2.2.1.contMDiffAt (ball_mem_nhds 0 one_pos)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  · obtain ⟨j, z, hz, h⟩ := hq hmq
    exact ⟨j, z, ball_subset_closedBall hz, h⟩

end EmbeddedContact
