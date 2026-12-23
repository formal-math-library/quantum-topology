/-
Sections of a developing map over a tube about a geodesic, and their limits on the geodesic.
-/
import Canon.Lemmas.Checks.Hyperbolic.MetricCompleteness
import Canon.Lemmas.Hyperbolic.CuspEnds
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Sections of a developing map over a deleted neighbourhood of a geodesic

Let `P` be a hyperbolic structure on a hyperbolic 3-manifold `X` that is complete near a cusp, as a
metric space. A path near the cusp then converges if it develops to a path of finite length. So if
the developing map has a section over the universal cover of a deleted neighbourhood of a geodesic,
this section has limits at the points of the geodesic.

## Main definitions

* `ComparisonTheorems.CompleteEnd.IsTubeSection P k ρ F`: the map `F` is such a section, for the geodesic
  with coordinate `k`.

## Main statements

* `ComparisonTheorems.CompleteEnd.exists_seq_tendsto_proj` and
  `ComparisonTheorems.CompleteEnd.exists_tendsto_of_seq`: the convergence of paths.
* `ComparisonTheorems.CompleteEnd.IsTubeSection.continuous_axis`: the limits depend continuously on the
  point of the geodesic.
* `ComparisonTheorems.CompleteEnd.IsTubeSection.apply_axis`: the group of the end acts on the limits as
  its holonomy does on the points of the geodesic.
-/

open Set Topology Filter unitInterval
open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups ENNReal

noncomputable section

namespace ComparisonTheorems.CompleteEnd

/-- The point of hyperbolic 3-space with complex coordinate `z` and height `exp u`, in the
coordinate `k`. The points with `z = 0` form a geodesic, with arc length `u`. -/
def point (k : SL(2, ℂ)) (x : ℂ × ℝ) : Hyperbolic.UpperHalfSpace :=
  k • mk x.1 (Real.exp x.2) (Real.exp_pos _)

/-- The point of hyperbolic space depends continuously on its coordinates. -/
theorem continuous_point (k : SL(2, ℂ)) : Continuous (point k) := by
  refine (isometry_smul Hyperbolic.UpperHalfSpace k).continuous.comp
    (isOpenEmbedding_coords.isInducing.continuous_iff.2 ?_)
  show Continuous fun x : ℂ × ℝ => ((x.1, Real.exp x.2) : ℂ × ℝ)
  fun_prop

/-- Two points of the same height are not farther apart than their Euclidean distance, divided by
the height. -/
theorem dist_point_le (k : SL(2, ℂ)) (z w : ℂ) (u : ℝ) :
    dist (point k (z, u)) (point k (w, u)) ≤ Real.exp (-u) * ‖w - z‖ := by
  have h := cosh_dist_mk_add (mk z (Real.exp u) (Real.exp_pos _)) (w - z)
  have e : point k (w, u) = k • mk (z + (w - z)) (Real.exp u) (Real.exp_pos _) := by
    simp [point]
  rw [e, point, dist_smul]
  simp only [mk_z, mk_t] at h ⊢
  have h1 := one_add_sq_div_two_le_cosh (x := dist (mk z (Real.exp u) (Real.exp_pos _))
    (mk (z + (w - z)) (Real.exp u) (Real.exp_pos _))) dist_nonneg
  rw [h, Complex.normSq_eq_norm_sq] at h1
  have h2 : ‖w - z‖ ^ 2 / (2 * Real.exp u ^ 2) = (Real.exp (-u) * ‖w - z‖) ^ 2 / 2 := by
    rw [Real.exp_neg]
    have := Real.exp_pos u
    field_simp
  rw [h2] at h1
  exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (by linarith)

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {P : DevelopingPair S.homeomorph}

/-- Two continuous maps with the same developed map agree on a preconnected set if they agree at one
of its points. -/
theorem eqOn_of_dev_eqOn {A : Type*} [TopologicalSpace A] {s : Set A} (hs : IsPreconnected s)
    {f₁ f₂ : A → Hyperbolic.UpperHalfSpace} (h₁ : ContinuousOn f₁ s) (h₂ : ContinuousOn f₂ s)
    (h : ∀ x ∈ s, P.dev (f₁ x) = P.dev (f₂ x)) {x : A} (hx : x ∈ s) (hfx : f₁ x = f₂ x) :
    EqOn f₁ f₂ s :=
  (T2Space.isSeparatedMap P.dev).eqOn_of_comp_eqOn
    (Checks.MetricCompleteness.isLocalHomeomorph_dev P).isLocallyInjective hs h₁ h₂ h hx hfx

/-- Let a path `a` in `H³` develop to the path `c`, which is Lipschitz and has an end point, and
let the projection of `a` come back to a point of `X` again and again. Then `a` converges. -/
theorem exists_tendsto_of_seq {a c : ℝ → Hyperbolic.UpperHalfSpace} {w₀ L : ℝ} (hL : 0 ≤ L)
    (ha : ContinuousOn a (Ioc 0 w₀)) (hac : ∀ w ∈ Ioc 0 w₀, P.dev (a w) = c w)
    (hc : ∀ w ∈ Icc 0 w₀, ∀ w' ∈ Icc 0 w₀, dist (c w) (c w') ≤ L * |w - w'|) {v : ℕ → ℝ}
    (hv : ∀ n, v n ∈ Ioc 0 w₀) (hv0 : Tendsto v atTop (𝓝 0)) {y : X}
    (hy : Tendsto (fun n => S.proj (a (v n))) atTop (𝓝 y)) :
    ∃ q, Tendsto a (𝓝[>] 0) (𝓝 q) := by
  obtain ⟨q₀, rfl⟩ := S.proj_isQuotientCoveringMap.surjective y
  obtain ⟨e, hq₀, he⟩ := Checks.MetricCompleteness.isLocalHomeomorph_dev P q₀
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (x := P.dev q₀) (by
    rw [he]
    exact e.map_source hq₀))
  have hW : e.source ∩ P.dev ⁻¹' Metric.ball (P.dev q₀) (ε / 2) ∈ 𝓝 q₀ :=
    inter_mem (e.open_source.mem_nhds hq₀) (P.continuous_dev.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ (half_pos hε)))
  have h1 : ∀ᶠ n in atTop, S.proj (a (v n)) ∈
      S.proj '' (e.source ∩ P.dev ⁻¹' Metric.ball (P.dev q₀) (ε / 2)) :=
    hy (S.proj_isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph.isOpenMap.image_mem_nhds hW)
  have h2 : ∀ᶠ n in atTop, L * v n < ε / 2 := by
    have h := hv0.const_mul L
    rw [mul_zero] at h
    exact h.eventually_lt_const (half_pos hε)
  obtain ⟨n, ⟨p, ⟨hpe, hpε⟩, hp⟩, hn⟩ := (h1.and h2).exists
  obtain ⟨γ, hγ⟩ := S.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 hp
  obtain ⟨w₁, hw₁⟩ : ∃ w₁, w₁ = v n := ⟨_, rfl⟩
  have hw₁0 : w₁ ∈ Ioc 0 w₀ := hw₁ ▸ hv n
  have hsub : Ioc 0 w₁ ⊆ Ioc 0 w₀ := Ioc_subset_Ioc_right hw₁0.2
  replace hγ : γ • a w₁ = p := by
    rw [hw₁]
    exact hγ
  have hdev : ∀ w ∈ Ioc 0 w₁, P.dev (γ • a w) = P.hol γ (c w) := fun w hw =>
    (P.dev_apply γ _).trans (congrArg _ (hac w (hsub hw)))
  -- the developed path stays near the image of `q₀`
  have hmem : ∀ w ∈ Icc 0 w₁, P.hol γ (c w) ∈ e.target := fun w hw => hball (by
    rw [Metric.mem_ball]
    have h3 : dist (P.hol γ (c w)) (P.hol γ (c w₁)) ≤ L * |w - w₁| := by
      rw [(P.hol γ).dist_eq]
      exact hc w ⟨hw.1, hw.2.trans hw₁0.2⟩ w₁ ⟨hw₁0.1.le, hw₁0.2⟩
    have h4 : L * |w - w₁| ≤ L * w₁ := by
      refine mul_le_mul_of_nonneg_left ?_ hL
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hw.2)]
      linarith [hw.1]
    have h5 : dist (P.hol γ (c w₁)) (P.dev q₀) < ε / 2 := by
      rw [← hdev w₁ ⟨hw₁0.1, le_rfl⟩, hγ]
      exact hpε
    have h6 := dist_triangle (P.hol γ (c w)) (P.hol γ (c w₁)) (P.dev q₀)
    rw [hw₁] at h4 h3 h5 h6
    linarith)
  have hcc : ContinuousOn c (Icc 0 w₀) :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨L, hL⟩) fun w hw w' hw' =>
      hc w hw w' hw').continuousOn
  have heq : EqOn (fun w => γ • a w) (fun w => e.symm (P.hol γ (c w))) (Ioc 0 w₁) := by
    refine eqOn_of_dev_eqOn (P := P) isPreconnected_Ioc ?_ ?_ (fun w hw => ?_)
      (right_mem_Ioc.2 hw₁0.1) ?_
    · exact γ.1.continuous.comp_continuousOn (ha.mono hsub)
    · exact e.continuousOn_symm.comp ((P.hol γ).continuous.comp_continuousOn
        (hcc.mono (hsub.trans Ioc_subset_Icc_self))) fun w hw => hmem w (Ioc_subset_Icc_self hw)
    · rw [hdev w hw, he]
      exact (e.right_inv (hmem w (Ioc_subset_Icc_self hw))).symm
    · show γ • a w₁ = e.symm (P.hol γ (c w₁))
      rw [← hdev w₁ ⟨hw₁0.1, le_rfl⟩, hγ, he, e.left_inv hpe]
  refine ⟨γ⁻¹ • e.symm (P.hol γ (c 0)), ?_⟩
  have hlim : Tendsto (fun w => γ⁻¹ • e.symm (P.hol γ (c w))) (𝓝[>] 0)
      (𝓝 (γ⁻¹ • e.symm (P.hol γ (c 0)))) := by
    have h3 : ContinuousWithinAt c (Ioi 0) 0 :=
      (hcc 0 ⟨le_rfl, hw₁0.1.le.trans hw₁0.2⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioc_mem_nhdsGT (hw₁0.1.trans_le hw₁0.2)) Ioc_subset_Icc_self)
    exact (γ⁻¹).1.continuous.continuousAt.tendsto.comp
      ((e.continuousAt_symm (hmem 0 ⟨le_rfl, hw₁0.1.le⟩)).tendsto.comp
        ((P.hol γ).continuous.continuousAt.tendsto.comp h3))
  refine hlim.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hw₁0.1] with w hw
  exact (congrArg (γ⁻¹ • ·) (heq hw).symm).trans (inv_smul_smul γ (a w))

/-- Two points of a path that develops to a Lipschitz path are not farther apart, for the distance
of the structure, than this path allows. -/
theorem hyperbolicEDist_le {a c : ℝ → Hyperbolic.UpperHalfSpace} {w₀ L : ℝ} (hL : 0 ≤ L)
    (ha : ContinuousOn a (Ioc 0 w₀)) (hac : ∀ w ∈ Ioc 0 w₀, P.dev (a w) = c w)
    (hc : ∀ w ∈ Icc 0 w₀, ∀ w' ∈ Icc 0 w₀, dist (c w) (c w') ≤ L * |w - w'|) {w w' : ℝ}
    (hw : w ∈ Ioc 0 w₀) (hw' : w' ∈ Ioc 0 w₀) :
    P.hyperbolicEDist (S.proj (a w)) (S.proj (a w')) ≤ ENNReal.ofReal (L * |w - w'|) := by
  have hd : ∀ x y, P.hyperbolicEDist x y = P.manifoldStructure.pathEDist x y := fun x y =>
    (P.pathEDist_manifoldStructure x y).symm
  wlog h : w ≤ w' generalizing w w'
  · have h1 := this hw' hw (le_of_not_ge h)
    rwa [hd, P.manifoldStructure.pathEDist_comm, ← hd, abs_sub_comm] at h1
  have hsub : Icc w w' ⊆ Ioc 0 w₀ := fun r hr => ⟨hw.1.trans_le hr.1, hr.2.trans hw'.2⟩
  have h1 := Checks.MetricCompleteness.pathEDist_le P h (ha.mono hsub) hL fun r hr r' hr' hrr' => by
    rw [hac r (hsub hr), hac r' (hsub hr'), edist_dist]
    refine ENNReal.ofReal_le_ofReal ((hc r' (Ioc_subset_Icc_self (hsub hr')) r
      (Ioc_subset_Icc_self (hsub hr))).trans_eq ?_)
    rw [abs_of_nonneg (sub_nonneg.2 hrr')]
  rw [hd, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  exact h1

/-- Let every sequence in a neighbourhood `M` of a cusp converge that is a Cauchy sequence for the
distance of `P`. A path near the cusp that develops to a Lipschitz path on `[0, w₀]` comes back to
a point of `X` again and again. -/
theorem exists_seq_tendsto_proj {m l : S.Γ} {g : SL(2, ℂ)} {z₁ z₂ : ℂ}
    (hz : LinearIndependent ℝ ![z₁, z₂])
    (hm : ∀ p, (m : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift z₁ p)
    (hl : ∀ p, (l : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift z₂ p)
    {M : Set Hyperbolic.UpperHalfSpace} {T₁ T₂ : ℝ} (hT₁ : 0 < T₁)
    (hT₂ : ∀ p : Hyperbolic.UpperHalfSpace, T₂ < p.t → g • p ∈ M)
    (hM : ∀ x : ℕ → X, (∀ n, x n ∈ S.proj '' M) →
      (∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, P.hyperbolicEDist (x i) (x j) < ε) →
        ∃ y, Tendsto x atTop (𝓝 y))
    {a c : ℝ → Hyperbolic.UpperHalfSpace} {w₀ L : ℝ} (hw₀ : 0 < w₀) (hL : 0 ≤ L)
    (ha : ContinuousOn a (Ioc 0 w₀)) (hac : ∀ w ∈ Ioc 0 w₀, P.dev (a w) = c w)
    (hc : ∀ w ∈ Icc 0 w₀, ∀ w' ∈ Icc 0 w₀, dist (c w) (c w') ≤ L * |w - w'|)
    (hT : ∀ w ∈ Ioc 0 w₀, T₁ < (g⁻¹ • a w).t) :
    ∃ (v : ℕ → ℝ) (y : X), (∀ n, v n ∈ Ioc 0 w₀) ∧ Tendsto v atTop (𝓝 0) ∧
      Tendsto (fun n => S.proj (a (v n))) atTop (𝓝 y) := by
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℝ, v = fun n : ℕ => w₀ / (n + 1) := ⟨_, rfl⟩
  have hv0 : Tendsto v atTop (𝓝 0) := by
    rw [hv]
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hvw : ∀ n, v n ∈ Ioc 0 w₀ := fun n => by
    rw [hv]
    exact ⟨by positivity, div_le_self hw₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  by_cases h : ∃ᶠ n in atTop, a (v n) ∈ M
  · obtain ⟨φ, hφ, hφM⟩ := extraction_of_frequently_atTop h
    have hv1 : Tendsto (v ∘ φ) atTop (𝓝 0) := hv0.comp hφ.tendsto_atTop
    obtain ⟨y, hy⟩ := hM (fun n => S.proj (a (v (φ n)))) (fun n => mem_image_of_mem _ (hφM n)) (by
      intro ε hε
      obtain ⟨r, hr0, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
      have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hv1.cauchySeq (r / (L + 1)) (by positivity)
      refine ⟨N, fun i hi j hj => ((hyperbolicEDist_le hL ha hac hc (hvw _) (hvw _)).trans
        ?_).trans_lt hrε⟩
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : |v (φ i) - v (φ j)| < r / (L + 1) := hN i hi j hj
      calc L * |v (φ i) - v (φ j)| ≤ (L + 1) * (r / (L + 1)) :=
            mul_le_mul (by linarith) h1.le (abs_nonneg _) (by linarith)
        _ = r := by field_simp)
    exact ⟨v ∘ φ, y, fun n => hvw _, hv1, hy⟩
  · rw [not_frequently] at h
    have hK := (isCompact_setOf_norm_z_le_and_t_mem_Icc (‖z₁‖ + ‖z₂‖) hT₁ T₂).image
      (moebius g).continuous
    have hex : ∀ n, ∃ q, S.proj q = S.proj (a (v n)) ∧ (a (v n) ∉ M →
        q ∈ moebius g '' {p | ‖p.z‖ ≤ ‖z₁‖ + ‖z₂‖ ∧ p.t ∈ Icc T₁ T₂}) := fun n => by
      obtain ⟨p, hp⟩ : ∃ p, g • p = a (v n) := ⟨_, smul_inv_smul g _⟩
      obtain ⟨x, y, hxy⟩ := exists_int_norm_sub_le hz p.z
      have e : ((m ^ (-x) * l ^ (-y) : S.Γ) : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) =
          g • shift ((-x : ℤ) * z₁ + (-y : ℤ) * z₂) p :=
        zpow_mul_zpow_apply_smul hm hl (-x) (-y) p
      refine ⟨g • shift ((-x : ℤ) * z₁ + (-y : ℤ) * z₂) p, ?_, fun hn =>
        ⟨_, ⟨?_, ?_⟩, rfl⟩⟩
      · rw [← e, ← hp]
        exact S.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨_, rfl⟩
      · refine le_trans (le_of_eq (congrArg norm ?_)) hxy
        show p.z + ((-x : ℤ) * z₁ + (-y : ℤ) * z₂) = _
        push_cast
        ring
      · have h1 := hT _ (hvw n)
        rw [← hp, inv_smul_smul] at h1
        exact ⟨h1.le, not_lt.1 fun h2 => hn (hp ▸ hT₂ p h2)⟩
    choose q hq hqK using hex
    obtain ⟨y, -, φ, hφ, hy⟩ := hK.tendsto_subseq' (h.mono fun n => hqK n).frequently
    exact ⟨v ∘ φ, S.proj y, fun n => hvw _, hv0.comp hφ.tendsto_atTop,
      ((S.proj_isQuotientCoveringMap.continuous.tendsto y).comp hy).congr fun n => hq _⟩

/-- The map `F` inverts the developing map of `P` over the universal cover of a deleted
neighbourhood of the geodesic with coordinate `k`: it is defined where the real part of the
logarithm `x.1` of the complex coordinate is less than `ρ + x.2`, and `F x` develops to the point
with complex coordinate `exp x.1` and height `exp x.2`. -/
structure IsTubeSection (P : DevelopingPair S.homeomorph) (k : SL(2, ℂ)) (ρ : ℝ)
    (F : ℂ × ℝ → Hyperbolic.UpperHalfSpace) : Prop where
  continuousOn : ContinuousOn F {x | x.1.re < ρ + x.2}
  dev_apply : ∀ x : ℂ × ℝ, x.1.re < ρ + x.2 → P.dev (F x) = point k (Complex.exp x.1, x.2)

namespace IsTubeSection

variable {k : SL(2, ℂ)} {ρ : ℝ} {F : ℂ × ℝ → Hyperbolic.UpperHalfSpace}

/-- If a section over a deleted neighbourhood of a geodesic has a limit at one point of the
geodesic, along one ray, it extends continuously to the geodesic near this point. -/
theorem exists_extension (h : IsTubeSection P k ρ F) {u₀ : ℝ} {q : Hyperbolic.UpperHalfSpace}
    (hq : Tendsto (fun w : ℝ => F (Real.log w, u₀)) (𝓝[>] 0) (𝓝 q)) :
    ∃ δ > 0, ∃ G : ℂ × ℝ → Hyperbolic.UpperHalfSpace,
      (∀ x : ℂ × ℝ, ‖x.1‖ < δ → |x.2 - u₀| < δ → ContinuousAt G x) ∧ G (0, u₀) = q ∧
      ∀ x : ℂ × ℝ, Real.exp x.1.re < δ → |x.2 - u₀| < δ →
        x.1.re < ρ + x.2 ∧ F x = G (Complex.exp x.1, x.2) := by
  have hlog : ∀ w : ℝ, 0 < w → Complex.exp (Real.log w : ℂ) = w := fun w hw => by
    rw [← Complex.ofReal_exp, Real.exp_log hw]
  -- the limit develops to the point of the geodesic
  have hdq : P.dev q = point k (0, u₀) := by
    have h1 := (P.continuous_dev.tendsto q).comp hq
    have h2 : Tendsto (fun w : ℝ => point k ((w : ℂ), u₀)) (𝓝[>] 0) (𝓝 (point k (0, u₀))) := by
      have h3 : Continuous fun w : ℝ => point k ((w : ℂ), u₀) :=
        (continuous_point k).comp (by fun_prop)
      simpa using (h3.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (ρ + u₀))] with w hw
    have h3 := h.dev_apply (Real.log w, u₀) (by
      show ((Real.log w : ℝ) : ℂ).re < ρ + u₀
      rw [Complex.ofReal_re]
      exact (Real.log_lt_iff_lt_exp hw.1).2 hw.2)
    rw [hlog w hw.1] at h3
    exact h3.symm
  obtain ⟨e, hqe, he⟩ := Checks.MetricCompleteness.isLocalHomeomorph_dev P q
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.1 ((e.open_target.preimage
    (continuous_point k)).mem_nhds (x := ((0 : ℂ), u₀)) (by
      rw [mem_preimage, ← hdq, he]
      exact e.map_source hqe))
  have htar : ∀ x : ℂ × ℝ, ‖x.1‖ < δ₁ → |x.2 - u₀| < δ₁ → point k x ∈ e.target := fun x h1 h2 =>
    hball (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right]
      exact ⟨h1, h2⟩)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min δ₁ (min 1 (Real.exp (ρ + u₀ - 1))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact lt_min hδ₁ (lt_min one_pos (Real.exp_pos _))
  have hδ1 : δ ≤ δ₁ := hδ ▸ min_le_left _ _
  have hδ2 : δ ≤ 1 := hδ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ Real.exp (ρ + u₀ - 1) := hδ ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hdom : ∀ x : ℂ × ℝ, Real.exp x.1.re < δ → |x.2 - u₀| < δ → x.1.re < ρ + x.2 :=
    fun x h1 h2 => by
      have h3 := Real.exp_lt_exp.1 (h1.trans_le hδ3)
      have h4 := (abs_lt.1 h2).1
      linarith
  refine ⟨δ, hδ0, fun x => e.symm (point k x), fun x h1 h2 => ?_, ?_, fun x h1 h2 =>
    ⟨hdom x h1 h2, ?_⟩⟩
  · exact (e.continuousAt_symm (htar x (h1.trans_le hδ1) (h2.trans_le hδ1))).comp
      (continuous_point k).continuousAt
  · show e.symm (point k (0, u₀)) = q
    rw [← hdq, he, e.left_inv hqe]
  · have hpre : IsPreconnected {x : ℂ × ℝ | Real.exp x.1.re < δ ∧ |x.2 - u₀| < δ} := by
      have e1 : {x : ℂ × ℝ | Real.exp x.1.re < δ ∧ |x.2 - u₀| < δ} =
          {z : ℂ | z.re < Real.log δ} ×ˢ Metric.ball u₀ δ := by
        ext x
        simp only [mem_ofPred_eq, mem_prod, Metric.mem_ball, Real.dist_eq,
          Real.lt_log_iff_exp_lt hδ0]
      rw [e1]
      exact (convex_halfSpace_re_lt _).isPreconnected.prod (convex_ball _ _).isPreconnected
    have hexp : ∀ y : ℂ × ℝ, Real.exp y.1.re < δ → ‖Complex.exp y.1‖ < δ₁ := fun y hy => by
      rw [Complex.norm_exp]
      exact hy.trans_le hδ1
    obtain ⟨w, hw, hwe⟩ := ((hq.eventually (e.open_source.mem_nhds hqe)).and
      (Ioo_mem_nhdsGT hδ0)).exists
    have hwδ : Real.exp ((Real.log w : ℝ) : ℂ).re < δ := by
      rw [Complex.ofReal_re, Real.exp_log hwe.1]
      exact hwe.2
    have hu₀ : |u₀ - u₀| < δ := by rwa [sub_self, abs_zero]
    refine eqOn_of_dev_eqOn (P := P) hpre (f₁ := F)
      (f₂ := fun y => e.symm (point k (Complex.exp y.1, y.2)))
      (h.continuousOn.mono fun y hy => hdom y hy.1 hy.2) ?_ (fun y hy => ?_)
      (x := ((Real.log w : ℝ), u₀)) ⟨hwδ, hu₀⟩ ?_ ⟨h1, h2⟩
    · exact e.continuousOn_symm.comp ((continuous_point k).comp (by fun_prop)).continuousOn
        fun y hy => htar (Complex.exp y.1, y.2) (hexp y hy.1) (hy.2.trans_le hδ1)
    · rw [h.dev_apply y (hdom y hy.1 hy.2), he]
      exact (e.right_inv (htar (Complex.exp y.1, y.2) (hexp y hy.1) (hy.2.trans_le hδ1))).symm
    · show F _ = e.symm (point k (Complex.exp _, _))
      rw [← h.dev_apply _ (hdom _ hwδ hu₀), he]
      exact (e.left_inv hw).symm

variable {η : ℝ → Hyperbolic.UpperHalfSpace}

/-- A section over a deleted neighbourhood of a geodesic that has limits `η u` at the points of the
geodesic, along one ray each, has them along every path. -/
theorem tendsto_axis (h : IsTubeSection P k ρ F)
    (hη : ∀ u, Tendsto (fun w : ℝ => F (Real.log w, u)) (𝓝[>] 0) (𝓝 (η u))) {ι : Type*}
    {l : Filter ι} {x : ι → ℂ × ℝ} {u₀ : ℝ} (hx : Tendsto (fun i => Complex.exp (x i).1) l (𝓝 0))
    (hx' : Tendsto (fun i => (x i).2) l (𝓝 u₀)) : Tendsto (fun i => F (x i)) l (𝓝 (η u₀)) := by
  obtain ⟨δ, hδ, G, hG, hG0, hFG⟩ := h.exists_extension (hη u₀)
  have h0 : ContinuousAt G (0, u₀) := hG _ (by rwa [norm_zero]) (by rwa [sub_self, abs_zero])
  have h1 := h0.tendsto.comp (hx.prodMk_nhds hx')
  rw [hG0] at h1
  refine h1.congr' ?_
  filter_upwards [hx.eventually (Metric.ball_mem_nhds 0 hδ),
    hx'.eventually (Metric.ball_mem_nhds u₀ hδ)] with i hi hi'
  rw [dist_zero_right, Complex.norm_exp] at hi
  exact (hFG (x i) hi hi').2.symm

/-- The limits at the points of the geodesic depend continuously on the point. -/
theorem continuous_axis (h : IsTubeSection P k ρ F)
    (hη : ∀ u, Tendsto (fun w : ℝ => F (Real.log w, u)) (𝓝[>] 0) (𝓝 (η u))) : Continuous η := by
  refine continuous_iff_continuousAt.2 fun u₀ => ?_
  obtain ⟨δ, hδ, G, hG, hG0, hFG⟩ := h.exists_extension (hη u₀)
  have h0 : ContinuousAt (fun u : ℝ => G (0, u)) u₀ :=
    ContinuousAt.comp (f := fun u : ℝ => ((0 : ℂ), u)) (hG _ (by rwa [norm_zero])
      (by rwa [sub_self, abs_zero])) (by fun_prop)
  refine h0.congr ?_
  filter_upwards [Metric.ball_mem_nhds u₀ hδ] with u hu
  have h1 : ContinuousAt (fun w : ℝ => G ((w : ℂ), u)) 0 :=
    ContinuousAt.comp (f := fun w : ℝ => ((w : ℂ), u)) (hG _ (by simpa using hδ) hu) (by fun_prop)
  refine tendsto_nhds_unique ?_ (hη u)
  have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [Complex.ofReal_zero] at h2
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with w hw
  have h3 := (hFG ((Real.log w : ℝ), u) (by
    rw [Complex.ofReal_re, Real.exp_log hw.1]
    exact hw.2) hu).2
  rw [h3, ← Complex.ofReal_exp, Real.exp_log hw.1]

/-- The section reaches every point that a path joins to one of its values, if the path develops
into the deleted neighbourhood of the geodesic. -/
theorem exists_apply_eq (h : IsTubeSection P k ρ F) {β : C(I, Hyperbolic.UpperHalfSpace)}
    (hβ : ∀ τ, (k⁻¹ • P.dev (β τ)).z ≠ 0 ∧
      ‖(k⁻¹ • P.dev (β τ)).z‖ < Real.exp ρ * (k⁻¹ • P.dev (β τ)).t)
    (hβ0 : ∃ x : ℂ × ℝ, x.1.re < ρ + x.2 ∧ F x = β 0) :
    ∃ x : ℂ × ℝ, x.1.re < ρ + x.2 ∧ F x = β 1 := by
  obtain ⟨x₀, hx₀, hF₀⟩ := hβ0
  have hcoord : Continuous fun τ => coords (k⁻¹ • P.dev (β τ)) :=
    continuous_coords.comp ((moebius k⁻¹).continuous.comp (P.continuous_dev.comp β.continuous))
  have hz : Continuous fun τ => (k⁻¹ • P.dev (β τ)).z := continuous_fst.comp hcoord
  have ht : Continuous fun τ => (k⁻¹ • P.dev (β τ)).t := continuous_snd.comp hcoord
  have h0 : k⁻¹ • P.dev (β 0) =
      Hyperbolic.UpperHalfSpace.mk (Complex.exp x₀.1) (Real.exp x₀.2) (Real.exp_pos _) := by
    rw [← hF₀, h.dev_apply x₀ hx₀]
    exact inv_smul_smul k _
  let γ : C(I, {z : ℂ // z ≠ 0}) := ⟨fun τ => ⟨_, (hβ τ).1⟩, hz.subtype_mk _⟩
  have hγ0 : γ 0 = ⟨Complex.exp x₀.1, Complex.exp_ne_zero _⟩ :=
    Subtype.ext (congrArg Hyperbolic.UpperHalfSpace.z h0)
  obtain ⟨ζ, hζ0, hζ⟩ : ∃ ζ : C(I, ℂ), ζ 0 = x₀.1 ∧
      ∀ τ, Complex.exp (ζ τ) = (k⁻¹ • P.dev (β τ)).z :=
    ⟨Complex.isCoveringMap_exp.liftPath γ x₀.1 hγ0, Complex.isCoveringMap_exp.liftPath_zero γ _ hγ0,
      fun τ => congrArg Subtype.val
        (congrFun (Complex.isCoveringMap_exp.liftPath_lifts γ _ hγ0) τ)⟩
  have hx : ∀ τ, (ζ τ).re < ρ + Real.log (k⁻¹ • P.dev (β τ)).t := fun τ => by
    rw [← Real.exp_lt_exp, Real.exp_add, Real.exp_log (Hyperbolic.UpperHalfSpace.t_pos _),
      ← Complex.norm_exp, hζ]
    exact (hβ τ).2
  refine ⟨(ζ 1, Real.log (k⁻¹ • P.dev (β 1)).t), hx 1, ?_⟩
  refine eqOn_of_dev_eqOn (P := P) isPreconnected_univ
    (f₁ := fun τ => F (ζ τ, Real.log (k⁻¹ • P.dev (β τ)).t)) (f₂ := β) ?_ β.continuous.continuousOn
    (fun τ _ => ?_) (mem_univ 0) ?_ (mem_univ 1)
  · exact h.continuousOn.comp (ζ.continuous.prodMk
      (ht.log fun τ => (Hyperbolic.UpperHalfSpace.t_pos _).ne')).continuousOn fun τ _ => hx τ
  · rw [h.dev_apply _ (hx τ), point, smul_eq_iff_eq_inv_smul]
    exact Hyperbolic.UpperHalfSpace.ext (hζ τ)
      (Real.exp_log (Hyperbolic.UpperHalfSpace.t_pos _))
  · show F (ζ 0, Real.log (k⁻¹ • P.dev (β 0)).t) = β 0
    rw [hζ0, h0, mk_t, Real.log_exp]
    exact hF₀

/-- A covering transformation of the end that keeps the geodesic acts on the limits at the points of
the geodesic as its holonomy does on these points. -/
theorem apply_axis (h : IsTubeSection P k ρ F)
    (hη : ∀ u, Tendsto (fun w : ℝ => F (Real.log w, u)) (𝓝[>] 0) (𝓝 (η u))) {c : S.Γ}
    (hc : ∀ x : ℂ × ℝ, x.1.re < ρ + x.2 → (k⁻¹ • P.dev (c • F x)).z ≠ 0 ∧
      ‖(k⁻¹ • P.dev (c • F x)).z‖ < Real.exp ρ * (k⁻¹ • P.dev (c • F x)).t)
    {x₀ : ℂ × ℝ} (hx₀ : x₀.1.re < ρ + x₀.2)
    (hc0 : ∃ x : ℂ × ℝ, x.1.re < ρ + x.2 ∧ F x = c • F x₀) {u u' : ℝ}
    (hu : P.hol c (point k (0, u)) = point k (0, u')) : c • η u = η u' := by
  have hD : Convex ℝ {x : ℂ × ℝ | x.1.re < ρ + x.2} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      Complex.add_re, Complex.smul_re, smul_eq_mul] at hx hy ⊢
    obtain rfl : b = 1 - a := by linarith
    rcases ha.eq_or_lt with rfl | ha'
    · simpa using hy
    · nlinarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb]
  have hex : ∀ w : ℝ, ∃ y : ℂ × ℝ, w ∈ Ioo 0 (Real.exp (ρ + u)) →
      y.1.re < ρ + y.2 ∧ F y = c • F (Real.log w, u) := by
    intro w
    by_cases hw : w ∈ Ioo 0 (Real.exp (ρ + u))
    · have hx : ((Real.log w : ℝ) : ℂ).re < ρ + u := by
        rw [Complex.ofReal_re]
        exact (Real.log_lt_iff_lt_exp hw.1).2 hw.2
      have hseg : ∀ τ : I, AffineMap.lineMap x₀ (((Real.log w : ℝ) : ℂ), u) (τ : ℝ) ∈
          {x : ℂ × ℝ | x.1.re < ρ + x.2} := fun τ => hD.lineMap_mem hx₀ hx τ.2
      let β : C(I, Hyperbolic.UpperHalfSpace) :=
        ⟨fun τ => c • F (AffineMap.lineMap x₀ (((Real.log w : ℝ) : ℂ), u) (τ : ℝ)),
          c.1.continuous.comp (h.continuousOn.comp_continuous (by fun_prop) hseg)⟩
      obtain ⟨y, hy, hFy⟩ := h.exists_apply_eq (β := β) (fun τ => hc _ (hseg τ)) (by
        simpa [β] using hc0)
      exact ⟨y, fun _ => ⟨hy, hFy.trans (by simp [β])⟩⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose y hy using hex
  have hl : ∀ᶠ w : ℝ in 𝓝[>] 0, w ∈ Ioo 0 (Real.exp (ρ + u)) := Ioo_mem_nhdsGT (Real.exp_pos _)
  have hdev : Tendsto (fun w => point k (Complex.exp (y w).1, (y w).2)) (𝓝[>] 0)
      (𝓝 (point k (0, u'))) := by
    have h1 : Continuous fun w : ℝ => P.hol c (point k ((w : ℂ), u)) :=
      (P.hol c).continuous.comp ((continuous_point k).comp (by fun_prop))
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [Complex.ofReal_zero, hu] at h2
    refine h2.congr' ?_
    filter_upwards [hl] with w hw
    have h3 := h.dev_apply ((Real.log w : ℝ), u) (by
      show ((Real.log w : ℝ) : ℂ).re < ρ + u
      rw [Complex.ofReal_re]
      exact (Real.log_lt_iff_lt_exp hw.1).2 hw.2)
    rw [← Complex.ofReal_exp, Real.exp_log hw.1] at h3
    rw [← h.dev_apply _ (hy w hw).1, (hy w hw).2, ← h3]
    exact (P.dev_apply c _).symm
  have hcoords := ((continuous_coords.comp (moebius k⁻¹).continuous).tendsto _).comp hdev
  have e : ∀ x, coords (moebius k⁻¹ (point k x)) = (x.1, Real.exp x.2) := fun x =>
    congrArg coords (inv_smul_smul k _)
  simp only [Function.comp_def, e] at hcoords
  have h1 := h.tendsto_axis hη ((continuous_fst.tendsto _).comp hcoords)
    (u₀ := u') (x := y) (by
      have h2 := ((continuous_snd.tendsto _).comp hcoords).log (Real.exp_pos _).ne'
      simpa [Function.comp_def] using h2)
  refine tendsto_nhds_unique ?_ h1
  refine ((c.1.continuous.tendsto _).comp (hη u)).congr' ?_
  filter_upwards [hl] with w hw
  exact (hy w hw).2.symm

end IsTubeSection

end ComparisonTheorems.CompleteEnd
