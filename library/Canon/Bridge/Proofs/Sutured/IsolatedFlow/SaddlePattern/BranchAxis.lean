/-
The arcs into the saddles of a sheet flow and the times at which the other orbits leave.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Branch
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Reverse
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.SheetEntry

/-!
# The arcs into a saddle as a coordinate axis

In a branch chart the points of the open sheet that run into the saddle are the open segment of
the second axis.  The other points of the open sheet leave it in finite time through the rim
where `0 < s`, at a time that depends continuously on the point.

## Main results

* `Canon.Sutured.SheetFlow.IsBranchChart.flow_axis`
* `Canon.Sutured.SheetFlow.IsBranchChart.mem_stableIn_iff_axis`
* `Canon.Sutured.SheetFlow.exists_continuousOn_exit`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.SheetFlow

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The second axis. -/
theorem continuous_axis : Continuous fun v : ℝ => point 0 v 0 :=
  (contDiff_point (n := ∞) contDiff_const contDiff_id contDiff_const).continuous

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {o : Manifold.Orientation (𝓡 3) N} {P : Piece N}
  {s : N → ℝ} {φ : N → ℂ} {θ : ℝ → N → N} {G : SheetFlow o P.height s φ} {z : Fin G.size}
  {a b : ℝ} {Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) N}

namespace IsBranchChart

variable (hΦ : G.IsBranchChart z a b Φ)
include hΦ

/-- Along the axis the orbit is linear, as long as the chart reaches. -/
theorem flow_axis (hθ : IsFlowOf θ G.field) {v t : ℝ}
    (hseg : ∀ r ∈ uIcc 0 t, point 0 (v * Real.exp (-r)) 0 ∈ Φ.source) :
    θ t (Φ (point 0 v 0)) = Φ (point 0 (v * Real.exp (-t)) 0) := by
  let Q : ℝ → E3 := fun r => point 0 (v * Real.exp (-r)) 0
  have hU : IsOpen (Q ⁻¹' Φ.source) :=
    Φ.open_source.preimage (continuous_axis.comp (by fun_prop))
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU (min 0 t) (hseg _ (by
    rcases le_total 0 t with h | h <;> simp [h, uIcc_of_le, uIcc_of_ge]))
  obtain ⟨ε', hε', hεU'⟩ := Metric.isOpen_iff.1 hU (max 0 t) (hseg _ (by
    rcases le_total 0 t with h | h <;> simp [h, uIcc_of_le, uIcc_of_ge]))
  have hsub : Ioo (min 0 t - ε) (max 0 t + ε') ⊆ Q ⁻¹' Φ.source := fun r hr => by
    rcases lt_or_ge r (min 0 t) with h | h
    · refine hεU ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1]
    · rcases lt_or_ge (max 0 t) r with h' | h'
      · refine hεU' ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hr.2]
      · exact hseg r ⟨h, h'⟩
  have hcur : IsMIntegralCurveOn (I := 𝓡 3) (fun r => Φ (Q r)) (fun y => G.field y)
      (Ioo (min 0 t - ε) (max 0 t + ε')) := fun r hr => by
    have hQd : HasDerivAt Q (point (Q r 0) (-(Q r 1)) 0) r := by
      have hpi : HasDerivAt (fun u => ![(0 : ℝ), v * Real.exp (-u), 0])
          ![(0 : ℝ), -(v * Real.exp (-r)), 0] r := hasDerivAt_pi.2 fun i => by
        fin_cases i
        · exact hasDerivAt_const r 0
        · exact ((hasDerivAt_neg r).exp.const_mul v).congr_deriv (by simp)
        · exact hasDerivAt_const r 0
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt r hpi
    have hp : Q r ∈ Φ.source := hsub hr
    have hM : HasMFDerivAt (𝓡 3) (𝓡 3) Φ (Q r) (mfderiv (𝓡 3) (𝓡 3) Φ (Q r)) :=
      (((contMDiffOn_symm_of_mem_maximalAtlas hΦ.mem_atlas).contMDiffAt
        (Φ.open_source.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt
    refine ((hM.comp r hQd.hasFDerivAt.hasMFDerivAt).congr_mfderiv ?_).hasMFDerivWithinAt
    refine ContinuousLinearMap.ext fun w => ?_
    exact ((mfderiv (𝓡 3) (𝓡 3) Φ (Q r)).map_smul w _).trans
      (congrArg (fun y : E3 => (show ℝ from w) • y) (hΦ.field_eq _ hp rfl))
  have h := eq_flow_Ioo G.contMDiff_field hθ (t₀ := 0) (t := t) hcur
    ⟨by linarith [min_le_left 0 t], by linarith [le_max_left 0 t]⟩
    ⟨by linarith [min_le_right 0 t], by linarith [le_max_right 0 t]⟩
  simpa [Q] using h.symm

/-- Forwards the orbit on the axis stays on the segment. -/
theorem flow_axis_of_nonneg (hθ : IsFlowOf θ G.field) {v t : ℝ} (hv : v ∈ Icc b a)
    (ht : 0 ≤ t) : θ t (Φ (point 0 v 0)) = Φ (point 0 (v * Real.exp (-t)) 0) := by
  refine hΦ.flow_axis hθ fun r hr => hΦ.segment_subset _ ?_
  rw [uIcc_of_le ht] at hr
  have h1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hr.1])
  have h2 := Real.exp_pos (-r)
  constructor <;> nlinarith [hv.1, hv.2, hΦ.pos, hΦ.neg]

/-- Forwards from the segment the orbit is in the open side and tends to the saddle. -/
theorem tendsto_axis (hθ : IsFlowOf θ G.field) {v : ℝ} (hv : v ∈ Icc b a) :
    (∀ t > 0, 0 < P.height (θ t (Φ (point 0 v 0)))) ∧
      Tendsto (fun t => θ t (Φ (point 0 v 0))) atTop (𝓝 (G.saddle z)) := by
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [hΦ.flow_axis_of_nonneg hθ hv ht.le]
    refine hΦ.height_pos _ ?_
    have h1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have h2 := Real.exp_pos (-t)
    constructor <;> nlinarith [hv.1, hv.2, hΦ.pos, hΦ.neg]
  · have h1 : Tendsto (fun t => point 0 (v * Real.exp (-t)) 0) atTop (𝓝 (point 0 0 0)) :=
      (continuous_axis.tendsto 0).comp (by
        simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul v)
    have h2 := (Φ.continuousAt (hΦ.segment_subset 0 ⟨hΦ.neg.le, hΦ.pos.le⟩)).tendsto.comp h1
    rw [hΦ.map_zero] at h2
    exact h2.congr' ((eventually_ge_atTop 0).mono fun t ht =>
      (hΦ.flow_axis_of_nonneg hθ hv ht).symm)

/-- The feet of a saddle are the ends of the segment. -/
theorem eq_end_of_isFoot (hφ : P.IsSheet φ) (hθ : IsFlowOf θ G.field) {q : N}
    (hq : G.IsFoot θ z q) : q = Φ (point 0 a 0) ∨ q = Φ (point 0 b 0) := by
  have hab : b ≤ a := (hΦ.neg.trans hΦ.pos).le
  have hfoot : ∀ e, e = a ∨ e = b → G.IsFoot θ z (Φ (point 0 e 0)) := fun e he => by
    obtain ⟨h0, h1, hs⟩ := hΦ.ends e he
    have hm : e ∈ Icc b a := by rcases he with rfl | rfl <;> simp [hab]
    exact ⟨⟨h0, h1⟩, hs, hΦ.tendsto_axis hθ hm⟩
  obtain ⟨σ, hσ⟩ := (hfoot a (Or.inl rfl)).exists_side G hφ hθ
  obtain ⟨σ', hσ'⟩ := (hfoot b (Or.inr rfl)).exists_side G hφ hθ
  obtain ⟨τ, hτ⟩ := hq.exists_side G hφ hθ
  have hne : σ ≠ σ' := by
    rintro rfl
    have h := Φ.injOn (hΦ.segment_subset a ⟨hab, le_rfl⟩) (hΦ.segment_subset b ⟨le_rfl, hab⟩)
      (IsFootAt.eq G hφ hθ hσ hσ')
    have h1 := congrArg (fun p : E3 => p 1) h
    simp only [point_one] at h1
    linarith [hΦ.pos, hΦ.neg]
  by_cases h : τ = σ
  · exact Or.inl (IsFootAt.eq G hφ hθ hτ (h ▸ hσ))
  · have h' : τ = σ' := by cases τ <;> cases σ <;> cases σ' <;> simp_all
    exact Or.inr (IsFootAt.eq G hφ hθ hτ (h' ▸ hσ'))

/-- **The arcs into a saddle are the axis.**  A point of the open sheet runs into the saddle
exactly when it lies on the open segment of the second axis. -/
theorem mem_stableIn_iff_axis [CompactSpace N] (hφ : P.IsSheet φ)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hθ : IsFlowOf θ G.field) {x : N} (hx : 0 < P.height x)
    (hx1 : φ x = 1) :
    x ∈ stableIn P.height G.field (G.saddle z) ↔ ∃ v ∈ Ioo b a, x = Φ (point 0 v 0) := by
  have hab : b ≤ a := (hΦ.neg.trans hΦ.pos).le
  constructor
  · intro hst
    by_cases hxz : x = G.saddle z
    · exact ⟨0, ⟨hΦ.neg, hΦ.pos⟩, hxz.trans hΦ.map_zero.symm⟩
    have hno : ∀ z', x ∉ unstableIn P.height G.field (G.saddle z') := fun z' hz' => by
      have hq := G.no_connection z' z x ⟨hz', hst⟩ hx1
      have hl := ((mem_stableIn_iff G.contMDiff_field hθ).1 hst).2
      simp only [hq, hθ.eq_self_of_field_eq_zero G.contMDiff_field (G.saddle_mem z').2.2] at hl
      exact hxz (hq.trans (tendsto_nhds_unique tendsto_const_nhds hl))
    obtain ⟨T, hT, h0, h1, hsT, hin⟩ := G.exists_rim_backward hφ hs hθ hx hx1 hno
    have hback : θ (-T) (θ T x) = x := by rw [← hθ.map_add, neg_add_cancel, hθ.map_zero]
    have hfoot : G.IsFoot θ z (θ T x) := by
      refine (G.flow_mem_stableIn_iff hθ ⟨h0, h1⟩ hsT (t := -T) (neg_pos.2 hT)
        (fun u hu => ?_) z).1 (by rwa [hback])
      rw [← hθ.map_add]
      exact hin _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have he : ∃ e, (e = a ∨ e = b) ∧ θ T x = Φ (point 0 e 0) := by
      rcases hΦ.eq_end_of_isFoot hφ hθ hfoot with h | h
      exacts [⟨a, Or.inl rfl, h⟩, ⟨b, Or.inr rfl, h⟩]
    obtain ⟨e, he, hTe⟩ := he
    have hm : e ∈ Icc b a := by rcases he with rfl | rfl <;> simp [hab]
    refine ⟨e * Real.exp (-(-T)), ?_, ?_⟩
    · have h1 : Real.exp (-(-T)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      have h2 := Real.exp_pos (-(-T))
      constructor <;> nlinarith [hm.1, hm.2, hΦ.pos, hΦ.neg]
    · rw [← hΦ.flow_axis_of_nonneg hθ hm (neg_nonneg.2 hT.le), ← hTe, hback]
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hpos, hlim⟩ := hΦ.tendsto_axis hθ (Ioo_subset_Icc_self hv)
    refine mem_stableIn_of_flow hθ (fun t ht => ?_) hlim
    rcases ht.lt_or_eq with h | rfl
    · exact hpos t h
    · rwa [hθ.map_zero]

end IsBranchChart

/-- An orbit tends to one saddle only. -/
theorem eq_of_mem_stableIn (G : SheetFlow o P.height s φ) (hθ : IsFlowOf θ G.field) {x : N}
    {z z' : Fin G.size} (hz : x ∈ stableIn P.height G.field (G.saddle z))
    (hz' : x ∈ stableIn P.height G.field (G.saddle z')) : z = z' :=
  G.injective (tendsto_nhds_unique ((mem_stableIn_iff G.contMDiff_field hθ).1 hz).2
    ((mem_stableIn_iff G.contMDiff_field hθ).1 hz').2)

variable (G) in
/-- The points of the open sheet on no arc into a saddle. -/
def exiting : Set N :=
  {x | 0 < P.height x ∧ φ x = 1 ∧ ∀ z, x ∉ stableIn P.height G.field (G.saddle z)}

/-- **Exit times.**  The orbits of the open sheet on no arc into a saddle leave it where `0 < s`,
at a time depending continuously on the point. -/
theorem exists_continuousOn_exit [CompactSpace N] (G : SheetFlow o P.height s φ)
    (hφ : P.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hθ : IsFlowOf θ G.field) :
    ∃ τ : N → ℝ, ContinuousOn τ G.exiting ∧ ∀ x ∈ G.exiting,
      0 < τ x ∧ P.height (θ (τ x) x) = 0 ∧ 0 < s (θ (τ x) x) ∧
        (∀ t ∈ Ico 0 (τ x), 0 < P.height (θ t x)) ∧ ∀ t ∈ Icc 0 (τ x), θ t x ∈ P.sheet φ := by
  classical
  have hhc := P.isCompactSide.contMDiff.continuous
  have hex : ∀ x, ∃ T : ℝ, x ∈ G.exiting → 0 < T ∧ P.height (θ T x) = 0 ∧ φ (θ T x) = 1 ∧
      0 < s (θ T x) ∧ ∀ u ∈ Ico 0 T, 0 < P.height (θ u x) := fun x => by
    by_cases hx : x ∈ G.exiting
    · obtain ⟨T, hT⟩ := G.exists_rim_forward hφ hs hθ hx.1 hx.2.1 hx.2.2
      exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose τ hτ using hex
  refine ⟨τ, fun x hx => ?_, fun x hx => ⟨(hτ x hx).1, (hτ x hx).2.1, (hτ x hx).2.2.2.1,
    (hτ x hx).2.2.2.2, fun t ht => ?_⟩⟩
  · obtain ⟨hT, h0, h1, hsT, hin⟩ := hτ x hx
    obtain ⟨c, -, hr⟩ := G.rate_rim
    have hneg : rateAlong G.field P.height (θ (τ x) x) < 0 := by
      rw [(hr _ h0 h1).2]
      exact neg_lt_zero.2 (mul_pos (hr _ h0 h1).1 hsT)
    have hright : ∀ᶠ d in 𝓝[>] (0 : ℝ), P.height (θ (τ x + d) x) < 0 := by
      filter_upwards [((hθ.hasDerivAt_comp (P.isCompactSide.contMDiff.mdifferentiable (by simp))
        x (τ x)).tendsto_slope_zero_right.eventually (eventually_lt_nhds hneg)),
        self_mem_nhdsWithin] with d hd (hd0 : 0 < d)
      rw [h0, sub_zero, smul_eq_mul] at hd
      exact neg_of_mul_neg_right hd (inv_nonneg.2 hd0.le)
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨d, hd, hd0, hdlt⟩ := (hright.and (Ioo_mem_nhdsGT (lt_min hε hT))).exists
    have hcθ : ∀ t, Continuous fun y => P.height (θ t y) := fun t =>
      hhc.comp (hθ.continuous.comp (continuous_const.prodMk continuous_id))
    have hbefore : ∀ᶠ y in 𝓝 x, ∀ u ∈ Icc 0 (τ x - d), 0 < P.height (θ u y) := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => ?_
      have hc : Continuous fun p : N × ℝ => P.height (θ p.2 p.1) :=
        hhc.comp (hθ.continuous.comp (continuous_snd.prodMk continuous_fst))
      exact hc.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (hin u ⟨hu.1, by linarith [hu.2]⟩))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hbefore,
      nhdsWithin_le_nhds ((hcθ (τ x + d)).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds hd))] with y hy hyb hya
    obtain ⟨hTy, hy0, -, -, hyin⟩ := hτ y hy
    have h1 : τ x - d < τ y := by
      by_contra! hle
      exact (hyb _ ⟨hTy.le, hle⟩).ne' hy0
    have h2 : τ y ≤ τ x + d := by
      by_contra! hlt
      exact (hyin _ ⟨by linarith, hlt⟩).not_gt hya
    have h3 : d < ε := hdlt.trans_le (min_le_left _ _)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · obtain ⟨hT, h0, h1, -, hin⟩ := hτ x hx
    rcases ht.2.lt_or_eq with hlt | rfl
    · refine ⟨(hin t ⟨ht.1, hlt⟩).le, G.flow_mem_sheet hφ hθ hx.2.1 fun u hu => hin u ?_⟩
      rw [uIcc_of_le ht.1] at hu
      exact ⟨hu.1, hu.2.trans_lt hlt⟩
    · exact ⟨h0.ge, h1⟩

end Canon.Sutured.SheetFlow

end
