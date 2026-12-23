/-
A sheet of a branched cover of the disc over a punctured disc, closed up by a loop.
-/
import Canon.Lemmas.RiemannSurface.UnbranchedSheets
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Sheets over a punctured disc

Over a convex set on which all fibres are full two lifts that agree at one point agree.  Pulled
back by the exponential to a half-plane the full fibres over a punctured disc therefore give a lift
on the disc itself as soon as one lift on the half-plane takes equal values at two points differing
by a period: at the centre it has a limit because the fibre there is finite.

## Main results

* `DiscBranchedCover.IsDiscMap.eqOn_of_lifts`: lifts agreeing at one point agree.
* `DiscBranchedCover.IsDiscMap.exists_lift_of_loop`: the lift on the disc.
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff Real

namespace DiscBranchedCover.IsDiscMap

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {f : X → ℂ}
  (hf : IsDiscMap f) (hnc : IsNowhereConstant f) {d : ℕ}
  (hd : ∀ w : ℂ, ‖w‖ ≤ 1 → (f ⁻¹' {w}).ncard ≤ d)
include hf hnc hd

/-- Two lifts over a convex set with full fibres that agree at one point agree. -/
theorem eqOn_of_lifts {C : Set ℂ} (hC : Convex ℝ C) {g : ℂ → ℂ} (hg : ContinuousOn g C)
    (hg1 : ∀ w ∈ C, ‖g w‖ ≤ 1) (hfull : ∀ w ∈ C, (f ⁻¹' {g w}).ncard = d) {σ τ : ℂ → X}
    (hσ : ContinuousOn σ C) (hσv : ∀ w ∈ C, f (σ w) = g w) (hτ : ContinuousOn τ C)
    (hτv : ∀ w ∈ C, f (τ w) = g w) {w₀ : ℂ} (hw₀ : w₀ ∈ C) (h : σ w₀ = τ w₀) : EqOn σ τ C := by
  classical
  obtain ⟨S, hS, -, hSi, hSall⟩ := hf.exists_sections hnc hd hC ⟨w₀, hw₀⟩ hg hg1 hfull
  have key : ∀ ρ : ℂ → X, ContinuousOn ρ C → (∀ w ∈ C, f (ρ w) = g w) →
      ∃ i, EqOn ρ (S i) C := by
    intro ρ hρ hρv
    obtain ⟨i₀, -⟩ := hSall w₀ hw₀ _ (hρv w₀ hw₀)
    let pick : ℂ → Fin d := fun w => if hw : w ∈ C then (hSall w hw _ (hρv w hw)).choose else i₀
    have hpick : ∀ w ∈ C, S (pick w) w = ρ w := fun w hw => by
      simp only [pick, dif_pos hw]
      exact (hSall w hw _ (hρv w hw)).choose_spec
    let : TopologicalSpace (Fin d) := ⊥
    have : DiscreteTopology (Fin d) := ⟨rfl⟩
    have hc : ContinuousOn pick C := fun w hw => by
      rw [ContinuousWithinAt, nhds_discrete (Fin d)]
      refine tendsto_pure.2 ?_
      obtain ⟨O, hO, hOd⟩ := (finite_range fun i => S i w).t2_separation
      filter_upwards [eventually_all.2 fun i => (hS i w hw).eventually_mem
          ((hO _).2.mem_nhds (hO (S i w)).1),
        (hρ w hw).eventually_mem ((hO _).2.mem_nhds (hO (ρ w)).1), self_mem_nhdsWithin]
        with a ha hρa haC
      by_contra hne
      have h1 : ρ a ∈ O (S (pick a) w) := by
        rw [← hpick a haC]
        exact ha _
      rw [← hpick w hw] at hρa
      exact disjoint_left.1 (hOd (mem_range_self _) (mem_range_self _)
        fun e => hne (hSi w hw e)) h1 hρa
    exact ⟨pick w₀, fun w hw => by
      rw [← hC.isPreconnected.constant hc hw hw₀]
      exact (hpick w hw).symm⟩
  obtain ⟨i, hi⟩ := key σ hσ hσv
  obtain ⟨j, hj⟩ := key τ hτ hτv
  obtain rfl : i = j := hSi w₀ hw₀ ((hi hw₀).symm.trans (h.trans (hj hw₀)))
  exact hi.trans hj.symm

/-- **The lift on the disc.** A lift on the half-plane over the punctured disc that takes one
value at two points differing by a period comes from a continuous lift on the disc. -/
theorem exists_lift_of_loop {a : ℂ} {r : ℝ} (hr : 0 < r) {G : ℂ → ℂ}
    (hG : ContinuousOn G (closedBall a r)) (hG1 : ∀ z ∈ closedBall a r, ‖G z‖ ≤ 1)
    (hfull : ∀ z ∈ closedBall a r, z ≠ a → (f ⁻¹' {G z}).ncard = d) {σ : ℂ → X}
    (hσ : ContinuousOn σ {s | s.re ≤ Real.log r})
    (hσv : ∀ s : ℂ, s.re ≤ Real.log r → f (σ s) = G (a + Complex.exp s)) {s₀ : ℂ}
    (hs₀ : s₀.re ≤ Real.log r) (hper : σ (s₀ + 2 * π * Complex.I) = σ s₀) :
    ∃ Ψ : ℂ → X, ContinuousOn Ψ (closedBall a r) ∧ (∀ z ∈ closedBall a r, f (Ψ z) = G z) ∧
      ∀ s : ℂ, s.re ≤ Real.log r → Ψ (a + Complex.exp s) = σ s := by
  classical
  set C : Set ℂ := {s | s.re ≤ Real.log r}
  have hmem : ∀ s ∈ C, a + Complex.exp s ∈ closedBall a r ∧ a + Complex.exp s ≠ a := fun s hs => by
    refine ⟨?_, by simp⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
    exact (Real.exp_le_exp.2 hs).trans_eq (Real.exp_log hr)
  have hC : Convex ℝ C := convex_halfSpace_re_le _
  have hgc : ContinuousOn (fun s => G (a + Complex.exp s)) C :=
    hG.comp (by fun_prop) fun s hs => (hmem s hs).1
  set p : ℂ := 2 * π * Complex.I
  have hp : p.re = 0 := by simp [p]
  have hshift : ∀ s ∈ C, s + p ∈ C := fun s hs => by
    show (s + p).re ≤ _
    rw [Complex.add_re, hp, add_zero]
    exact hs
  have hperiod : ∀ s ∈ C, σ (s + p) = σ s :=
    hf.eqOn_of_lifts hnc hd hC hgc (fun s hs => hG1 _ (hmem s hs).1)
      (fun s hs => hfull _ (hmem s hs).1 (hmem s hs).2)
      (hσ.comp (by fun_prop) hshift) (fun s hs => by
        rw [hσv _ (hshift s hs), Complex.exp_add, show Complex.exp p = 1 from
          Complex.exp_two_pi_mul_I, mul_one]) hσ hσv hs₀ hper
  have hexp : ∀ s ∈ C, ∀ s' ∈ C, Complex.exp s = Complex.exp s' → σ s = σ s' := by
    have hnat : ∀ (l : ℕ) s, s ∈ C → σ (s + l * p) = σ s := fun l => by
      induction l with
      | zero => simp
      | succ l ih =>
        intro s hs
        rw [show s + ((l + 1 : ℕ) : ℂ) * p = (s + p) + l * p by push_cast; ring,
          ih _ (hshift s hs), hperiod s hs]
    intro s hs s' hs' he
    obtain ⟨l, hl⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    rcases l.eq_nat_or_neg with ⟨l', rfl | rfl⟩
    · rw [hl, ← hnat l' s' hs']
      simp [p]
    · rw [show s' = s + l' * p by rw [hl]; push_cast; ring, hnat l' s hs]
  have hlog : ∀ z : ℂ, z ≠ a → z ∈ closedBall a r → Complex.log (z - a) ∈ C := fun z hza hz => by
    show (Complex.log (z - a)).re ≤ _
    rw [Complex.log_re]
    exact Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 hza))
      (by rwa [mem_closedBall, dist_eq_norm] at hz)
  -- the limit at the centre
  obtain ⟨O, hO, hOd⟩ := (hf.finite_fibre hnc (G a)).t2_separation
  have htrap : ∀ O' : X → Set X, (∀ q, IsOpen (O' q)) → (∀ q, f q = G a → q ∈ O' q) →
      (∀ q, O' q ⊆ O q) → ∃ ε > 0, ε ≤ r ∧ ∃ q, f q = G a ∧
        ∀ s : ℂ, s.re < Real.log ε → σ s ∈ O' q := by
    intro O' hO' hqO hsub
    set U : Set X := ⋃ q ∈ f ⁻¹' {G a}, O' q
    have hK : IsClosed (f '' Uᶜ) :=
      ((isOpen_biUnion fun q _ => hO' q).isClosed_compl.isCompact.image hf.continuous).isClosed
    have hGa : G a ∉ f '' Uᶜ := by
      rintro ⟨q, hq, hqa⟩
      exact hq (mem_biUnion (show q ∈ f ⁻¹' {G a} from hqa) (hqO q hqa))
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhdsWithin_iff.1
      ((hG a (mem_closedBall_self hr.le)).preimage_mem_nhdsWithin (hK.isOpen_compl.mem_nhds hGa))
    obtain ⟨ε', hε', hε'ε, hε'r⟩ : ∃ ε' > 0, ε' ≤ ε ∧ ε' ≤ r :=
      ⟨min ε r, lt_min hε hr, min_le_left _ _, min_le_right _ _⟩
    set C' : Set ℂ := {s | s.re < Real.log ε'}
    have hC'C : C' ⊆ C := fun s hs =>
      (show s.re < Real.log ε' from hs).le.trans (Real.log_le_log hε' hε'r)
    have hin : ∀ s ∈ C', ∃ q ∈ f ⁻¹' {G a}, σ s ∈ O' q := fun s hs => by
      by_contra hnot
      simp only [not_exists, not_and] at hnot
      refine hεsub ⟨?_, (hmem s (hC'C hs)).1⟩
        ⟨σ s, fun h => ?_, hσv s (hC'C hs)⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
        exact ((Real.exp_lt_exp.2 hs).trans_eq (Real.exp_log hε')).trans_le hε'ε
      · obtain ⟨q, hq, hsq⟩ := mem_iUnion₂.1 h
        exact hnot q hq hsq
    obtain ⟨q, hq, hsq⟩ := hin (Real.log ε' - 1 : ℝ) (by simp [C'])
    refine ⟨ε', hε', hε'r, q, hq, fun s hs => ?_⟩
    obtain ⟨q', hq', hsq'⟩ := hin s hs
    have hone : ∀ q' ∈ f ⁻¹' {G a}, q' ≠ q →
        Disjoint (C' ∩ σ ⁻¹' O' q') (C' ∩ σ ⁻¹' O' q) := fun q' hq' hne =>
      disjoint_left.2 fun z hz hz' => disjoint_left.1 (hOd hq' hq hne) (hsub _ hz.2) (hsub _ hz'.2)
    by_contra hnot
    obtain ⟨z, hz, hz1, hz2⟩ := (convex_halfSpace_re_lt (Real.log ε')).isPreconnected
      ({z | z.re < Real.log ε'} ∩ σ ⁻¹' O' q)
      (⋃ q' ∈ f ⁻¹' {G a} \ {q}, {z | z.re < Real.log ε'} ∩ σ ⁻¹' O' q')
      ((hσ.mono hC'C).isOpen_inter_preimage
        (isOpen_lt Complex.continuous_re continuous_const) (hO' q))
      (isOpen_biUnion fun q' _ => (hσ.mono hC'C).isOpen_inter_preimage
        (isOpen_lt Complex.continuous_re continuous_const) (hO' q'))
      (fun z hz => by
        obtain ⟨q', hq', hzq'⟩ := hin z hz
        by_cases h : q' = q
        · exact .inl ⟨hz, h ▸ hzq'⟩
        · exact .inr (mem_biUnion ⟨hq', h⟩ ⟨hz, hzq'⟩))
      ⟨(Real.log ε' - 1 : ℝ), by simp, by simp, hsq⟩
      ⟨s, hs, mem_biUnion ⟨hq', fun h => hnot (h ▸ hsq')⟩ ⟨hs, hsq'⟩⟩
    obtain ⟨q'', hq'', hz2⟩ := mem_iUnion₂.1 hz2
    exact disjoint_left.1 (hone q'' hq''.1 hq''.2) hz2 hz1
  obtain ⟨ε₀, hε₀, hε₀r, q₀, hq₀, hnear₀⟩ :=
    htrap O (fun q => (hO q).2) (fun q _ => (hO q).1) fun q => Subset.rfl
  have hlim : ∀ M ∈ 𝓝 q₀, ∃ ε > 0, ε ≤ r ∧ ∀ s : ℂ, s.re < Real.log ε → σ s ∈ M := by
    intro M hM
    obtain ⟨M', hM'M, hM'o, hqM⟩ := mem_nhds_iff.1 hM
    obtain ⟨ε, hε, hεr, q, hq, hnear⟩ := htrap (fun q => if q = q₀ then O q ∩ M' else O q)
      (fun q => by split_ifs; exacts [(hO q).2.inter hM'o, (hO q).2])
      (fun q _ => by
        split_ifs with h
        · exact ⟨(hO q).1, h ▸ hqM⟩
        · exact (hO q).1)
      fun q => by split_ifs <;> simp
    obtain ⟨s, hs, hs'⟩ : ∃ s : ℂ, s.re < Real.log ε ∧ s.re < Real.log ε₀ :=
      ⟨(min (Real.log ε) (Real.log ε₀) - 1 : ℝ), by
        simp only [Complex.ofReal_re]; linarith [min_le_left (Real.log ε) (Real.log ε₀)], by
        simp only [Complex.ofReal_re]; linarith [min_le_right (Real.log ε) (Real.log ε₀)]⟩
    obtain rfl : q = q₀ := by
      by_contra hne
      have := hnear s hs
      rw [if_neg hne] at this
      exact disjoint_left.1 (hOd hq hq₀ hne) this (hnear₀ s hs')
    refine ⟨ε, hε, hεr, fun t ht => hM'M ?_⟩
    have := hnear t ht
    rw [if_pos rfl] at this
    exact this.2
  -- the lift
  set Ψ : ℂ → X := fun z => if z = a then q₀ else σ (Complex.log (z - a))
  have hΨ : ∀ s ∈ C, Ψ (a + Complex.exp s) = σ s := fun s hs => by
    simp only [Ψ, if_neg (hmem s hs).2, add_sub_cancel_left]
    refine hexp _ ?_ s hs (Complex.exp_log (Complex.exp_ne_zero s))
    have := hlog _ (hmem s hs).2 (hmem s hs).1
    rwa [add_sub_cancel_left] at this
  refine ⟨Ψ, fun z hz => ?_, fun z hz => ?_, hΨ⟩
  · by_cases hza : z = a
    · subst hza
      intro M hM
      rw [show Ψ z = q₀ from if_pos rfl] at hM
      obtain ⟨ε, hε, hεr, hεM⟩ := hlim M hM
      refine mem_map.2 (mem_of_superset (inter_mem (nhdsWithin_le_nhds (ball_mem_nhds z hε))
        self_mem_nhdsWithin) fun w hw => ?_)
      show Ψ w ∈ M
      by_cases hwa : w = z
      · subst hwa
        rw [show Ψ w = q₀ from if_pos rfl]
        exact mem_of_mem_nhds hM
      · simp only [Ψ, if_neg hwa]
        refine hεM _ ?_
        rw [Complex.log_re]
        exact Real.log_lt_log (norm_pos_iff.2 (sub_ne_zero.2 hwa))
          (by rw [← dist_eq_norm]; exact hw.1)
    · -- a branch of the logarithm about the point
      set L : ℂ → ℂ := fun w => Complex.log (z - a) + Complex.log ((w - a) / (z - a))
      have hza' : z - a ≠ 0 := sub_ne_zero.2 hza
      have hc : ContinuousAt L z := by
        refine continuousAt_const.add ((continuousAt_clog ?_).comp (by fun_prop))
        rw [div_self hza']
        exact Complex.one_mem_slitPlane
      have hev : ∀ᶠ w in 𝓝[closedBall a r] z, Ψ w = σ (L w) ∧ L w ∈ C := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hza), self_mem_nhdsWithin]
          with w hw hwb
        have hwa : w - a ≠ 0 := sub_ne_zero.2 hw
        have hexpL : Complex.exp (L w) = w - a := by
          simp only [L, Complex.exp_add, Complex.exp_log hza',
            Complex.exp_log (div_ne_zero hwa hza')]
          field_simp
        have hLC : L w ∈ C := by
          show (L w).re ≤ _
          rw [← Real.log_exp (L w).re, ← Complex.norm_exp, hexpL]
          exact Real.log_le_log (norm_pos_iff.2 hwa)
            (by rwa [mem_closedBall, dist_eq_norm] at hwb)
        refine ⟨?_, hLC⟩
        rw [← hΨ _ hLC, hexpL, add_sub_cancel]
      have hz' : Ψ z = σ (L z) ∧ L z ∈ C := hev.self_of_nhdsWithin hz
      refine Tendsto.congr' (hev.mono fun w hw => hw.1.symm) ?_
      rw [hz'.1]
      exact (hσ _ hz'.2).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hc.tendsto.mono_left nhdsWithin_le_nhds, hev.mono fun w hw => hw.2⟩)
  · by_cases hza : z = a
    · subst hza
      rw [show Ψ z = q₀ from if_pos rfl]
      exact hq₀
    · simp only [Ψ, if_neg hza]
      rw [hσv _ (hlog z hza hz), Complex.exp_log (sub_ne_zero.2 hza), add_sub_cancel]

end DiscBranchedCover.IsDiscMap
