/-
The lower handlebody of a gradient-like field and its exit map to the surface.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.GradientFlow

/-!
# The lower handlebody of a gradient-like field

Below a level `c` let a gradient-like field have one standard zero `a₀` of index `0` and standard
zeros `a i` of index `1`, in coordinates in which the stable line is the first axis.  The points
below the level which never reach it form the core: the zeros and the stable lines.  Every other
point reaches it exactly once, at a time depending continuously on the point.  Points near the
core other than `a₀` reach it near the lower circles, the points of the level which flow back to
some `a i`, and flowed back for a long time the whole handlebody lies near the core.

## Main definitions and results

* `FloerAnalysis.SpinClass.LowerFlow`: the data.
* `FloerAnalysis.SpinClass.LowerFlow.continuousAt_exit`: the exit map is continuous.
* `FloerAnalysis.SpinClass.LowerFlow.eventually_exit_mem`: exits near the core are near the
  circles.
* `FloerAnalysis.SpinClass.LowerFlow.exists_time_mapsTo`: the handlebody flows back to the core.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace FloerAnalysis.SpinClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}

/-- A gradient-like field below a level, with its flow and its standard zeros there. -/
structure LowerFlow (w : ∀ q : M, TangentSpace (𝓡 3) q) (g : ℕ) where
  /-- The flow. -/
  Θ : ℝ → M → M
  /-- The flow is smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2
  /-- It starts at the point. -/
  flow_zero : ∀ q, Θ 0 q = q
  /-- Its orbits are trajectories. -/
  integral : ∀ q, IsMIntegralCurve (fun t => Θ t q) w
  /-- It is a flow. -/
  flow_add : ∀ s t q, Θ (s + t) q = Θ s (Θ t q)
  /-- The field is smooth. -/
  field_smooth : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M)
  /-- The function. -/
  f : M → ℝ
  /-- The level. -/
  c : ℝ
  /-- The function is smooth. -/
  f_smooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f
  /-- It increases along the field. -/
  increasing : ∀ q, w q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (w q))
  /-- The source. -/
  a₀ : M
  /-- The saddles. -/
  a : Fin g → M
  /-- The chart at the source. -/
  e₀ : OpenPartialHomeomorph M R3
  /-- The charts at the saddles. -/
  e : Fin g → OpenPartialHomeomorph M R3
  /-- There are finitely many zeros. -/
  finite : {q | w q = 0}.Finite
  /-- Those below the level. -/
  zero_iff : ∀ q, f q ≤ c → (w q = 0 ↔ q = a₀ ∨ ∃ i, q = a i)
  /-- The source is a zero. -/
  field_a₀ : w a₀ = 0
  /-- The saddles are zeros. -/
  field_a : ∀ i, w (a i) = 0
  /-- The source is below. -/
  a₀_lt : f a₀ < c
  /-- The saddles are below. -/
  a_lt : ∀ i, f (a i) < c
  /-- The saddles are distinct. -/
  injective : Function.Injective a
  /-- The source is no saddle. -/
  a₀_ne : ∀ i, a i ≠ a₀
  /-- The chart at the source is about it. -/
  mem_e₀ : a₀ ∈ e₀.source
  /-- Centred at it. -/
  e₀_a₀ : e₀ a₀ = 0
  /-- The field is radial there. -/
  linear₀ : IsLinearIn w e₀ fun _ => 1
  /-- The chart at a saddle is about it. -/
  mem_e : ∀ i, a i ∈ (e i).source
  /-- Centred at it. -/
  e_a : ∀ i, e i (a i) = 0
  /-- The field is diagonal there, the first axis stable. -/
  linear : ∀ i, IsLinearIn w (e i) ![-1, 1, 1]

namespace LowerFlow

variable {w : ∀ q : M, TangentSpace (𝓡 3) q} (F : LowerFlow w g)

/-- The level. -/
def level : Set M := {q | F.f q = F.c}

/-- The handlebody. -/
def below : Set M := {q | F.f q ≤ F.c}

/-- The points whose trajectories meet the level. -/
def crossing : Set M := {q | ∃ t, F.f (F.Θ t q) = F.c}

/-- The core of the handlebody. -/
def core : Set M := F.below \ F.crossing

open Classical in
/-- The time at which the level is met, `0` if it never is. -/
def time (q : M) : ℝ := if h : q ∈ F.crossing then h.choose else 0

/-- The point of the level on the trajectory. -/
def exit (q : M) : M := F.Θ (F.time q) q

/-- The points of the level which flow back to a saddle. -/
def circle (i : Fin g) : Set M :=
  {q | q ∈ F.level ∧ Tendsto (fun t => F.Θ t q) atBot (𝓝 (F.a i))}

theorem continuous_flow : Continuous fun p : ℝ × M => F.Θ p.1 p.2 := F.contMDiff.continuous

theorem continuous_flow_at (t : ℝ) : Continuous (F.Θ t) :=
  F.continuous_flow.comp (continuous_const.prodMk continuous_id)

theorem flow_neg (t : ℝ) (q : M) : F.Θ (-t) (F.Θ t q) = q := by
  rw [← F.flow_add, neg_add_cancel, F.flow_zero]

theorem mdifferentiable_f : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) F.f :=
  F.f_smooth.mdifferentiable (by simp)

theorem mem_below_of_level {q : M} (h : q ∈ F.level) : q ∈ F.below := le_of_eq h

theorem mem_crossing_of_level {q : M} (h : q ∈ F.level) : q ∈ F.crossing :=
  ⟨0, by rw [F.flow_zero]; exact h⟩

theorem flow_mem_crossing {q : M} (h : q ∈ F.crossing) (t : ℝ) : F.Θ t q ∈ F.crossing := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s - t, by rw [← F.flow_add, sub_add_cancel]; exact hs⟩

theorem isClosed_below : IsClosed F.below := isClosed_le F.f_smooth.continuous continuous_const

theorem isClosed_level : IsClosed F.level := isClosed_eq F.f_smooth.continuous continuous_const

variable [T2Space M]

/-- The function increases along the trajectory of a point which is not a zero. -/
theorem strictMono_flow {q : M} (hq : w q ≠ 0) : StrictMono fun t => F.f (F.Θ t q) :=
  strictMono_of_deriv_pos fun t => by
    rw [show (fun t => F.f (F.Θ t q)) = F.f ∘ fun t => F.Θ t q from rfl,
      (hasDerivAt_comp F.mdifferentiable_f (F.integral q) t).deriv]
    refine F.increasing _ fun h => hq ?_
    have hc : ∀ s, F.Θ s q = F.Θ t q := fun s => congrFun
      (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (F.field_smooth.of_le (by simp))
        (F.integral q) (isMIntegralCurve_const h) (t₀ := t) rfl) s
    rwa [← hc 0, F.flow_zero] at h

/-- A zero stays where it is. -/
theorem flow_of_zero {q : M} (hq : w q = 0) (t : ℝ) : F.Θ t q = q := by
  have h0 : w (F.Θ 0 q) = 0 := by rwa [F.flow_zero]
  have := congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    (F.field_smooth.of_le (by simp)) (F.integral q) (isMIntegralCurve_const h0) (t₀ := 0) rfl) t
  rwa [F.flow_zero] at this

omit [T2Space M] in
/-- A zero below the level does not meet it. -/
theorem ne_zero_of_level {q : M} (h : q ∈ F.level) : w q ≠ 0 := fun h0 => by
  rcases (F.zero_iff q h.le).1 h0 with rfl | ⟨i, rfl⟩
  exacts [F.a₀_lt.ne h, (F.a_lt i).ne h]

theorem ne_zero_of_crossing {q : M} (h : q ∈ F.crossing) : w q ≠ 0 := fun h0 => by
  obtain ⟨t, ht⟩ := h
  rw [F.flow_of_zero h0] at ht
  exact F.ne_zero_of_level ht h0

omit [T2Space M] in
/-- The level is met at the time of the point. -/
theorem exit_mem_level {q : M} (h : q ∈ F.crossing) : F.exit q ∈ F.level := by
  show F.f (F.Θ (F.time q) q) = F.c
  rw [LowerFlow.time, dif_pos h]
  exact h.choose_spec

/-- Only then. -/
theorem time_eq {q : M} {t : ℝ} (ht : F.f (F.Θ t q) = F.c) : F.time q = t :=
  (F.strictMono_flow (F.ne_zero_of_crossing ⟨t, ht⟩)).injective
    ((show F.f (F.Θ (F.time q) q) = F.c from F.exit_mem_level ⟨t, ht⟩).trans ht.symm)

theorem exit_eq {q : M} {t : ℝ} (ht : F.f (F.Θ t q) = F.c) : F.exit q = F.Θ t q := by
  rw [exit, F.time_eq ht]

theorem exit_level {q : M} (h : q ∈ F.level) : F.exit q = q := by
  have h' : F.f (F.Θ 0 q) = F.c := by rw [F.flow_zero]; exact h
  rw [F.exit_eq h', F.flow_zero]

theorem time_flow {q : M} (h : q ∈ F.crossing) (t : ℝ) : F.time (F.Θ t q) = F.time q - t :=
  F.time_eq (by rw [← F.flow_add, sub_add_cancel]; exact F.exit_mem_level h)

theorem exit_flow {q : M} (h : q ∈ F.crossing) (t : ℝ) : F.exit (F.Θ t q) = F.exit q := by
  rw [exit, F.time_flow h, ← F.flow_add, sub_add_cancel, exit]

/-- Below the level the time is not negative. -/
theorem time_nonneg {q : M} (hb : q ∈ F.below) (h : q ∈ F.crossing) : 0 ≤ F.time q := by
  by_contra hn
  have hlt := F.strictMono_flow (F.ne_zero_of_crossing h) (not_le.1 hn)
  simp only [F.flow_zero, (show F.f (F.Θ (F.time q) q) = F.c from F.exit_mem_level h)] at hlt
  exact (not_lt.2 hb) hlt

/-- Above the level it is not positive; so a trajectory below it for some time stays. -/
theorem flow_mem_below {q : M} (hb : q ∈ F.below) {t : ℝ} (ht : t ≤ 0) : F.Θ t q ∈ F.below := by
  by_cases hq : w q = 0
  · rwa [F.flow_of_zero hq]
  · have h := (F.strictMono_flow hq).monotone ht
    simp only [F.flow_zero] at h
    exact le_trans h hb

/-- The points whose trajectories meet the level form an open set on which the time is
continuous. -/
theorem eventually_time {q : M} (h : q ∈ F.crossing) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 q, p ∈ F.crossing ∧ |F.time p - F.time q| < ε := by
  have hm := F.strictMono_flow (F.ne_zero_of_crossing h)
  have hex : F.f (F.Θ (F.time q) q) = F.c := F.exit_mem_level h
  have hlo : F.f (F.Θ (F.time q - ε / 2) q) < F.c := hex ▸ hm (by linarith)
  have hhi : F.c < F.f (F.Θ (F.time q + ε / 2) q) := hex ▸ hm (by linarith)
  filter_upwards [(F.f_smooth.continuous.comp (F.continuous_flow_at _)).continuousAt.eventually
      (Iio_mem_nhds hlo), (F.f_smooth.continuous.comp (F.continuous_flow_at _)).continuousAt.eventually
      (Ioi_mem_nhds hhi)] with p hp hp'
  obtain ⟨t, ht, hte⟩ := intermediate_value_Ioo (show F.time q - ε / 2 ≤ F.time q + ε / 2 by linarith)
    ((F.f_smooth.continuous.comp (F.continuous_flow.comp (continuous_id.prodMk
      (continuous_const (y := p))))).continuousOn) ⟨hp, hp'⟩
  have hte' : F.f (F.Θ t p) = F.c := hte
  refine ⟨⟨t, hte'⟩, ?_⟩
  rw [F.time_eq hte', abs_sub_lt_iff]
  constructor <;> linarith [ht.1, ht.2]

theorem isOpen_crossing : IsOpen F.crossing :=
  isOpen_iff_mem_nhds.2 fun _ hq => (F.eventually_time hq one_pos).mono fun _ hp => hp.1

theorem continuousAt_time {q : M} (h : q ∈ F.crossing) : ContinuousAt F.time q :=
  Metric.tendsto_nhds.2 fun _ hε => (F.eventually_time h hε).mono fun _ hp => hp.2

/-- The exit map is continuous. -/
theorem continuousAt_exit {q : M} (h : q ∈ F.crossing) : ContinuousAt F.exit q :=
  F.continuous_flow.continuousAt.comp ((F.continuousAt_time h).prodMk continuousAt_id)

theorem continuousOn_exit : ContinuousOn F.exit F.crossing := fun _ h =>
  (F.continuousAt_exit h).continuousWithinAt

theorem continuousOn_time : ContinuousOn F.time F.crossing := fun _ h =>
  (F.continuousAt_time h).continuousWithinAt

theorem isClosed_core : IsClosed F.core := F.isClosed_below.sdiff F.isOpen_crossing

variable [CompactSpace M]

/-- A point of the core which is not a zero tends forwards to a saddle. -/
theorem exists_saddle_atTop {q : M} (hq : q ∈ F.core) (h0 : w q ≠ 0) :
    ∃ i, Tendsto (fun t => F.Θ t q) atTop (𝓝 (F.a i)) := by
  obtain ⟨p, hp, hlim, hlt⟩ := exists_tendsto_atTop F.field_smooth F.mdifferentiable_f F.finite
    (fun _ => Iff.rfl) F.increasing (F.integral q) (by rw [F.flow_zero]; exact h0)
  have hle : F.f p ≤ F.c := by
    by_contra hgt
    obtain ⟨T, hT⟩ := ((F.f_smooth.continuous.tendsto p).comp hlim).eventually
      (lt_mem_nhds (not_le.1 hgt)) |>.and (eventually_ge_atTop 0) |>.exists
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc hT.2
      ((F.f_smooth.continuous.comp (F.continuous_flow.comp
        (continuous_id.prodMk (continuous_const (y := q))))).continuousOn)
      (show F.c ∈ Icc (F.f (F.Θ 0 q)) (F.f (F.Θ T q)) from
        ⟨by rw [F.flow_zero]; exact hq.1, hT.1.le⟩)
    exact hq.2 ⟨t, ht⟩
  rcases (F.zero_iff p hle).1 hp with rfl | ⟨i, rfl⟩
  · obtain ⟨T, hT0, hT⟩ := exists_ray_atTop F.linear₀ (fun _ => Or.inl rfl) F.mem_e₀ F.e₀_a₀
      (F.integral q) hlim
    have hT' : F.Θ T q = F.a₀ := F.e₀.injOn (hT T le_rfl).1 F.mem_e₀ (by
      rw [F.e₀_a₀]; ext i; exact hT0 i rfl)
    refine absurd ?_ h0
    rw [← F.flow_neg T q, hT', F.flow_of_zero F.field_a₀]
    exact F.field_a₀
  · exact ⟨i, hlim⟩

/-- A point of the level flows back to the source or to a saddle. -/
theorem tendsto_atBot_of_level {q : M} (h : q ∈ F.level) :
    Tendsto (fun t => F.Θ t q) atBot (𝓝 F.a₀) ∨ ∃ i, q ∈ F.circle i := by
  obtain ⟨p, hp, hlim, hlt⟩ := exists_tendsto_atBot F.field_smooth F.mdifferentiable_f F.finite
    (fun _ => Iff.rfl) F.increasing (F.integral q)
    (by rw [F.flow_zero]; exact F.ne_zero_of_level h)
  have hle : F.f p ≤ F.c := by
    have := hlt 0
    rw [F.flow_zero] at this
    exact this.le.trans h.le
  rcases (F.zero_iff p hle).1 hp with rfl | ⟨i, rfl⟩
  exacts [Or.inl hlim, Or.inr ⟨i, h, hlim⟩]

omit [CompactSpace M] in
/-- Round balls about the source are carried into themselves by the flow backwards. -/
theorem flow_mem_ball₀ {ρ : ℝ} (hρ : ball 0 ρ ⊆ F.e₀.target) {y : R3} (hy : y ∈ ball (0 : R3) ρ)
    {t : ℝ} (ht : t ≤ 0) : F.Θ t (F.e₀.symm y) = F.e₀.symm (Real.exp t • y) := by
  set δ : ℝ := min 1 (Real.log (ρ / (‖y‖ + (ρ - ‖y‖) / 2))) with hδ
  have hy' : ‖y‖ < ρ := mem_ball_zero_iff.1 hy
  have hm : 0 < ‖y‖ + (ρ - ‖y‖) / 2 := by linarith [norm_nonneg y]
  have hδ0 : 0 < δ := lt_min one_pos (Real.log_pos ((one_lt_div hm).2 (by linarith)))
  have h := F.linear₀.eq_symm F.field_smooth (F.integral (F.e₀.symm y)) (u := y) (a := t - 1)
    (b := δ) (t₀ := 0) ⟨by linarith, hδ0⟩ (by simp [F.flow_zero]) (fun s hs => ?_) t
    ⟨by linarith, by linarith⟩
  · rw [h, sub_zero, expDiag_eq_smul (c := 1) (fun i => Or.inl rfl), one_mul]
  · rw [sub_zero, expDiag_eq_smul (c := 1) (fun i => Or.inl rfl), one_mul]
    refine hρ ?_
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le]
    calc Real.exp s * ‖y‖ ≤ ρ / (‖y‖ + (ρ - ‖y‖) / 2) * ‖y‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg y)
          rw [← Real.exp_log (div_pos (by linarith [norm_nonneg y]) hm)]
          exact Real.exp_le_exp.2 (hs.2.le.trans (min_le_right _ _))
      _ < ρ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hm]
          nlinarith [norm_nonneg y]

/-- Uniformly on a compact set of the level off the circles, the flow backwards ends in a given
ball about the source. -/
theorem exists_time_back {K : Set M} (hK : IsCompact K) (hKl : K ⊆ F.level)
    (hKc : ∀ i, Disjoint K (F.circle i)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ball 0 ρ ⊆ F.e₀.target) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ q ∈ K, ∀ t ≤ -T, F.Θ t q ∈ F.e₀.symm '' ball 0 ρ := by
  set O : Set M := F.e₀.symm '' ball 0 ρ
  have hOo : IsOpen O := F.e₀.isOpen_image_symm_of_subset_target isOpen_ball hρ
  have hO : F.a₀ ∈ O := ⟨0, mem_ball_self hρ0, by rw [← F.e₀_a₀, F.e₀.left_inv F.mem_e₀]⟩
  have hinv : ∀ p ∈ O, ∀ t ≤ (0 : ℝ), F.Θ t p ∈ O := by
    rintro _ ⟨y, hy, rfl⟩ t ht
    refine ⟨Real.exp t • y, ?_, (F.flow_mem_ball₀ hρ hy ht).symm⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ht))
      (mem_ball_zero_iff.1 hy)
  obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n : ℕ => F.Θ (-(n : ℝ)) ⁻¹' O)
    (fun n => hOo.preimage (F.continuous_flow_at _)) (fun q hq => by
      rcases F.tendsto_atBot_of_level (hKl hq) with h | ⟨i, hi⟩
      · obtain ⟨n, hn⟩ := ((h.comp (tendsto_neg_atTop_atBot.comp
          tendsto_natCast_atTop_atTop)).eventually (hOo.mem_nhds hO)).exists
        exact mem_iUnion.2 ⟨n, hn⟩
      · exact absurd hi (disjoint_left.1 (hKc i) hq))
    (Monotone.directed_le fun m n hmn q hq => by
      have := hinv _ hq (-((n : ℝ) - m)) (by simp [hmn])
      rwa [← F.flow_add, show -((n : ℝ) - m) + -(m : ℝ) = -(n : ℝ) by ring] at this)
  refine ⟨n, n.cast_nonneg, fun q hq t ht => ?_⟩
  have := hinv _ (hn hq) (t + n) (by linarith)
  rwa [← F.flow_add, add_neg_cancel_right] at this

/-- **Exits near the core.**  Near a point of the core other than the source the points which
meet the level do so in any given open set containing the circles. -/
theorem eventually_exit_mem {p : M} (hp : p ∈ F.core) (hp0 : p ≠ F.a₀) {V : Set M} (hV : IsOpen V)
    (hVc : ∀ i, F.circle i ⊆ V) : ∀ᶠ q in 𝓝 p, q ∈ F.below → q ∈ F.crossing → F.exit q ∈ V := by
  obtain ⟨ρ, hρ0, hρ⟩ := nhds_basis_ball.mem_iff.1 (F.e₀.open_target.mem_nhds
    (F.e₀_a₀ ▸ F.e₀.map_source F.mem_e₀))
  -- a smaller ball avoiding `p`
  obtain ⟨r, hr0, hrρ, hrp⟩ : ∃ r, 0 < r ∧ r < ρ ∧ p ∉ F.e₀.symm '' closedBall 0 r := by
    by_cases hps : p ∈ F.e₀.source
    · have hne : 0 < ‖F.e₀ p‖ := norm_pos_iff.2 fun h => hp0 <|
        F.e₀.injOn hps F.mem_e₀ (h.trans F.e₀_a₀.symm)
      refine ⟨min (ρ / 2) (‖F.e₀ p‖ / 2), by positivity,
        (min_le_left _ _).trans_lt (by linarith), ?_⟩
      rintro ⟨y, hy, hyp⟩
      rw [mem_closedBall_zero_iff] at hy
      have hyt : y ∈ F.e₀.target := hρ (mem_ball_zero_iff.2
        (lt_of_le_of_lt (hy.trans (min_le_left _ _)) (by linarith)))
      rw [← hyp, F.e₀.right_inv hyt] at hne
      linarith [min_le_right (ρ / 2) (‖F.e₀ p‖ / 2), hyp ▸ hy, hne,
        show ‖F.e₀ p‖ = ‖y‖ by rw [← hyp, F.e₀.right_inv hyt]]
    · refine ⟨ρ / 2, by linarith, by linarith, ?_⟩
      rintro ⟨y, hy, rfl⟩
      exact hps (F.e₀.map_target (hρ (closedBall_subset_ball (by linarith) hy)))
  have hsub : ball (0 : R3) r ⊆ F.e₀.target := (ball_subset_ball hrρ.le).trans hρ
  set K : Set M := F.level \ V
  have hK : IsCompact K := (F.isClosed_level.sdiff hV).isCompact
  obtain ⟨T, hT0, hT⟩ := F.exists_time_back hK sdiff_subset
    (fun i => disjoint_left.2 fun q hq hi => hq.2 (hVc i hi)) hr0 hsub
  set S : Set M := F.e₀.symm '' closedBall 0 r ∪ (fun a : ℝ × M => F.Θ a.1 a.2) '' (Icc (-T) 0 ×ˢ K)
  have hS : IsClosed S := (((isCompact_closedBall _ _).image_of_continuousOn
    (F.e₀.continuousOn_symm.mono ((closedBall_subset_ball hrρ).trans hρ))).union
      ((isCompact_Icc.prod hK).image F.continuous_flow)).isClosed
  have hpS : p ∉ S := by
    rintro (h | ⟨⟨t, q⟩, ⟨-, hq⟩, rfl⟩)
    · exact hrp h
    · exact hp.2 (F.flow_mem_crossing (F.mem_crossing_of_level hq.1) t)
  filter_upwards [hS.isOpen_compl.mem_nhds hpS] with q hq hb hc
  by_contra hout
  have hK' : F.exit q ∈ K := ⟨F.exit_mem_level hc, hout⟩
  have hback : F.Θ (-F.time q) (F.exit q) = q := F.flow_neg _ _
  rcases le_total (F.time q) T with hle | hle
  · exact hq (Or.inr ⟨(-F.time q, F.exit q),
      ⟨⟨by linarith, by linarith [F.time_nonneg hb hc]⟩, hK'⟩, hback⟩)
  · exact hq (Or.inl (image_mono ball_subset_closedBall
      (hback ▸ hT _ hK' _ (by linarith))))

/-- **The handlebody flows back to the core.** -/
theorem exists_time_mapsTo {W : Set M} (hW : IsOpen W) (hcore : F.core ⊆ W) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ q ∈ F.below, F.Θ (-T) q ∈ W := by
  set K : Set M := F.below \ W
  have hK : IsCompact K := (F.isClosed_below.sdiff hW).isCompact
  have hKc : K ⊆ F.crossing := fun q hq => by
    by_contra h
    exact hq.2 (hcore ⟨hq.1, h⟩)
  obtain ⟨T₁, hT₁⟩ := hK.bddAbove_image (F.continuousOn_time.mono hKc)
  refine ⟨max 0 T₁ + 1, by positivity, fun q hq => ?_⟩
  by_contra hout
  have hmem : F.Θ (-(max 0 T₁ + 1)) q ∈ K :=
    ⟨F.flow_mem_below hq (by linarith [le_max_left 0 T₁]), hout⟩
  have hqc : q ∈ F.crossing := by
    have := F.flow_mem_crossing (hKc hmem) (max 0 T₁ + 1)
    rwa [← F.flow_add, add_neg_cancel, F.flow_zero] at this
  have := hT₁ ⟨_, hmem, rfl⟩
  rw [F.time_flow hqc] at this
  linarith [F.time_nonneg hq hqc, le_max_right 0 T₁]

end LowerFlow

end FloerAnalysis.SpinClass
