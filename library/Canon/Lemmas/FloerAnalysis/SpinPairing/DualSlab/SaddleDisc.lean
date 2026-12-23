/-
The unstable discs of the saddles form a disc system of the lower handlebody.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.Bands
import Canon.Lemmas.HeegaardFloer.AdmissibleCongr

/-!
# The discs of the saddles

In the coordinates at a saddle the unstable plane flows back to it along rays, and the stable
line forwards.  The plane within the radius, continued along the flow up to the level, is a disc
bounded by the lower circle of the saddle.  These discs are a disc system of the lower handlebody:
they consist of the saddles and of the points below the level which exit on a circle.

## Main results

* `FloerAnalysis.SpinPairing.flow_axis`, `FloerAnalysis.SpinPairing.exists_axis_near`
* `FloerAnalysis.SpinPairing.exists_saddle_discs`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function Topology FloerAnalysis.SpinClass FloerAnalysis.SpinClass.LowerFlow
  HeegaardFloer.HasChernPairing

noncomputable section

namespace FloerAnalysis.SpinPairing

section

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} (F : LowerFlow w g)
  {i : Fin g} {R : ℝ} (hR : F.IsRadius i R)

omit [T2Space M] in
/-- The saddle in the coordinates. -/
theorem point_zero : F.point i (0, 0) = F.a i := by
  rw [point, show axes ((0, 0) : ℝ × ℂ) = 0 from map_zero axes, ← F.e_a i,
    (F.e i).left_inv (F.mem_e i)]

include hR in
/-- The flow along the stable line. -/
theorem flow_axis {x t : ℝ} (hx : |x| ≤ R) (ht : 0 ≤ t) :
    F.Θ t (F.point i (x, 0)) = F.point i (Real.exp (-t) * x, 0) := by
  have he : ∀ s, expDiag ![-1, 1, 1] s (axes (x, 0)) = axes (Real.exp (-s) * x, 0) := fun s => by
    ext k
    fin_cases k <;> simp [expDiag, axes]
  have h := (F.linear i).eq_symm F.field_smooth (F.integral (F.point i (x, 0))) (u := axes (x, 0))
    (a := -Real.log 2) (b := t + 1) (t₀ := 0) ⟨by linarith [Real.log_pos one_lt_two], by linarith⟩
    (F.flow_zero _) (fun s hs => ?_) t ⟨by linarith [Real.log_pos one_lt_two], by linarith⟩
  · rwa [sub_zero, he] at h
  · rw [sub_zero, he]
    refine (hR.2 _ (mem_ball_zero_iff.2 ((norm_axes_le _).trans_lt ?_))).1
    have h2 : Real.exp (-s) ≤ 2 := by
      rw [← Real.exp_log two_pos]
      exact Real.exp_le_exp.2 (by linarith [hs.1])
    have h3 := mul_le_mul h2 hx (abs_nonneg x) two_pos.le
    simp only [norm_zero, add_zero, abs_mul, Real.abs_exp]
    linarith [hR.1]

include hR in
/-- The stable line flows to the saddle. -/
theorem tendsto_axis {x : ℝ} (hx : |x| ≤ R) :
    Tendsto (fun t => F.Θ t (F.point i (x, 0))) atTop (𝓝 (F.a i)) := by
  have h1 : Tendsto (fun t : ℝ => axes (Real.exp (-t) * x, (0 : ℂ))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const x
    rw [zero_mul] at h
    have h' : Tendsto (fun t : ℝ => (Real.exp (-t) * x, (0 : ℂ))) atTop (𝓝 (0, 0)) :=
      h.prodMk_nhds tendsto_const_nhds
    have := (axes.continuous.tendsto ((0 : ℝ), (0 : ℂ))).comp h'
    rwa [show axes ((0, 0) : ℝ × ℂ) = 0 from map_zero axes] at this
  have h2 := ((F.e i).continuousAt_symm
    (hR.2 0 (mem_ball_self (by linarith [hR.1]))).1).tendsto.comp h1
  rw [← F.e_a i, (F.e i).left_inv (F.mem_e i)] at h2
  exact h2.congr' ((eventually_ge_atTop 0).mono fun t ht => (flow_axis F hR hx ht).symm)

include hR in
/-- The flow in the unstable plane, from the sphere of the radius. -/
theorem point_plane {v : ℂ} (hv : ‖v‖ = 1) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ R) :
    F.point i (0, (r : ℂ) * v) = F.Θ (Real.log (r / R)) (F.point i (0, (R : ℂ) * v)) := by
  have hb : axes ((0, (R : ℂ) * v) : ℝ × ℂ) ∈ ball (0 : R3) (3 * R) :=
    mem_ball_zero_iff.2 ((norm_axes_le _).trans_lt (by
      rw [abs_zero, norm_mul, hv, Complex.norm_real, Real.norm_of_nonneg hR.1.le]
      linarith [hR.1]))
  rw [point, point, flow_plane hR hb (by simp [axes])
    (Real.log_nonpos (div_nonneg hr0.le hR.1.le) ((div_le_one hR.1).2 hr)),
    Real.exp_log (div_pos hr0 hR.1), ← map_smul]
  congr 2
  refine Prod.ext (by simp) ?_
  show _ = (r / R) • ((R : ℂ) * v)
  rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hR.1.ne']

variable [CompactSpace M]

/-- Every point of the core but the source is carried near a saddle on its stable line. -/
theorem exists_axis_near {p : M} (hp : p ∈ F.core) (hp0 : p ≠ F.a₀) {e : Fin g → ℝ}
    (he : ∀ i, 0 < e i) : ∃ (i : Fin g) (k x : ℝ), |x| < e i ∧ F.Θ k p = F.point i (x, 0) := by
  by_cases h0 : w p = 0
  · obtain ⟨i, hi⟩ := ((F.zero_iff p hp.1).1 h0).resolve_left hp0
    exact ⟨i, 0, 0, by simpa using he i, by rw [F.flow_zero, point_zero F, hi]⟩
  obtain ⟨i, hlim⟩ := F.exists_saddle_atTop hp h0
  obtain ⟨T, hT0, hT⟩ := exists_ray_atTop (F.linear i) (fun k => by fin_cases k <;> simp)
    (F.mem_e i) (F.e_a i) (F.integral p) hlim
  set y := F.e i (F.Θ T p)
  have hy1 : y 1 = 0 := hT0 1 rfl
  have hy2 : y 2 = 0 := hT0 2 rfl
  have hl : Tendsto (fun k : ℝ => Real.exp (T - k) * |y 0|) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using ((Real.tendsto_exp_atBot.comp
      (tendsto_atBot_add_const_left atTop T tendsto_neg_atTop_atBot)).mul_const |y 0|)
  obtain ⟨k, hk, hkT⟩ := ((hl.eventually (gt_mem_nhds (he i))).and (eventually_ge_atTop T)).exists
  refine ⟨i, k, Real.exp (T - k) * y 0, by rwa [abs_mul, Real.abs_exp], ?_⟩
  obtain ⟨hs, hek⟩ := hT k hkT
  rw [point, ← (F.e i).left_inv hs, hek]
  congr 1
  ext j
  fin_cases j <;> simp [axes, y, hy1, hy2]

end

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}

/-- The disc of one saddle. -/
theorem exists_saddle_disc (B : F.Bands L) (i : Fin g) (hC : IsCompact (F.circle i))
    (hne : (F.circle i).Nonempty) :
    ∃ P : closedBall (0 : ℂ) 1 → M, IsEmbedding P ∧
      range P = insert (F.a i) {q | q ∈ F.below ∧ q ∈ F.crossing ∧ F.exit q ∈ F.circle i} ∧
      ∀ z, P z ∈ F.level ↔ ‖(z : ℂ)‖ = 1 := by
  classical
  have hR := B.isRadius i
  set R := B.R i
  set y : ℂ → M := fun v => F.point i (0, (R : ℂ) * v)
  set τ : ℂ → ℝ := fun v => F.time (y v)
  have hcyl : ∀ v : ℂ, ‖v‖ = 1 → y v = F.cyl i R (0, v.arg) := fun v hv => by
    show F.point i _ = (F.e i).symm (cylPoint R 0 v.arg)
    rw [cylPoint_eq, point]
    congr 4
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I v, hv, Complex.ofReal_one, one_mul]
  have hcross : ∀ v : ℂ, ‖v‖ = 1 → y v ∈ F.crossing := fun v hv => by
    rw [hcyl v hv]
    exact B.crossing i 0 _ (by simpa using (B.ε_pos i).le)
  have hexit : ∀ v : ℂ, ‖v‖ = 1 → F.exit (y v) = F.annulus i R (0, v.arg) := fun v hv => by
    rw [hcyl v hv]
    rfl
  have hlow : ∀ v : ℂ, ‖v‖ ≤ 1 →
      axes ((0, (R : ℂ) * v) : ℝ × ℂ) ∈ (F.e i).target ∧ F.f (y v) < F.c := fun v hv =>
    (mem_target_of_small hR (Y := (0, (R : ℂ) * v)) (by rw [abs_zero]; linarith [hR.1]) (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.1.le]
      exact mul_le_of_le_one_right hR.1.le hv)).2
  have hτ : ∀ v : ℂ, ‖v‖ = 1 → 0 < τ v := fun v hv =>
    (F.time_nonneg (hlow v hv.le).2.le (hcross v hv)).lt_of_ne fun h => (hlow v hv.le).2.ne (by
      have he : F.f (F.Θ (F.time (y v)) (y v)) = F.c := F.exit_mem_level (hcross v hv)
      rwa [show F.time (y v) = 0 from h.symm, F.flow_zero] at he)
  have hyc : ContinuousOn y (closedBall 0 1) := fun v hv =>
    (ContinuousAt.comp (g := (F.e i).symm) (f := fun v : ℂ => axes ((0, (R : ℂ) * v) : ℝ × ℂ))
      ((F.e i).continuousAt_symm (hlow v (mem_closedBall_zero_iff.1 hv)).1)
      (by fun_prop)).continuousWithinAt
  set dir : ℂ → ℂ := fun z => z / (‖z‖ : ℂ)
  have hdir : ∀ z : ℂ, z ≠ 0 → ‖dir z‖ = 1 ∧ (‖z‖ : ℂ) * dir z = z := fun z hz => by
    refine ⟨?_, ?_⟩
    · simp [dir, hz]
    · exact mul_div_cancel₀ _ (by simpa using hz)
  -- the disc
  set P : ℂ → M := fun z => if ‖z‖ ≤ 1 / 2 then y (2 * z) else
    F.Θ ((2 * ‖z‖ - 1) * τ (dir z)) (y (dir z))
  set σ : ℂ → ℝ := fun z =>
    if ‖z‖ ≤ 1 / 2 then Real.log (2 * ‖z‖) else (2 * ‖z‖ - 1) * τ (dir z)
  have hP : ∀ z : ℂ, z ≠ 0 → P z = F.Θ (σ z) (y (dir z)) := fun z hz => by
    simp only [P, σ]
    split_ifs with h
    · obtain ⟨hd, hd'⟩ := hdir z hz
      have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
      show F.point i (0, (R : ℂ) * (2 * z)) = F.Θ _ (F.point i (0, (R : ℂ) * dir z))
      rw [show Real.log (2 * ‖z‖) = Real.log (2 * R * ‖z‖ / R) by
          rw [show 2 * R * ‖z‖ / R = 2 * ‖z‖ by field_simp [hR.1.ne']],
        ← point_plane F hR hd (r := 2 * R * ‖z‖) (by positivity [hR.1])
          (by nlinarith [hR.1])]
      congr 2
      conv_lhs => rw [← hd']
      push_cast
      ring
    · rfl
  have hσ : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → σ z ≤ τ (dir z) ∧ (σ z = τ (dir z) ↔ ‖z‖ = 1) := by
    intro z hz hz1
    have ht := hτ _ (hdir z hz).1
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    simp only [σ]
    split_ifs with h
    · have hl := Real.log_nonpos (show 0 ≤ 2 * ‖z‖ by positivity) (by linarith)
      exact ⟨by linarith, ⟨fun e => by linarith, fun e => by linarith⟩⟩
    · exact ⟨mul_le_of_le_one_left ht.le (by linarith), ⟨fun e => by nlinarith, fun e => by
        rw [e]; ring⟩⟩
  have hspec : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → P z ∈ F.crossing ∧
      F.time (P z) = τ (dir z) - σ z ∧ F.exit (P z) = F.annulus i R (0, (dir z).arg) ∧
      P z ∈ F.below ∧ (P z ∈ F.level ↔ ‖z‖ = 1) := by
    intro z hz hz1
    obtain ⟨hd, -⟩ := hdir z hz
    have hc : P z ∈ F.crossing := hP z hz ▸ F.flow_mem_crossing (hcross _ hd) _
    have ht : F.time (P z) = τ (dir z) - σ z := hP z hz ▸ F.time_flow (hcross _ hd) _
    have hm := F.strictMono_flow (F.ne_zero_of_crossing hc)
    have hb : P z ∈ F.below := by
      have h := hm.monotone (show 0 ≤ F.time (P z) by rw [ht]; linarith [(hσ z hz hz1).1])
      simp only [F.flow_zero] at h
      exact h.trans (le_of_eq (F.exit_mem_level hc))
    refine ⟨hc, ht, by rw [hP z hz, F.exit_flow (hcross _ hd), hexit _ hd], hb, ?_⟩
    rw [← (hσ z hz hz1).2]
    constructor
    · intro hl
      have h0 : F.time (P z) = 0 := F.time_eq (by rw [F.flow_zero]; exact hl)
      linarith
    · intro he
      have h0 : F.time (P z) = 0 := by rw [ht, he, sub_self]
      have h := F.exit_mem_level hc
      rwa [LowerFlow.exit, h0, F.flow_zero] at h
  have hPc : ContinuousOn P (closedBall 0 1) := by
    rw [show closedBall (0 : ℂ) 1 = closedBall 0 (1 / 2) ∪ {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} by
      ext z
      simp only [mem_closedBall_zero_iff, mem_union, mem_ofPred_eq]
      constructor
      · intro h
        rcases le_total ‖z‖ (1 / 2) with h' | h'
        exacts [Or.inl h', Or.inr ⟨h', h⟩]
      · rintro (h | h)
        exacts [by linarith, h.2]]
    have hclosed : IsClosed {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closedBall hclosed
    · refine ContinuousOn.congr (hyc.comp (continuousOn_const.mul continuousOn_id) fun z hz => ?_)
        fun z hz => if_pos (mem_closedBall_zero_iff.1 hz)
      rw [mem_closedBall_zero_iff] at hz ⊢
      show ‖(2 : ℂ) * z‖ ≤ 1
      rw [norm_mul, Complex.norm_ofNat]
      linarith
    · have hne' : ∀ z ∈ {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}, z ≠ 0 := fun z hz e => by
        norm_num [e] at hz
      have hdc : ContinuousOn dir {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
        continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
          fun z hz => by simpa using hne' z hz
      have hyd := hyc.comp hdc fun z hz =>
        mem_closedBall_zero_iff.2 (hdir z (hne' z hz)).1.le
      refine (F.continuous_flow.comp_continuousOn
        (((((continuous_const (y := (2 : ℝ))).mul continuous_norm).sub
          (continuous_const (y := (1 : ℝ)))).continuousOn.mul
          (F.continuousOn_time.comp hyd fun z hz => hcross _ (hdir z (hne' z hz)).1)).prodMk
            hyd)).congr fun z hz => ?_
      by_cases h : ‖z‖ ≤ 1 / 2
      · have hn : ‖z‖ = 1 / 2 := h.antisymm hz.1
        show P z = F.Θ ((2 * ‖z‖ - 1) * τ (dir z)) (y (dir z))
        rw [hP z (hne' z hz)]
        congr 1
        simp only [σ]
        rw [if_pos h, hn]
        norm_num
      · exact if_neg h
  have hP0 : P 0 = F.a i := by
    simp only [P, y, norm_zero, mul_zero]
    rw [if_pos (by norm_num)]
    exact point_zero F
  have hnot : F.a i ∉ F.crossing := fun h => F.ne_zero_of_crossing h (F.field_a i)
  have hinj : InjOn P (closedBall 0 1) := by
    intro z hz z' hz' e
    rw [mem_closedBall_zero_iff] at hz hz'
    by_cases h : z = 0
    · by_contra hne'
      subst h
      exact hnot (hP0 ▸ e ▸ (hspec z' (Ne.symm hne') hz').1)
    by_cases h' : z' = 0
    · subst h'
      exact absurd (hP0 ▸ e ▸ (hspec z h hz).1) hnot
    obtain ⟨-, ht, he, -⟩ := hspec z h hz
    obtain ⟨-, ht', he', -⟩ := hspec z' h' hz'
    rw [e] at ht he
    have hcp := equator_injective hR (he.symm.trans he')
    rw [cylPoint_eq, cylPoint_eq] at hcp
    have hd : dir z = dir z' := by
      have h1 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hR.1.ne')
        (congrArg Prod.snd (axes.injective hcp))
      have a := Complex.norm_mul_exp_arg_mul_I (dir z)
      have a' := Complex.norm_mul_exp_arg_mul_I (dir z')
      rw [(hdir z h).1, Complex.ofReal_one, one_mul] at a
      rw [(hdir z' h').1, Complex.ofReal_one, one_mul] at a'
      rw [← a, ← a', h1]
    have hs : σ z = σ z' := by
      rw [hd] at ht
      linarith
    have hn : ‖z‖ = ‖z'‖ := by
      have htp := hτ _ (hdir z h).1
      have hn0 : 0 < ‖z‖ := norm_pos_iff.2 h
      have hn0' : 0 < ‖z'‖ := norm_pos_iff.2 h'
      simp only [σ, ← hd] at hs
      split_ifs at hs with a b b
      · have := Real.log_injOn_pos (show 0 < 2 * ‖z‖ by positivity)
          (show 0 < 2 * ‖z'‖ by positivity) hs
        linarith
      · have := Real.log_nonpos (show 0 ≤ 2 * ‖z‖ by positivity) (by linarith)
        have := mul_pos (show 0 < 2 * ‖z'‖ - 1 by linarith) htp
        linarith
      · have := Real.log_nonpos (show 0 ≤ 2 * ‖z'‖ by positivity) (by linarith)
        have := mul_pos (show 0 < 2 * ‖z‖ - 1 by linarith) htp
        linarith
      · have := mul_right_cancel₀ htp.ne' hs
        linarith
    rw [← (hdir z h).2, ← (hdir z' h').2, hn, hd]
  refine ⟨fun z => P z, ((hPc.comp_continuous continuous_subtype_val fun z => z.2
    ).isClosedEmbedding fun z z' e => Subtype.ext (hinj z.2 z'.2 e)).isEmbedding,
    Subset.antisymm ?_ ?_, fun z => ?_⟩
  · rintro _ ⟨z, rfl⟩
    by_cases h : (z : ℂ) = 0
    · exact Or.inl (by show P z = _; rw [h, hP0])
    · obtain ⟨a, -, c, d, -⟩ := hspec _ h (mem_closedBall_zero_iff.1 z.2)
      exact Or.inr ⟨d, a, c ▸ (mem_circle_iff hR hC hne).2 ⟨_, rfl⟩⟩
  · rintro q (rfl | ⟨hb, hc, hq⟩)
    · exact ⟨⟨0, mem_closedBall_self zero_le_one⟩, hP0⟩
    obtain ⟨θ, hθ⟩ := (mem_circle_iff hR hC hne).1 hq
    set v : ℂ := Complex.exp (θ * Complex.I)
    have hv : ‖v‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hev : F.exit (y v) = F.exit q := by
      rw [← hθ, annulus]
      congr 1
      show (F.e i).symm _ = (F.e i).symm _
      rw [cylPoint_eq]
    have ht0 := F.time_nonneg hb hc
    have hq' : q = F.Θ (τ v - F.time q) (y v) := by
      rw [sub_eq_neg_add, F.flow_add]
      show q = F.Θ _ (F.exit (y v))
      rw [hev]
      exact (F.flow_neg _ _).symm
    have htp := hτ v hv
    obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
        (if r ≤ 1 / 2 then Real.log (2 * r) else (2 * r - 1) * τ v) = τ v - F.time q := by
      by_cases h : τ v - F.time q ≤ 0
      · refine ⟨Real.exp (τ v - F.time q) / 2, by positivity,
          by linarith [Real.exp_le_one_iff.2 h], ?_⟩
        rw [if_pos (by linarith [Real.exp_le_one_iff.2 h]),
          mul_div_cancel₀ _ two_ne_zero, Real.log_exp]
      · have hk : 0 < (τ v - F.time q) / τ v := div_pos (not_le.1 h) htp
        have hk1 : (τ v - F.time q) / τ v ≤ 1 := (div_le_one htp).2 (by linarith)
        refine ⟨((τ v - F.time q) / τ v + 1) / 2, by linarith, by linarith, ?_⟩
        rw [if_neg (by linarith)]
        field_simp
        ring
    have hnorm : ‖(r : ℂ) * v‖ = r := by
      rw [norm_mul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    refine ⟨⟨(r : ℂ) * v, mem_closedBall_zero_iff.2 (hnorm.trans_le hr1)⟩, ?_⟩
    show P _ = q
    have hdd : dir ((r : ℂ) * v) = v := by
      simp only [dir, hnorm]
      exact mul_div_cancel_left₀ v (Complex.ofReal_ne_zero.2 hr0.ne')
    rw [hP _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr0.ne') fun e => by simp [e] at hv), hdd,
      hq']
    congr 1
    simp only [σ, hdd, hnorm]
    exact hr
  · by_cases h : (z : ℂ) = 0
    · refine iff_of_false (fun hl => ?_) (by simp [h])
      have hl' : F.a i ∈ F.level := by
        show F.a i ∈ F.level
        rw [← hP0, ← h]
        exact hl
      exact hnot (F.mem_crossing_of_level hl')
    · exact (hspec _ h (mem_closedBall_zero_iff.1 z.2)).2.2.2.2

/-- **The discs of the saddles.** -/
theorem exists_saddle_discs (B : F.Bands L) {H H' : Set M} (hb : F.below = H)
    (hl : F.level = H ∩ H') {α : Fin g → Circle → M} (hα : ∀ i, IsEmbedding (α i))
    (hc : ∀ i, F.circle i = range (α i)) :
    ∃ D : Fin g → closedBall (0 : ℂ) 1 → M, IsDiscSystem H H' α D ∧
      (⋃ i, range (D i)) =
        range F.a ∪ {q | q ∈ F.below ∧ q ∈ F.crossing ∧ ∃ i, F.exit q ∈ F.circle i} := by
  have hC : ∀ i, IsCompact (F.circle i) := fun i => by
    rw [hc]
    exact isCompact_range (hα i).continuous
  have hne : ∀ i, (F.circle i).Nonempty := fun i => by
    rw [hc]
    exact range_nonempty _
  choose P hP hPr hPl using fun i => exists_saddle_disc B i (hC i) (hne i)
  let cb : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun u => ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hmem : ∀ i z, P i z ∈ F.below := fun i z => by
    rcases (hPr i).le (mem_range_self z) with h | h
    exacts [h ▸ (F.a_lt i).le, h.1]
  have hD : IsDiscSystem H H' (fun i => P i ∘ cb) P := by
    refine ⟨fun i => ⟨hP i, fun q ⟨z, e⟩ => hb ▸ e ▸ hmem i z, fun z => ?_, fun z u h =>
      congrArg (P i) (Subtype.ext h : z = cb u)⟩, fun i j hij => disjoint_left.2 ?_⟩
    · rw [← hPl i z, hl]
      exact (and_iff_right (hb ▸ hmem i z)).symm
    · intro q hqi hqj
      rw [hPr] at hqi hqj
      rcases hqi with hi | ⟨-, hi, hi'⟩ <;> rcases hqj with hj | ⟨-, hj, hj'⟩
      · exact hij (F.injective (hi.symm.trans hj))
      · exact F.ne_zero_of_crossing hj (hi ▸ F.field_a i)
      · exact F.ne_zero_of_crossing hi (hj ▸ F.field_a j)
      · exact hij (F.injective (tendsto_nhds_unique hi'.2 hj'.2))
  have he : ∀ i, IsEmbedding (P i ∘ cb) := fun i => (hP i).comp
    (cb.continuous.isClosedEmbedding fun u v h =>
      Circle.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) h)).isEmbedding
  have hr : ∀ i, range (α i) = range (P i ∘ cb) := fun i => by
    rw [← hc]
    ext q
    constructor
    · intro hq
      obtain ⟨z, rfl⟩ := (hPr i).ge (Or.inr ⟨F.mem_below_of_level hq.1,
        F.mem_crossing_of_level hq.1, by rwa [F.exit_level hq.1]⟩)
      exact ⟨⟨z, mem_sphere_zero_iff_norm.2 ((hPl i z).1 hq.1)⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      have hlev : P i (cb u) ∈ F.level := (hPl i _).2 (Circle.norm_coe u)
      rcases (hPr i).le (mem_range_self (cb u)) with h | ⟨-, -, h⟩
      · exact absurd (h ▸ hlev) fun h' => F.ne_zero_of_level h' (F.field_a i)
      · rwa [F.exit_level hlev] at h
  obtain ⟨D, hD', hU⟩ := hD.exists_of_range_eq he hα (τ := Equiv.refl _) hr
  refine ⟨D, hD', hU.trans ?_⟩
  ext q
  simp only [hPr, mem_iUnion, mem_insert_iff, mem_union, mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨i, h | ⟨a, b, c⟩⟩
    exacts [Or.inl ⟨i, h.symm⟩, Or.inr ⟨a, b, i, c⟩]
  · rintro (⟨i, h⟩ | ⟨a, b, i, c⟩)
    exacts [⟨i, Or.inl h.symm⟩, ⟨i, Or.inr ⟨a, b, c⟩⟩]

end FloerAnalysis.SpinPairing
