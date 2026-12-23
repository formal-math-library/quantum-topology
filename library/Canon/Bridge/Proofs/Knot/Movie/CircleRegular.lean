import Canon.Bridge.Proofs.Knot.Movie.CircleShape
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Births and deaths without further critical points

A cobordism with one circle over a disc is isotopic, relative to its ends, to one of the same shape
on which the time has a single critical point over the disc, non-degenerate: a small shear of the
time by a signed multiple of the squared distance from the centre removes all the others.

## Main results

* `Canon.LinkCobordism.IsCircleShape.exists_regular`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff Manifold

namespace Canon

/-- The second derivative along a line through the origin is the second differential there. -/
theorem deriv_deriv_line {g : ℝ × ℝ → ℝ} (hg : ContDiffAt ℝ ∞ g 0) (v : ℝ × ℝ) :
    deriv (deriv fun s : ℝ => g (s • v)) 0 = fderiv ℝ (fderiv ℝ g) 0 v v := by
  have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ => r • v) v s := fun s => by
    simpa using (hasDerivAt_id s).smul_const v
  have h2 : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ 2 g y :=
    (hg.of_le (WithTop.coe_le_coe.2 le_top)).eventually (by simp)
  have hev : deriv (fun r : ℝ => g (r • v)) =ᶠ[𝓝 (0 : ℝ)] fun s => fderiv ℝ g (s • v) v := by
    have ht : Tendsto (fun r : ℝ => r • v) (𝓝 0) (𝓝 (0 : ℝ × ℝ)) := by
      simpa using (hline 0).continuousAt.tendsto
    filter_upwards [ht.eventually h2] with s hs
    exact ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hline s)).deriv
  rw [hev.deriv_eq]
  have hd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) 0) 0 :=
    ((hg.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
        (by simp)).hasFDerivAt
  have := (hd.comp_hasDerivAt_of_eq (0 : ℝ) (hline 0) (by simp)).clm_apply
    (hasDerivAt_const (0 : ℝ) v)
  simpa using this.deriv

namespace LinkCobordism

variable {L₀ L₁ : Link}

namespace IsCircleShape

variable {S : LinkCobordism L₀ L₁} {K : Set (EuclideanSpace ℝ (Fin 3))} {c : ℝ × ℝ}
  {r h τ σ : ℝ} {ρ : ℝ → ℝ}

/-- The part of the surface over the disc is compact. -/
theorem isCompact_over (S : LinkCobordism L₀ L₁) (c : ℝ × ℝ) (r : ℝ) :
    IsCompact (S.carrier ∩ shadowPoint ⁻¹' roundDisc c r) :=
  S.isCompact.inter_right ((isClosed_le (by fun_prop) continuous_const).preimage
    (by unfold shadowPoint; fun_prop))

/-- A radius cannot both rise and fall at a time of the circle. -/
theorem not_risesNear_and_fallsNear (hS : S.IsCircleShape K c r h τ σ ρ) {t : ℝ}
    (ht : t ∈ times τ σ) (ht1 : t ∈ Ioo (0 : ℝ) 1) :
    ¬ (RisesNear ρ τ σ t ∧ FallsNear ρ τ σ t) := by
  rintro ⟨⟨a, ha, hup⟩, ⟨b, hb, hdown⟩⟩
  have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), t + σ * e ∈ Icc (0 : ℝ) 1 ∧
      t + σ * e ∈ Metric.ball t a ∧ t + σ * e ∈ Metric.ball t b := by
    have hlim : Tendsto (fun e : ℝ => t + σ * e) (𝓝[>] 0) (𝓝 t) :=
      (Continuous.tendsto' (by fun_prop) 0 t (by simp)).mono_left nhdsWithin_le_nhds
    exact ((hlim.eventually (Icc_mem_nhds ht1.1 ht1.2)).and
      ((hlim.eventually (Metric.ball_mem_nhds t ha)).and
        (hlim.eventually (Metric.ball_mem_nhds t hb))))
  obtain ⟨e, ⟨he, hea, heb⟩, he0 : 0 < e⟩ := (hev.and self_mem_nhdsWithin).exists
  have hmem : t + σ * e ∈ times τ σ := ⟨he, by
    rcases hS.sign with rfl | rfl <;> nlinarith [ht.2]⟩
  have h₁ : t ∈ times τ σ ∩ Metric.ball t a := ⟨ht, Metric.mem_ball_self ha⟩
  have h₂ : t ∈ times τ σ ∩ Metric.ball t b := ⟨ht, Metric.mem_ball_self hb⟩
  rcases hS.sign with rfl | rfl
  · exact (hup h₁ ⟨hmem, hea⟩ (by linarith)).asymm (hdown h₂ ⟨hmem, heb⟩ (by linarith))
  · exact (hup ⟨hmem, hea⟩ h₁ (by linarith)).asymm (hdown ⟨hmem, heb⟩ h₂ (by linarith))

/-- At the time of the change the radius grows away from it. -/
theorem sign_time (hS : S.IsCircleShape K c r h τ σ ρ) :
    (RisesNear ρ τ σ τ → σ = 1) ∧ (FallsNear ρ τ σ τ → σ = -1) := by
  have hτ : τ ∈ times τ σ := ⟨Ioo_subset_Icc_self hS.time_mem, by simp⟩
  have hnext : ∀ a > 0, ∃ u ∈ times τ σ ∩ Metric.ball τ a, 0 < σ * (u - τ) ∧ 0 < ρ u := by
    intro a ha
    have hlim : Tendsto (fun e : ℝ => τ + σ * e) (𝓝[>] 0) (𝓝 τ) :=
      (Continuous.tendsto' (by fun_prop) 0 τ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨e, ⟨he, hea⟩, he0⟩ := (((hlim.eventually (Icc_mem_nhds hS.time_mem.1 hS.time_mem.2)).and
      (hlim.eventually (Metric.ball_mem_nhds τ ha))).and self_mem_nhdsWithin).exists
    have hside : 0 < σ * (τ + σ * e - τ) := by rcases hS.sign with rfl | rfl <;> simpa using he0
    exact ⟨_, ⟨⟨he, hside.le⟩, hea⟩, hside, (hS.after _ he hside).1⟩
  constructor
  · rintro ⟨a, ha, hm⟩
    obtain ⟨u, hu, hside, hpos⟩ := hnext a ha
    refine hS.sign.resolve_right fun e => ?_
    have := hm hu ⟨hτ, Metric.mem_ball_self ha⟩ (by subst e; linarith)
    linarith [hS.rho_time]
  · rintro ⟨a, ha, hm⟩
    obtain ⟨u, hu, hside, hpos⟩ := hnext a ha
    refine hS.sign.resolve_left fun e => ?_
    have := hm ⟨hτ, Metric.mem_ball_self ha⟩ hu (by subst e; linarith)
    linarith [hS.rho_time]

/-- Near the ends the surface over the disc has the upward vector as a tangent vector. -/
def IsUprightAtEnds (S : LinkCobordism L₀ L₁) (c : ℝ × ℝ) (r : ℝ) : Prop :=
  ∀ p ∈ S.carrier, shadowPoint p ∈ roundDisc c r → p.2 ∉ Ioo (0 : ℝ) 1 →
    ∀ᶠ q in 𝓝[S.carrier] p, ((0, 1) : SpaceTime) ∈ tangentSpan S.carrier q

/-- The times of the critical points over the disc form a compact set inside the slab. -/
theorem isCompact_criticalTimes (hup : IsUprightAtEnds S c r) :
    IsCompact ((fun q : SpaceTime => q.2) '' {q | q ∈ S.carrier ∧ shadowPoint q ∈ roundDisc c r ∧
      S.IsCriticalPoint q}) ∧
      ∀ q, q ∈ S.carrier → shadowPoint q ∈ roundDisc c r → S.IsCriticalPoint q →
        q.2 ∈ Ioo (0 : ℝ) 1 := by
  have hint : ∀ q, q ∈ S.carrier → shadowPoint q ∈ roundDisc c r → S.IsCriticalPoint q →
      q.2 ∈ Ioo (0 : ℝ) 1 := fun q hq hd hc => by_contra fun hn =>
    one_ne_zero (hc.2 _ ((hup q hq hd hn).self_of_nhdsWithin hq))
  refine ⟨?_, hint⟩
  set P := S.carrier ∩ shadowPoint ⁻¹' roundDisc c r
  have hP : IsCompact P := isCompact_over S c r
  have hsub : {q | q ∈ S.carrier ∧ shadowPoint q ∈ roundDisc c r ∧ S.IsCriticalPoint q} ⊆ P :=
    fun q hq => ⟨hq.1, hq.2.1⟩
  refine ((hP.of_isClosed_subset ?_ hsub).image continuous_snd)
  refine isClosed_of_closure_subset fun q hq => ?_
  have hqP : q ∈ P := hP.isClosed.closure_subset (closure_mono hsub hq)
  refine ⟨hqP.1, hqP.2, by_contra fun hn => ?_⟩
  have hno : ∀ᶠ x in 𝓝 (0 : ℝ) ×ˢ 𝓝[S.carrier] q,
      ¬ S.IsShearCritical (fun _ => (0 : ℝ)) x.1 x.2 := by
    by_cases hi : q.2 ∈ Ioo (0 : ℝ) 1
    · exact eventually_not_isShearCritical contDiff_const hqP.1 hi hn
    · exact eventually_not_isShearCritical_of_upward contDiff_const (hup q hqP.1 hqP.2 hi)
  have h0 := ((tendsto_const_nhds (x := (0 : ℝ))).prodMk tendsto_id).eventually hno
  obtain ⟨O, hO, hOq, hOsub⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h0)
  obtain ⟨w, hwO, hw⟩ := mem_closure_iff.1 hq O hOq hOsub
  exact hO w hwO hw.1 ((isShearCritical_zero_iff (B := fun _ => (0 : ℝ)) hw.1).2 hw.2.2)

/-- A smooth weight of the time, nought at the ends, has at each critical time over the disc the
sign of the monotonicity of the radius. -/
theorem exists_weight (hS : S.IsCircleShape K c r h τ σ ρ) (hup : IsUprightAtEnds S c r) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ β 0 = 0 ∧ β 1 = 0 ∧
      ∀ q, q ∈ S.carrier → shadowPoint q ∈ roundDisc c r → S.IsCriticalPoint q →
        (RisesNear ρ τ σ q.2 → 0 < β q.2) ∧ (FallsNear ρ τ σ q.2 → β q.2 < 0) := by
  obtain ⟨hZc, hint⟩ := isCompact_criticalTimes hup
  set Z : Set ℝ := (fun q : SpaceTime => q.2) '' {q | q ∈ S.carrier ∧
    shadowPoint q ∈ roundDisc c r ∧ S.IsCriticalPoint q}
  have hZ : ∀ y ∈ Z, y ∈ times τ σ ∧ y ∈ Ioo (0 : ℝ) 1 := by
    rintro _ ⟨q, ⟨hq, hd, hc⟩, rfl⟩
    exact ⟨⟨S.mem_slab q hq, hS.side_nonneg hq hd⟩, hint q hq hd hc⟩
  -- the sign of the shear at each critical time
  set C : ℝ → Set ℝ := fun y => {b : ℝ | y ∈ Z → (RisesNear ρ τ σ y → 0 < b) ∧
    (FallsNear ρ τ σ y → b < 0)}
  have hconvex : ∀ y, Convex ℝ (C y) := by
    intro y a ha b hb u w hu hw huw hy
    refine ⟨fun hr => ?_, fun hf => ?_⟩
    · exact (convex_Ioi (0 : ℝ)) ((ha hy).1 hr) ((hb hy).1 hr) hu hw huw
    · exact (convex_Iio (0 : ℝ)) ((ha hy).2 hf) ((hb hy).2 hf) hu hw huw
  have hloc : ∀ y, ∃ b : ℝ, ∀ᶠ u in 𝓝 y, b ∈ C u := by
    intro y
    by_cases hy : y ∈ Z
    · obtain ⟨q, ⟨hq, hd, hc⟩, rfl⟩ := hy
      rcases hS.strictMono_or_strictAnti hc hd (hint q hq hd hc) with ⟨ε, hε, hm⟩ | ⟨ε, hε, hm⟩
      · refine ⟨1, ?_⟩
        filter_upwards [Metric.ball_mem_nhds q.2 (half_pos hε)] with u hu huZ
        refine ⟨fun _ => one_pos, fun hf => absurd ⟨⟨ε / 2, half_pos hε, hm.mono ?_⟩, hf⟩
          (hS.not_risesNear_and_fallsNear (hZ u huZ).1 (hZ u huZ).2)⟩
        exact inter_subset_inter_right _ (Metric.ball_subset_ball' (by
          rw [Metric.mem_ball] at hu; linarith))
      · refine ⟨-1, ?_⟩
        filter_upwards [Metric.ball_mem_nhds q.2 (half_pos hε)] with u hu huZ
        refine ⟨fun hr => absurd ⟨hr, ⟨ε / 2, half_pos hε, hm.mono ?_⟩⟩
          (hS.not_risesNear_and_fallsNear (hZ u huZ).1 (hZ u huZ).2), fun _ => by norm_num⟩
        exact inter_subset_inter_right _ (Metric.ball_subset_ball' (by
          rw [Metric.mem_ball] at hu; linarith))
    · exact ⟨0, Eventually.mono (hZc.isClosed.isOpen_compl.mem_nhds hy) fun u hu huZ =>
        absurd huZ hu⟩
  obtain ⟨γ, hγ⟩ :=
    exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) 𝓘(ℝ, ℝ) hconvex hloc
  set β : ℝ → ℝ := fun t => γ t * (t * (1 - t)) with hβdef
  have hβ : ContDiff ℝ ∞ β :=
    (contMDiff_iff_contDiff.1 γ.contMDiff).mul (by fun_prop)
  have hrise : ∀ y ∈ Z, (RisesNear ρ τ σ y → 0 < β y) ∧ (FallsNear ρ τ σ y → β y < 0) := by
    intro y hy
    have hpos : 0 < y * (1 - y) := mul_pos (hZ y hy).2.1 (by linarith [(hZ y hy).2.2])
    exact ⟨fun hr => mul_pos ((hγ y hy).1 hr) hpos,
      fun hf => mul_neg_of_neg_of_pos ((hγ y hy).2 hf) hpos⟩
  exact ⟨β, hβ, by simp [β], by simp [β],
    fun q hq hd hc => hrise _ ⟨q, ⟨hq, hd, hc⟩, rfl⟩⟩

/-- A small positive shear of the time by a weight times the squared distance from the centre leaves
the point of the change as the only stationary point over the disc. -/
theorem exists_shear (hS : S.IsCircleShape K c r h τ σ ρ) (hup : IsUprightAtEnds S c r) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hβ0 : β 0 = 0) (hβ1 : β 1 = 0)
    (hrise : ∀ q, q ∈ S.carrier → shadowPoint q ∈ roundDisc c r → S.IsCriticalPoint q →
      (RisesNear ρ τ σ q.2 → 0 < β q.2) ∧ (FallsNear ρ τ σ q.2 → β q.2 < 0)) :
    ∃ (B : SpaceTime → ℝ) (δ : ℝ), ContDiff ℝ ∞ B ∧ 0 < δ ∧
      IsSmallShift (1 / 2) (timeShear B δ) ∧
      (∀ q ∈ S.carrier, B =ᶠ[𝓝 q] fun w => β w.2 * sqDistTo c (shadowPoint w)) ∧
      ∀ q ∈ S.carrier, shadowPoint q ∈ roundDisc c r → S.IsShearCritical B δ q →
        q = (flatPoint h c, τ) := by
  obtain ⟨-, hint⟩ := isCompact_criticalTimes hup
  -- the weight of the shear
  obtain ⟨R, hR⟩ := S.isCompact.isBounded.subset_closedBall (0 : SpaceTime)
  let χ : ContDiffBump (0 : SpaceTime) :=
    ⟨max R 1 + 1, max R 1 + 2, by positivity, by linarith⟩
  have hχ : ∀ q ∈ S.carrier, (χ : SpaceTime → ℝ) =ᶠ[𝓝 q] fun _ => 1 := fun q hq => by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show q ∈ Metric.ball (0 : SpaceTime) χ.rIn from
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (hR hq)).trans_lt (by
        show R < max R 1 + 1
        linarith [le_max_left R 1])))] with w hw
    exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)
  set B : SpaceTime → ℝ := fun q => β q.2 * sqDistTo c (shadowPoint q) * χ q with hBdef
  have hshadow : ContDiff ℝ ∞ shadowPoint := by
    unfold shadowPoint
    exact ((contDiff_euclidean.1 contDiff_fst 0).prodMk (contDiff_euclidean.1 contDiff_fst 1))
  have hB : ContDiff ℝ ∞ B :=
    ((hβ.comp contDiff_snd).mul ((contDiff_sqDistTo c).comp hshadow)).mul χ.contDiff
  have hBS : ∀ q ∈ S.carrier, B =ᶠ[𝓝 q] fun w => β w.2 * sqDistTo c (shadowPoint w) :=
    fun q hq => (hχ q hq).mono fun w hw => by simp [B, hw]
  have hends : ∀ q : SpaceTime, q.2 = 0 ∨ q.2 = 1 → B q = 0 := by
    rintro q (e | e) <;> simp [B, hβ0, hβ1, e]
  -- small shears leave one stationary point
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q ∈ S.carrier ∩ shadowPoint ⁻¹' roundDisc c r,
      q ∈ S.carrier → S.IsShearCritical B δ q → q ∈ ({(flatPoint h c, τ)} : Set SpaceTime) := by
    refine eventually_forall_isShearCritical_mem (isCompact_over S c r) fun q hq hqS => ?_
    have hle : 𝓝[>] (0 : ℝ) ×ˢ 𝓝[S.carrier] q ≤ 𝓝 (0 : ℝ) ×ˢ 𝓝[S.carrier] q :=
      Filter.prod_mono nhdsWithin_le_nhds le_rfl
    by_cases hc : S.IsCriticalPoint q
    · have hi := hint q hqS hq.2 hc
      exact hS.eventually_isShearCritical_eq hc hq.2 hi hβ (hBS q hqS)
        (hrise q hqS hq.2 hc).1 (hrise q hqS hq.2 hc).2
    · by_cases hi : q.2 ∈ Ioo (0 : ℝ) 1
      · exact ((eventually_not_isShearCritical hB hqS hi hc).filter_mono hle).mono
          fun x hx h => absurd h hx
      · exact ((eventually_not_isShearCritical_of_upward hB (hup q hqS hq.2 hi)).filter_mono
          hle).mono fun x hx h => absurd h hx
  have hsmall := eventually_isSmallShift_timeShear hB χ.hasCompactSupport.mul_left hends
    (one_half_pos (α := ℝ))
  obtain ⟨δ, ⟨honly, hw⟩, hδ : 0 < δ⟩ :=
    ((hev.and (nhdsWithin_le_nhds hsmall)).and self_mem_nhdsWithin).exists
  exact ⟨B, δ, hB, hδ, hw, hBS, fun q hq hd hc => honly q ⟨hq, hd⟩ hq hc⟩

/-- The sheared cobordism has one circle over the disc. -/
theorem exists_shape_of_shear (hS : S.IsCircleShape K c r h τ σ ρ) {T : LinkCobordism L₀ L₁}
    {B : SpaceTime → ℝ} {δ : ℝ} {β : ℝ → ℝ} (hB : ContDiff ℝ ∞ B) (hβ : ContDiff ℝ ∞ β)
    (hβ0 : β 0 = 0) (hβ1 : β 1 = 0) (hw : IsSmallShift (1 / 2) (timeShear B δ))
    (hT : S.IsShifted (timeShear B δ) T)
    (hBS : ∀ q ∈ S.carrier, B =ᶠ[𝓝 q] fun w => β w.2 * sqDistTo c (shadowPoint w))
    (honly : ∀ q ∈ S.carrier, shadowPoint q ∈ roundDisc c r → S.IsShearCritical B δ q →
      q = (flatPoint h c, τ)) :
    ∃ ρ', T.IsCircleShape K c r h τ σ ρ' := by
  classical
  -- the new time of each circle
  set ψ : ℝ → ℝ := fun t => t + δ * (β t * ρ t) with hψdef
  set e : ℝ := (1 + σ) / 2 with hedef
  have htimes : times τ σ = uIcc τ e := by
    have := hS.time_mem
    ext t
    rcases hS.sign with rfl | rfl
    · rw [show e = 1 by norm_num [e], uIcc_of_le this.2.le]
      simp only [times, mem_ofPred_eq, mem_Icc, one_mul, sub_nonneg]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨this.1.le.trans h.1, h.2⟩, h.1⟩⟩
    · rw [show e = 0 by norm_num [e], uIcc_of_ge this.1.le]
      simp only [times, mem_ofPred_eq, mem_Icc, neg_mul, one_mul, neg_sub, sub_nonneg]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans this.2.le⟩, h.2⟩⟩
  have hψc : ContinuousOn ψ (uIcc τ e) := continuousOn_id.add (continuousOn_const.mul
    (hβ.continuous.continuousOn.mul (htimes ▸ hS.continuousOn_rho)))
  have hψτ : ψ τ = τ := by simp [ψ, hS.rho_time]
  have hψe : ψ e = e := by
    rcases hS.sign with rfl | rfl <;> norm_num [ψ, hβ0, hβ1, e]
  have hmove : ∀ q ∈ S.carrier, shadowPoint q ∈ roundDisc c r →
      q + timeShear B δ q = (q.1, ψ q.2) := fun q hq hd => by
    refine Prod.ext (by simp) ?_
    simp [ψ, (hBS q hq).self_of_nhds, (hS.height_and_sqDistTo hq hd).2]
  have hψmap : MapsTo ψ (uIcc τ e) (Icc 0 1) := fun t ht => by
    rw [← htimes] at ht
    obtain ⟨hm, hd, -⟩ := hS.exists_circle_point ht.1 (hS.rho_mem ht).1 (hS.rho_mem ht).2.le
    have := T.mem_slab _ (hT.carrier_eq ▸ mem_image_of_mem _ hm)
    rwa [hmove _ hm hd] at this
  have hψinj : InjOn ψ (uIcc τ e) := by
    intro a ha b hb hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hb ha hab.symm (Ne.symm hne) ((not_lt.1 hlt).lt_of_ne (Ne.symm hne))
    have hsub : Icc a b ⊆ uIcc τ e := Icc_subset_uIcc'.trans (uIcc_subset_uIcc hb ha)
    obtain ⟨m, hm, hext⟩ := exists_Ioo_extr_on_Icc hlt (hψc.mono hsub) hab
    have hmt : m ∈ times τ σ := htimes ▸ hsub (Ioo_subset_Icc_self hm)
    rw [← htimes] at ha hb
    have hmτ : 0 < σ * (m - τ) := by
      rcases hS.sign with rfl | rfl <;> nlinarith [hm.1, hm.2, ha.2, hb.2]
    have hm01 : m ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.1.trans_lt hm.1, hm.2.trans_le hb.1.2⟩
    obtain ⟨hp, hpd, hsq⟩ := hS.exists_circle_point hmt.1 (hS.rho_mem hmt).1 (hS.rho_mem hmt).2.le
    set p : SpaceTime := (flatPoint h (c + Real.sqrt (ρ m) • (1, 0)), m) with hpdef
    have hloc : IsExtrFilter ψ (𝓝 m) m :=
      hext.isLocalExtr (Icc_mem_nhds hm.1 hm.2)
    have hev' : ∀ᶠ q in 𝓝[S.carrier] p, q.2 + δ * B q = ψ q.2 := by
      filter_upwards [hS.eventually_inside hpd, self_mem_nhdsWithin] with q hq hqS
      have := congrArg Prod.snd (hmove q hqS hq.1)
      simpa using this
    have hpψ : p.2 + δ * B p = ψ p.2 := hev'.self_of_nhdsWithin hp
    have hsh : IsLocalExtrOn (fun q : SpaceTime => q.2 + δ * B q) S.carrier p := by
      have ht : Tendsto (fun q : SpaceTime => q.2) (𝓝[S.carrier] p) (𝓝 m) :=
        (continuous_snd.tendsto p).mono_left nhdsWithin_le_nhds
      exact (hloc.comp_tendsto (g := fun q : SpaceTime => q.2) (b := p) ht).congr
        (hev'.mono fun q hq => hq.symm) hpψ.symm
    have hpa := honly p hp hpd
      (isShearCritical_of_isLocalExtrOn (hB.differentiable (by simp)) hp hm01 hsh)
    have : m = τ := congrArg Prod.snd hpa
    rw [this, sub_self, mul_zero] at hmτ
    exact lt_irrefl _ hmτ
  have hψsurj : ψ '' uIcc τ e = uIcc τ e := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      set l := min τ e
      set u := max τ e
      have hlu : l ≤ u := min_le_max
      have hfix : ψ l = l ∧ ψ u = u := by
        rcases le_total τ e with hle | hle <;> simp [l, u, hle, hψτ, hψe]
      rcases hψc.strictMonoOn_of_injOn_Icc' hlu hψinj with hm | hm
      · exact ⟨hfix.1.ge.trans (hm.monotoneOn ⟨le_rfl, hlu⟩ ht ht.1),
          (hm.monotoneOn ht ⟨hlu, le_rfl⟩ ht.2).trans hfix.2.le⟩
      · have h1 := hm.antitoneOn ⟨le_rfl, hlu⟩ ⟨hlu, le_rfl⟩ hlu
        rw [hfix.1, hfix.2] at h1
        have hlt : l = u := le_antisymm hlu h1
        have : t = l := le_antisymm (hlt ▸ ht.2) ht.1
        rw [this, hfix.1]
        exact ⟨le_rfl, hlu⟩
    · have := intermediate_value_uIcc hψc
      rwa [hψτ, hψe] at this
  set ρ' : ℝ → ℝ := fun t => if t ∈ uIcc τ e then ρ (invFunOn ψ (uIcc τ e) t) else ρ t with hρ'
  have hinv : ∀ t ∈ uIcc τ e, invFunOn ψ (uIcc τ e) t ∈ uIcc τ e ∧
      ψ (invFunOn ψ (uIcc τ e) t) = t := fun t ht =>
    ⟨invFunOn_mem (hψsurj.symm ▸ ht :), invFunOn_eq (hψsurj.symm ▸ ht :)⟩
  refine ⟨ρ', ?_⟩
  refine ⟨hS.radius_pos, hS.time_mem, hS.sign, hS.isClosed, hS.missed, fun t ht x hx => ?_,
    fun t ht x hx => ?_, fun t ht hside => ?_, fun t ht hside => ?_⟩
  · rw [hT.carrier_eq]
    constructor
    · rintro ⟨q, hq, he'⟩
      have hq1 : q.1 = x := by simpa using congrArg Prod.fst he'
      exact (hS.outside q.2 (S.mem_slab q hq) x hx).1 (by rw [← hq1]; exact hq)
    · intro hxK
      obtain ⟨φ, hφ, -, -⟩ := hw.exists_equiv le_rfl
      refine ⟨φ.symm (x, t), ?_, (congrFun hφ _).symm.trans (φ.apply_symm_apply _)⟩
      set q := φ.symm (x, t)
      have hq : q + timeShear B δ q = (x, t) := (congrFun hφ _).symm.trans (φ.apply_symm_apply _)
      have hq1 : q.1 = x := by simpa using congrArg Prod.fst hq
      have hq2 : q.2 ∈ Icc (0 : ℝ) 1 := by
        rcases ht.1.eq_or_lt with e0 | e0
        · rw [hw.eq_of_add_mem le_rfl (p := q) (by rw [hq]; exact .inl e0.symm)] at hq
          rw [hq]; exact ht
        rcases ht.2.eq_or_lt with e1 | e1
        · rw [hw.eq_of_add_mem le_rfl (p := q) (by rw [hq]; exact .inr e1)] at hq
          rw [hq]; exact ht
        exact Ioo_subset_Icc_self ((hw.snd_mem_Ioo_iff le_rfl q).1 (by rw [hq]; exact ⟨e0, e1⟩))
      exact (hS.outside q.2 hq2 q.1 (by rw [hq1]; exact hx)).2 (by rw [hq1]; exact hxK)
  · rw [hT.carrier_eq]
    constructor
    · rintro ⟨q, hq, he'⟩
      have hq1 : q.1 = x := by simpa using congrArg Prod.fst he'
      have hd : shadowPoint q ∈ roundDisc c r := by simpa [shadowPoint, hq1] using hx
      simp only [hmove q hq hd, Prod.mk.injEq] at he'
      have hqm : q.2 ∈ uIcc τ e := htimes ▸ ⟨S.mem_slab q hq, hS.side_nonneg hq hd⟩
      have htm : t ∈ uIcc τ e := he'.2 ▸ hψsurj.subset (mem_image_of_mem ψ hqm)
      have hit : invFunOn ψ (uIcc τ e) t = q.2 :=
        hψinj (hinv t htm).1 hqm ((hinv t htm).2.trans he'.2.symm)
      simp only [hρ', if_pos htm, hit]
      simpa [shadowPoint, hq1] using hS.height_and_sqDistTo hq hd
    · rintro ⟨hxh, hxs⟩
      by_cases htm : t ∈ uIcc τ e
      · simp only [hρ', if_pos htm] at hxs
        obtain ⟨him, hie⟩ := hinv t htm
        have hit : invFunOn ψ (uIcc τ e) t ∈ times τ σ := htimes.symm ▸ him
        have hq := (hS.inside _ hit.1 x hx).2 ⟨hxh, hxs⟩
        refine ⟨_, hq, ?_⟩
        exact (hmove _ hq hx).trans (by rw [hie])
      · simp only [hρ', if_neg htm] at hxs
        have : σ * (t - τ) < 0 := by
          rw [← htimes] at htm
          exact not_le.1 fun hle => htm ⟨ht, hle⟩
        linarith [hS.before t ht this, sqDistTo_nonneg c (x 0, x 1)]
  · have htm : t ∈ uIcc τ e := htimes ▸ ⟨ht, hside.le⟩
    obtain ⟨him, hie⟩ := hinv t htm
    have hit : invFunOn ψ (uIcc τ e) t ∈ times τ σ := htimes.symm ▸ him
    simp only [hρ', if_pos htm]
    refine hS.after _ hit.1 (hit.2.lt_of_ne fun he' => ?_)
    have : invFunOn ψ (uIcc τ e) t = τ := by rcases hS.sign with rfl | rfl <;> linarith
    rw [this, hψτ] at hie
    rw [← hie, sub_self, mul_zero] at hside
    exact lt_irrefl _ hside
  · have htm : t ∉ uIcc τ e := by
      rw [← htimes]
      exact fun hm => absurd hm.2 (not_le.2 hside)
    simp only [hρ', if_neg htm]
    exact hS.before t ht hside

/-- After the shear the point of the change is a non-degenerate critical point. -/
theorem isNondegenerateCriticalPoint_of_shear (hS : S.IsCircleShape K c r h τ σ ρ)
    {T : LinkCobordism L₀ L₁} {ρ' : ℝ → ℝ} (hshape : T.IsCircleShape K c r h τ σ ρ')
    {B : SpaceTime → ℝ} {δ : ℝ} (hδ : 0 < δ) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hrise : ∀ q, q ∈ S.carrier → shadowPoint q ∈ roundDisc c r → S.IsCriticalPoint q →
      (RisesNear ρ τ σ q.2 → 0 < β q.2) ∧ (FallsNear ρ τ σ q.2 → β q.2 < 0))
    (hT : S.IsShifted (timeShear B δ) T)
    (hBS : ∀ q ∈ S.carrier, B =ᶠ[𝓝 q] fun w => β w.2 * sqDistTo c (shadowPoint w)) :
    T.IsNondegenerateCriticalPoint (flatPoint h c, τ) := by
  have hapex := hS.apex_mem
  set a : SpaceTime := (flatPoint h c, τ)
  have had : shadowPoint a ∈ roundDisc c r :=
    mem_roundDisc_iff.2 (by simpa [a, shadowPoint, sqDistTo_self] using sq_nonneg r)
  have hca : S.IsCriticalPoint a := hS.isCriticalPoint_of_time hapex had rfl
  obtain ⟨U, f, hG, hU⟩ := hS.exists_graph hca had hS.time_mem
  have hcU : c ∈ U := by simpa [a, shadowPoint] using hG.mem
  have hfc : f c = τ := by simpa [a, shadowPoint] using hG.apply_shadowPoint
  have hfd : fderiv ℝ f c = 0 := by simpa [a, shadowPoint] using hG.fderiv_eq_zero hca
  have hσβ : 0 < σ * β τ := by
    rcases hS.strictMono_or_strictAnti hca had hS.time_mem with hm | hm
    · rw [hS.sign_time.1 hm, one_mul]
      exact (hrise a hapex had hca).1 hm
    · rw [hS.sign_time.2 hm]
      linarith [(hrise a hapex had hca).2 hm]
  set g : ℝ × ℝ → ℝ := fun y => f (c + y) + δ * (β (f (c + y)) * sqDistTo c (c + y)) with hgdef
  have hshift : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), c + y ∈ U :=
    (show Continuous fun y : ℝ × ℝ => c + y by fun_prop).continuousAt.eventually
      (hG.isOpen.mem_nhds (by simpa using hcU))
  have hfs : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => f (c + y)) 0 := by
    refine ContDiffAt.comp 0 ?_ (contDiffAt_const.add contDiffAt_id)
    simpa using hG.contDiffOn.contDiffAt (hG.isOpen.mem_nhds hcU)
  have hg : ContDiffAt ℝ ∞ g 0 := hfs.add (contDiffAt_const.mul
    ((hβ.contDiffAt.comp 0 hfs).mul
      (((contDiff_sqDistTo c).comp (contDiff_const.add contDiff_id)).contDiffAt)))
  have hgT : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ),
      ((flatPoint h (c + y), g y) : SpaceTime) ∈ T.carrier := by
    filter_upwards [hshift] with y hy
    rw [hT.carrier_eq]
    refine ⟨_, hG.mem_carrier _ hy, Prod.ext (by simp) ?_⟩
    simp [g, (hBS _ (hG.mem_carrier _ hy)).self_of_nhds, shadowPoint]
    exact .inl (.inl rfl)
  refine ⟨?_, hS.time_mem, fun y => (flatPoint h (c + y), g y), ?_, ?_, ?_, hgT, ?_⟩
  · exact hshape.isCriticalPoint_of_time hshape.apex_mem had rfl
  · exact ((contDiff_flatPoint h).comp (contDiff_const.add contDiff_id)).contDiffAt.prodMk hg
  · simp [g, a, hfc, sqDistTo_self]
  · obtain ⟨D, hD, hDd⟩ := hasFDerivAt_flatPoint h (c + (0 : ℝ × ℝ))
    have hd : HasFDerivAt (fun y : ℝ × ℝ => ((flatPoint h (c + y), g y) : SpaceTime))
        (D.prod (fderiv ℝ g 0)) 0 :=
      (hDd.comp (0 : ℝ × ℝ) ((hasFDerivAt_id _).const_add c)).prodMk
        (hg.differentiableAt (by simp)).hasFDerivAt
    rw [hd.fderiv]
    intro u w he'
    have h1 : flatPoint 0 u = flatPoint 0 w := by simpa [hD] using congrArg Prod.fst he'
    exact Prod.ext (congrArg (fun x => x 0) h1) (congrArg (fun x => x 1) h1)
  · -- the Hessian is definite
    show Injective (fderiv ℝ (fderiv ℝ g) 0)
    refine (injective_iff_map_eq_zero _).2 fun v hv => by_contra fun hv0 => ?_
    have hzero : deriv (deriv fun s : ℝ => g (s • v)) 0 = 0 := by
      rw [deriv_deriv_line hg v, hv]; rfl
    set φ : ℝ → ℝ := fun s => f (c + s • v)
    set k := sqDistTo c (c + v)
    have hk : 0 < k := sqDistTo_pos (by simpa using hv0)
    have hgl : (fun s : ℝ => g (s • v)) = fun s => φ s + δ * (β (φ s) * (s ^ 2 * k)) := by
      funext s; simp [g, φ, k, sqDistTo_add_smul]
    have hlineU : ∀ᶠ s in 𝓝 (0 : ℝ), c + s • v ∈ U :=
      (show Continuous fun s : ℝ => c + s • v by fun_prop).continuousAt.eventually
        (hG.isOpen.mem_nhds (by simpa using hcU))
    have hφ : ContDiffAt ℝ ∞ φ 0 := by
      refine ContDiffAt.comp 0 ?_ (by fun_prop)
      simpa using hG.contDiffOn.contDiffAt (hG.isOpen.mem_nhds hcU)
    have hφ0 : φ 0 = τ := by simp [φ, hfc]
    have hφd : deriv φ 0 = 0 := by
      have := (hG.differentiableAt hcU).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add c) (by simp)
      simpa [hfd, φ, Function.comp_def] using this.deriv
    have hφ' : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ s :=
      ((hφ.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono fun s hs =>
        hs.differentiableAt (by simp)
    have hd1 : deriv (fun s => φ s + δ * (β (φ s) * (s ^ 2 * k))) =ᶠ[𝓝 0] fun s =>
        deriv φ s + δ * (deriv β (φ s) * deriv φ s * (s ^ 2 * k) + β (φ s) * (2 * s * k)) := by
      filter_upwards [hφ'] with s hs
      have h1 := ((hβ.differentiable (by simp) (φ s)).hasDerivAt.comp s hs.hasDerivAt).fun_mul
        (((hasDerivAt_id s).pow 2).mul_const k)
      exact ((hs.hasDerivAt.fun_add (h1.const_mul δ)).congr_deriv (by simp)).deriv
    rw [hgl, hd1.deriv_eq] at hzero
    have hdd : DifferentiableAt ℝ (deriv φ) 0 :=
      (hφ.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)
    have hβd : DifferentiableAt ℝ (fun s => deriv β (φ s)) 0 :=
      ((hβ.iterate_deriv 1).differentiable (by simp) _).comp 0 (hφ.differentiableAt (by simp))
    have hβc : DifferentiableAt ℝ (fun s => β (φ s)) 0 :=
      (hβ.differentiable (by simp) (φ 0)).comp (0 : ℝ) (hφ.differentiableAt (by simp))
    have h2 := hdd.hasDerivAt.fun_add (((((hβd.hasDerivAt.fun_mul hdd.hasDerivAt).fun_mul
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const k))).fun_add
      (hβc.hasDerivAt.fun_mul
        (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const k))).const_mul δ)
    rw [h2.deriv] at hzero
    simp [hφd, hφ0] at hzero
    have hmin : IsLocalMin (fun s => σ * φ s) 0 := hlineU.mono fun s hs => by
      show σ * φ 0 ≤ σ * φ s
      rw [hφ0]
      linarith [show 0 ≤ σ * (φ s - τ) from (hU _ hs).2.2]
    have h3 := deriv_deriv_nonneg_of_isLocalMin hmin (hφ.continuousAt.const_mul σ)
    rw [deriv_const_mul_field', deriv_const_mul_field] at h3
    have h4 : 0 = σ * deriv (deriv φ) 0 + 2 * (σ * β τ * δ * k) := by
      linear_combination (-σ) * hzero
    linarith [mul_pos (mul_pos hσβ hδ) hk]

/-- A cobordism with one circle over a disc is isotopic to one of that shape on which the time has
one critical point over the disc, non-degenerate. -/
theorem exists_regular (hS : S.IsCircleShape K c r h τ σ ρ) (hup : IsUprightAtEnds S c r) :
    ∃ (T : LinkCobordism L₀ L₁) (ρ' : ℝ → ℝ), S.IsIsotopicRelBoundary T ∧
      T.IsCircleShape K c r h τ σ ρ' ∧ T.IsNondegenerateCriticalPoint (flatPoint h c, τ) ∧
      ∀ q, T.IsCriticalPoint q → shadowPoint q ∈ roundDisc c r → q = (flatPoint h c, τ) := by
  obtain ⟨β, hβ, hβ0, hβ1, hrise⟩ := hS.exists_weight hup
  obtain ⟨B, δ, hB, hδ, hw, hBS, honly⟩ := hS.exists_shear hup hβ hβ0 hβ1 hrise
  obtain ⟨T, hiso, hT⟩ := S.exists_isShifted hw le_rfl
  obtain ⟨ρ', hshape⟩ := hS.exists_shape_of_shear hB hβ hβ0 hβ1 hw hT hBS honly
  refine ⟨T, ρ', hiso, hshape, hS.isNondegenerateCriticalPoint_of_shear hshape hδ hβ hrise hT hBS,
    fun q hq hd => ?_⟩
  obtain ⟨s, hs, rfl⟩ := hT.carrier_eq.subset hq.1
  have hd' : shadowPoint s ∈ roundDisc c r := by simpa [shadowPoint] using hd
  rw [honly s hs hd' ((hT.isCriticalPoint_timeShear_iff hw le_rfl (hB.differentiable (by simp))
    hs).1 hq)]
  refine Prod.ext (by simp) ?_
  simp [(hBS _ hS.apex_mem).self_of_nhds, shadowPoint, sqDistTo_self]

end IsCircleShape

end LinkCobordism

end Canon
