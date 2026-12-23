/-
The jump of the Gauss linking integral when two curves of a family pass through each other.
-/
import Canon.Lemmas.Analysis.GaussLinking.JumpTaylor
import Canon.Lemmas.Analysis.GaussLinking.Covering

/-!
# The jump of the Gauss linking integral across transversal double points

Let `c₁ u`, `c₂ u` be two families of `T`-periodic curves in `ℝ × ℝ × ℝ`, twice continuously
differentiable in `(u, s)`, which for `u` in an interval `[a, b]` around `0` meet only at `u = 0`,
and then only at one point `c₁ 0 s₀ = c₂ 0 t₀`, where the velocities `A`, `B` of the two curves and
the velocity of separation `w` are linearly independent.  Then

`gaussLinking T (c₁ b) (c₂ b) - gaussLinking T (c₁ a) (c₂ a) = 4 π sign (det (A, B, w))`

(`GaussLinking.gaussLinking_jump`): the linking number changes by `± 1` when one curve passes
through the other.  More generally, if at `u = 0` the curves meet at finitely many points, all
transversal, the Gauss integral jumps by `4 π` times the sum of the signs
(`GaussLinking.gaussLinking_jump_finset`).

The Gauss integral is constant on each side of `u = 0`
(`GaussLinking.gaussLinking_eq_of_disjoint_on_uIcc`).  Near `u = 0` a period square of parameters
is cut into small squares around the double points, where the integral has the one-sided limits of
`GaussLinking.tendsto_setIntegral_closedBall_family`, and the rest, where the integrand is
continuous in all variables (`GaussLinking.tendsto_integral_gaussIntegrand_off_balls`).
-/

open MeasureTheory Set Filter Topology

namespace GaussLinking

/-! ### Shifts and period squares -/

/-- Shifting the parameter of the first curve, which is periodic, does not change the Gauss
linking integral. -/
theorem gaussLinking_comp_add_left {T : ℝ} {c₁ : ℝ → ℝ × ℝ × ℝ} (c₂ : ℝ → ℝ × ℝ × ℝ)
    (hp : Function.Periodic c₁ T) (a : ℝ) :
    gaussLinking T (fun s => c₁ (s + a)) c₂ = gaussLinking T c₁ c₂ := by
  have hd : Function.Periodic (deriv c₁) T := periodic_deriv hp
  set G : ℝ → ℝ := fun s => ∫ t in (0:ℝ)..T, gaussIntegrand (deriv c₁ s) (deriv c₂ t) (c₁ s - c₂ t)
    with hG
  have hGp : Function.Periodic G T := by
    intro s
    simp only [hG, hd s, hp s]
  have e₁ : gaussLinking T (fun s => c₁ (s + a)) c₂ = ∫ s in (0:ℝ)..T, G (s + a) := by
    unfold gaussLinking
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hG, deriv_comp_add_const]
  have e₂ : gaussLinking T c₁ c₂ = ∫ s in (0:ℝ)..T, G s := rfl
  rw [e₁, e₂, intervalIntegral.integral_comp_add_right, zero_add]
  have := hGp.intervalIntegral_add_eq a 0
  simpa [add_comm] using this

/-- The Gauss linking integral of two periodic curves as an iterated integral over any period
square. -/
theorem gaussLinking_eq_integral_square {T : ℝ} {c₁ c₂ : ℝ → ℝ × ℝ × ℝ}
    (hp₁ : Function.Periodic c₁ T) (hp₂ : Function.Periodic c₂ T) (x₀ y₀ : ℝ) :
    gaussLinking T c₁ c₂ = ∫ s in x₀..(x₀ + T), ∫ t in y₀..(y₀ + T),
      gaussIntegrand (deriv c₁ s) (deriv c₂ t) (c₁ s - c₂ t) := by
  have hd₁ := periodic_deriv hp₁
  have hd₂ := periodic_deriv hp₂
  have hin : ∀ s, ∫ t in (0:ℝ)..T, gaussIntegrand (deriv c₁ s) (deriv c₂ t) (c₁ s - c₂ t)
      = ∫ t in y₀..(y₀ + T), gaussIntegrand (deriv c₁ s) (deriv c₂ t) (c₁ s - c₂ t) := by
    intro s
    have hg : Function.Periodic
        (fun t => gaussIntegrand (deriv c₁ s) (deriv c₂ t) (c₁ s - c₂ t)) T := by
      intro t
      simp only [hd₂ t, hp₂ t]
    have := hg.intervalIntegral_add_eq 0 y₀
    rw [zero_add] at this
    exact this
  have hG : Function.Periodic (fun s => ∫ t in y₀..(y₀ + T),
      gaussIntegrand (deriv c₁ s) (deriv c₂ t) (c₁ s - c₂ t)) T := by
    intro s
    simp only [hd₁ s, hp₁ s]
  have := hG.intervalIntegral_add_eq 0 x₀
  rw [zero_add] at this
  unfold gaussLinking
  simp_rw [hin]
  exact this

/-- For two disjoint continuously differentiable periodic curves the Gauss linking integral is the
integral of the Gauss integrand over any period square. -/
theorem gaussLinking_eq_setIntegral_square {T : ℝ} (hT : 0 ≤ T) {c₁ c₂ : ℝ → ℝ × ℝ × ℝ}
    (h₁ : ContDiff ℝ 1 c₁) (h₂ : ContDiff ℝ 1 c₂) (hp₁ : Function.Periodic c₁ T)
    (hp₂ : Function.Periodic c₂ T) (hne : ∀ s t, c₁ s ≠ c₂ t) (x₀ y₀ : ℝ) :
    gaussLinking T c₁ c₂ = ∫ p in Ioc x₀ (x₀ + T) ×ˢ Ioc y₀ (y₀ + T),
      gaussIntegrand (deriv c₁ p.1) (deriv c₂ p.2) (c₁ p.1 - c₂ p.2) := by
  have hcont := continuous_gaussIntegrand_of_contDiff h₁ h₂ hne
  have hint : IntegrableOn
      (fun p : ℝ × ℝ => gaussIntegrand (deriv c₁ p.1) (deriv c₂ p.2) (c₁ p.1 - c₂ p.2))
      (Ioc x₀ (x₀ + T) ×ˢ Ioc y₀ (y₀ + T)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [gaussLinking_eq_integral_square hp₁ hp₂ x₀ y₀, Measure.volume_eq_prod,
    setIntegral_prod _ hint, intervalIntegral.integral_of_le (by linarith)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  rw [intervalIntegral.integral_of_le (by linarith)]

/-! ### Invariance on each side -/

/-- Along a twice continuously differentiable family of pairs of periodic curves the Gauss linking
integral takes the same value at two parameters, provided the two curves are disjoint for all
parameters in between. -/
theorem gaussLinking_eq_of_disjoint_on_uIcc {c₁ c₂ : ℝ → ℝ → ℝ × ℝ × ℝ} {T : ℝ}
    (h₁ : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₁ p.1 p.2))
    (h₂ : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₂ p.1 p.2))
    (hp₁ : ∀ u s, c₁ u (s + T) = c₁ u s) (hp₂ : ∀ u t, c₂ u (t + T) = c₂ u t) {u u' : ℝ}
    (hne : ∀ v ∈ uIcc u u', ∀ s t, c₁ v s ≠ c₂ v t) :
    gaussLinking T (c₁ u) (c₂ u) = gaussLinking T (c₁ u') (c₂ u') := by
  set φ : ℝ → ℝ := fun v => u + (u' - u) * ((1 + Real.sin v) / 2) with hφ
  have hφc : ContDiff ℝ 2 φ :=
    contDiff_const.add (contDiff_const.mul ((contDiff_const.add Real.contDiff_sin).div_const 2))
  have hφmem : ∀ v, φ v ∈ uIcc u u' := by
    intro v
    have hθ0 : 0 ≤ (1 + Real.sin v) / 2 := by
      have := Real.neg_one_le_sin v
      linarith
    have hθ1 : (1 + Real.sin v) / 2 ≤ 1 := by
      have := Real.sin_le_one v
      linarith
    rw [mem_uIcc]
    rcases le_total u u' with h | h
    · left
      constructor <;> simp only [hφ] <;> nlinarith
    · right
      constructor <;> simp only [hφ] <;> nlinarith
  have key := gaussLinking_eq_of_smooth_family (g₁ := fun v s => c₁ (φ v) s)
    (g₂ := fun v t => c₂ (φ v) t) (T := T)
    (h₁.comp ((hφc.comp contDiff_fst).prodMk contDiff_snd))
    (h₂.comp ((hφc.comp contDiff_fst).prodMk contDiff_snd))
    (fun v s => hp₁ _ s) (fun v t => hp₂ _ t) (fun v s t => hne _ (hφmem v) s t)
    (-(Real.pi / 2)) (Real.pi / 2)
  have e1 : φ (-(Real.pi / 2)) = u := by simp [hφ]
  have e2 : φ (Real.pi / 2) = u' := by simp [hφ]
  simpa only [e1, e2] using key

/-! ### Small squares around the double points -/

/-- Finitely many positive numbers have a common positive lower bound. -/
theorem exists_pos_forall_le_of_finset {ι : Type*} (S : Finset ι) (ε : ι → ℝ)
    (hε : ∀ i ∈ S, 0 < ε i) : ∃ δ > 0, ∀ i ∈ S, δ ≤ ε i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert i S _ ih =>
    obtain ⟨δ, hδ, hle⟩ := ih fun j hj => hε j (Finset.mem_insert_of_mem hj)
    refine ⟨min (ε i) δ, lt_min (hε i (Finset.mem_insert_self i S)) hδ, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle j hj)

/-- The integral over a square with centre `p` as an integral over the centred square. -/
theorem setIntegral_closedBall_eq (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (δ : ℝ) :
    ∫ z in Metric.closedBall p δ, f z
      = ∫ q in Icc (-δ) δ ×ˢ Icc (-δ) δ, f (p.1 + q.1, p.2 + q.2) := by
  have h := (measurePreserving_add_left (volume : Measure (ℝ × ℝ)) p).setIntegral_preimage_emb
    (measurableEmbedding_addLeft p) f (Metric.closedBall p δ)
  have hpre : (fun q : ℝ × ℝ => p + q) ⁻¹' Metric.closedBall p δ
      = Icc (-δ) δ ×ˢ Icc (-δ) δ := by
    rw [Metric.preimage_add_left_closedBall, neg_add_cancel, ← Prod.mk_zero_zero,
      ← closedBall_prod_same, Real.closedBall_eq_Icc, zero_sub, zero_add]
  rw [hpre] at h
  rw [← h]
  rfl

variable {c₁ c₂ : ℝ → ℝ → ℝ × ℝ × ℝ}

/-- **The jump over a small square.**  The statement of
`GaussLinking.tendsto_integral_gaussIntegrand_family_box` for the squares with centre the
parameters `p` of the double point: the integral of the Gauss integrand of `(c₁ u, c₂ u)` over a
small square tends, as `u → 0` from the right, to its value at `u = 0` plus
`2 π sign (det (A, B, w))`, and from the left to the same value minus `2 π sign (det (A, B, w))`. -/
theorem tendsto_setIntegral_closedBall_family (h₁ : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₁ p.1 p.2))
    (h₂ : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₂ p.1 p.2)) {p : ℝ × ℝ} (h0 : c₁ 0 p.1 = c₂ 0 p.2)
    (hD : det3 (deriv (c₁ 0) p.1) (deriv (c₂ 0) p.2)
      (deriv (fun v => c₁ v p.1) 0 - deriv (fun v => c₂ v p.2) 0) ≠ 0) :
    ∃ η > 0, ∀ δ, 0 < δ → δ ≤ η →
      Tendsto (fun u : ℝ => ∫ z in Metric.closedBall p δ,
          gaussIntegrand (deriv (c₁ u) z.1) (deriv (c₂ u) z.2) (c₁ u z.1 - c₂ u z.2))
        (𝓝[>] 0)
        (𝓝 ((∫ z in Metric.closedBall p δ,
            gaussIntegrand (deriv (c₁ 0) z.1) (deriv (c₂ 0) z.2) (c₁ 0 z.1 - c₂ 0 z.2))
          + 2 * Real.pi * Real.sign (det3 (deriv (c₁ 0) p.1) (deriv (c₂ 0) p.2)
              (deriv (fun v => c₁ v p.1) 0 - deriv (fun v => c₂ v p.2) 0)))) ∧
      Tendsto (fun u : ℝ => ∫ z in Metric.closedBall p δ,
          gaussIntegrand (deriv (c₁ u) z.1) (deriv (c₂ u) z.2) (c₁ u z.1 - c₂ u z.2))
        (𝓝[<] 0)
        (𝓝 ((∫ z in Metric.closedBall p δ,
            gaussIntegrand (deriv (c₁ 0) z.1) (deriv (c₂ 0) z.2) (c₁ 0 z.1 - c₂ 0 z.2))
          - 2 * Real.pi * Real.sign (det3 (deriv (c₁ 0) p.1) (deriv (c₂ 0) p.2)
              (deriv (fun v => c₁ v p.1) 0 - deriv (fun v => c₂ v p.2) 0)))) := by
  obtain ⟨η, hη, hlim⟩ := tendsto_integral_gaussIntegrand_family_box h₁ h₂ h0 hD
  refine ⟨η, hη, fun δ hδ hδη => ?_⟩
  have e : ∀ u : ℝ, ∫ z in Metric.closedBall p δ,
        gaussIntegrand (deriv (c₁ u) z.1) (deriv (c₂ u) z.2) (c₁ u z.1 - c₂ u z.2)
      = ∫ q in Icc (-δ) δ ×ˢ Icc (-δ) δ,
        gaussIntegrand (deriv (c₁ u) (p.1 + q.1)) (deriv (c₂ u) (p.2 + q.2))
          (c₁ u (p.1 + q.1) - c₂ u (p.2 + q.2)) := fun u =>
    setIntegral_closedBall_eq
      (fun z => gaussIntegrand (deriv (c₁ u) z.1) (deriv (c₂ u) z.2) (c₁ u z.1 - c₂ u z.2)) p δ
  simp only [e]
  exact hlim δ hδ hδη

/-! ### Off the small squares -/

section Square

variable {T a b x₀ y₀ : ℝ} {S : Finset (ℝ × ℝ)}

/-- If the curves of two families meet, for parameters `u ∈ [a, b]`, only at the points whose
parameters are those of a set `S` up to periods, and `S` lies in an open period square, then
inside the closed square they meet only at the parameters of `S`. -/
theorem mem_of_family_eq (hT : 0 < T)
    (hSq : ∀ p ∈ S, p.1 ∈ Ioo x₀ (x₀ + T) ∧ p.2 ∈ Ioo y₀ (y₀ + T))
    (honly : ∀ u ∈ Icc a b, ∀ s t, c₁ u s = c₂ u t →
      u = 0 ∧ ∃ p ∈ S, (∃ m : ℤ, s = p.1 + m * T) ∧ (∃ n : ℤ, t = p.2 + n * T))
    {u s t : ℝ} (hu : u ∈ Icc a b) (hs : s ∈ Icc x₀ (x₀ + T)) (ht : t ∈ Icc y₀ (y₀ + T))
    (h : c₁ u s = c₂ u t) : (s, t) ∈ S := by
  obtain ⟨-, p, hp, ⟨m, hm⟩, ⟨n, hn⟩⟩ := honly u hu s t h
  have hzero : ∀ (z₀ x y : ℝ) (k : ℤ), x ∈ Icc z₀ (z₀ + T) → y ∈ Ioo z₀ (z₀ + T) →
      x = y + k * T → x = y := by
    intro z₀ x y k hx hy hk
    have hk0 : k = 0 := by
      by_contra hk0
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have h2 : |x - y| < T := by
        rw [abs_lt]
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      rw [hk, add_sub_cancel_left, abs_mul, abs_of_pos hT] at h2
      nlinarith
    rw [hk, hk0]
    simp
  have e1 : s = p.1 := hzero x₀ s p.1 m hs (hSq p hp).1 hm
  have e2 : t = p.2 := hzero y₀ t p.2 n ht (hSq p hp).2 hn
  rw [e1, e2]
  exact hp

/-- **The Gauss integral off small squares around the double points.**  If the curves of two
twice continuously differentiable families meet, for parameters `u ∈ [a, b]`, only at the points
whose parameters are those of a finite set `S` in an open period square, up to periods, then the
integral of the Gauss integrand over the period square minus small squares around the points of
`S` is continuous in `u` at `u = 0`. -/
theorem tendsto_integral_gaussIntegrand_off_balls {δ : ℝ} (hT : 0 < T) (ha : a < 0) (hb : 0 < b)
    (hδ : 0 < δ) (h₁ : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₁ p.1 p.2))
    (h₂ : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₂ p.1 p.2))
    (hSq : ∀ p ∈ S, p.1 ∈ Ioo x₀ (x₀ + T) ∧ p.2 ∈ Ioo y₀ (y₀ + T))
    (honly : ∀ u ∈ Icc a b, ∀ s t, c₁ u s = c₂ u t →
      u = 0 ∧ ∃ p ∈ S, (∃ m : ℤ, s = p.1 + m * T) ∧ (∃ n : ℤ, t = p.2 + n * T)) :
    Tendsto (fun u : ℝ =>
        ∫ z in (Ioc x₀ (x₀ + T) ×ˢ Ioc y₀ (y₀ + T)) \ ⋃ p ∈ S, Metric.closedBall p δ,
          gaussIntegrand (deriv (c₁ u) z.1) (deriv (c₂ u) z.2) (c₁ u z.1 - c₂ u z.2))
      (𝓝 0)
      (𝓝 (∫ z in (Ioc x₀ (x₀ + T) ×ˢ Ioc y₀ (y₀ + T)) \ ⋃ p ∈ S, Metric.closedBall p δ,
          gaussIntegrand (deriv (c₁ 0) z.1) (deriv (c₂ 0) z.2) (c₁ 0 z.1 - c₂ 0 z.2))) := by
  set R : Set (ℝ × ℝ) := (Ioc x₀ (x₀ + T) ×ˢ Ioc y₀ (y₀ + T)) \ ⋃ p ∈ S, Metric.closedBall p δ
    with hR
  -- the integrand as a function of the three variables
  set Φ : ℝ × ℝ × ℝ → ℝ := fun q =>
    gaussIntegrand (deriv (c₁ q.1) q.2.1) (deriv (c₂ q.1) q.2.2) (c₁ q.1 q.2.1 - c₂ q.1 q.2.2)
    with hΦdef
  have hΦ : ∀ q : ℝ × ℝ × ℝ, c₁ q.1 q.2.1 - c₂ q.1 q.2.2 ≠ 0 → ContinuousAt Φ q := by
    intro q hq
    refine continuousAt_gaussIntegrand_comp ?_ ?_ ?_ hq
    · exact ((continuous_deriv_family h₁).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousAt
    · exact ((continuous_deriv_family h₂).comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).continuousAt
    · exact ((h₁.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).sub
        (h₂.continuous.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).continuousAt
  -- a compact set of parameters that avoids the double points
  set 𝒦 : Set (ℝ × ℝ × ℝ) := (Icc a b ×ˢ (Icc x₀ (x₀ + T) ×ˢ Icc y₀ (y₀ + T)))
    ∩ ⋂ p ∈ S, {q | δ ≤ dist q.2 p} with h𝒦def
  have h𝒦 : IsCompact 𝒦 :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      (isClosed_biInter fun p _ => isClosed_le continuous_const (by fun_prop))
  have h𝒦ne : ∀ q ∈ 𝒦, c₁ q.1 q.2.1 - c₂ q.1 q.2.2 ≠ 0 := by
    rintro ⟨u, s, t⟩ ⟨⟨hu, hs, ht⟩, hfar⟩ h0
    have hmem := mem_of_family_eq hT hSq honly hu hs ht (sub_eq_zero.mp h0)
    have hfar' : δ ≤ dist ((s, t) : ℝ × ℝ) (s, t) := by
      have := mem_iInter₂.mp hfar (s, t) hmem
      exact this
    rw [dist_self] at hfar'
    linarith
  obtain ⟨M, hM⟩ := h𝒦.exists_bound_of_continuousOn
    (fun q hq => (hΦ q (h𝒦ne q hq)).continuousWithinAt)
  have hmeas : MeasurableSet R :=
    (measurableSet_Ioc.prod measurableSet_Ioc).diff
      (S.measurableSet_biUnion fun p _ => Metric.isClosed_closedBall.measurableSet)
  have hmem : ∀ u ∈ Icc a b, ∀ z ∈ R, ((u, z.1, z.2) : ℝ × ℝ × ℝ) ∈ 𝒦 := by
    intro u hu z hz
    refine ⟨⟨hu, Ioc_subset_Icc_self hz.1.1, Ioc_subset_Icc_self hz.1.2⟩, ?_⟩
    refine mem_iInter₂.mpr fun p hp => ?_
    by_contra hcon
    exact hz.2 (mem_iUnion₂.mpr ⟨p, hp, Metric.mem_closedBall.mpr (not_le.mp hcon).le⟩)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun u => Measurable.aestronglyMeasurable ?_
    refine measurable_gaussIntegrand_comp ?_ ?_ ?_
    · exact ((continuous_deriv_family h₁).comp (continuous_const.prodMk continuous_fst)).measurable
    · exact ((continuous_deriv_family h₂).comp (continuous_const.prodMk continuous_snd)).measurable
    · exact ((h₁.continuous.comp (continuous_const.prodMk continuous_fst)).sub
        (h₂.continuous.comp (continuous_const.prodMk continuous_snd))).measurable
  · filter_upwards [Icc_mem_nhds ha hb] with u hu
    filter_upwards [ae_restrict_mem hmeas] with z hz
    exact hM (u, z.1, z.2) (hmem u hu z hz)
  · refine integrableOn_const ?_
    exact (lt_of_le_of_lt (measure_mono (sdiff_subset.trans
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)))
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  · filter_upwards [ae_restrict_mem hmeas] with z hz
    have hq := hmem 0 ⟨ha.le, hb.le⟩ z hz
    have hc := hΦ (0, z.1, z.2) (h𝒦ne _ hq)
    have hcomp : ContinuousAt (Φ ∘ fun u : ℝ => ((u, z.1, z.2) : ℝ × ℝ × ℝ)) 0 :=
      ContinuousAt.comp hc (continuous_id.prodMk continuous_const).continuousAt
    exact hcomp.tendsto

/-! ### The jump -/

/-- **The jump of the Gauss linking integral across finitely many transversal double points.**
Let `c₁ u`, `c₂ u` be two families of `T`-periodic curves in `ℝ × ℝ × ℝ`, twice continuously
differentiable in `(u, s)`.  Suppose that for `u ∈ [a, b]`, where `a < 0 < b`, the two curves meet
only for `u = 0`, and then only at the points `c₁ 0 p.1 = c₂ 0 p.2` for the pairs of parameters
`p` of a finite set `S` contained in an open period square (the parameters being determined up to
periods), and that at each of these points the velocities `A`, `B` of the two curves and the
difference `w` of the velocities of the two moving points are linearly independent.  Then the
Gauss linking integral at `u = b` exceeds that at `u = a` by `4 π` times the sum over `S` of the
signs of `det (A, B, w)`. -/
theorem gaussLinking_jump_finset (hT : 0 < T) (ha : a < 0) (hb : 0 < b)
    (h₁ : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₁ p.1 p.2))
    (h₂ : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₂ p.1 p.2))
    (hp₁ : ∀ u s, c₁ u (s + T) = c₁ u s) (hp₂ : ∀ u t, c₂ u (t + T) = c₂ u t)
    (S : Finset (ℝ × ℝ)) (hSq : ∀ p ∈ S, p.1 ∈ Ioo x₀ (x₀ + T) ∧ p.2 ∈ Ioo y₀ (y₀ + T))
    (hS : ∀ p ∈ S, c₁ 0 p.1 = c₂ 0 p.2)
    (honly : ∀ u ∈ Icc a b, ∀ s t, c₁ u s = c₂ u t →
      u = 0 ∧ ∃ p ∈ S, (∃ m : ℤ, s = p.1 + m * T) ∧ (∃ n : ℤ, t = p.2 + n * T))
    (hD : ∀ p ∈ S, det3 (deriv (c₁ 0) p.1) (deriv (c₂ 0) p.2)
      (deriv (fun v => c₁ v p.1) 0 - deriv (fun v => c₂ v p.2) 0) ≠ 0) :
    gaussLinking T (c₁ b) (c₂ b) - gaussLinking T (c₁ a) (c₂ a)
      = 4 * Real.pi * ∑ p ∈ S, Real.sign (det3 (deriv (c₁ 0) p.1) (deriv (c₂ 0) p.2)
          (deriv (fun v => c₁ v p.1) 0 - deriv (fun v => c₂ v p.2) 0)) := by
  classical
  set F : ℝ → ℝ × ℝ → ℝ := fun u z =>
    gaussIntegrand (deriv (c₁ u) z.1) (deriv (c₂ u) z.2) (c₁ u z.1 - c₂ u z.2) with hF
  set sgn : ℝ × ℝ → ℝ := fun p => Real.sign (det3 (deriv (c₁ 0) p.1) (deriv (c₂ 0) p.2)
    (deriv (fun v => c₁ v p.1) 0 - deriv (fun v => c₂ v p.2) 0)) with hsgn
  -- the size of the small squares
  have hη : ∀ p ∈ S, ∃ η > 0, ∀ δ, 0 < δ → δ ≤ η →
      Tendsto (fun u : ℝ => ∫ z in Metric.closedBall p δ, F u z) (𝓝[>] 0)
        (𝓝 ((∫ z in Metric.closedBall p δ, F 0 z) + 2 * Real.pi * sgn p)) ∧
      Tendsto (fun u : ℝ => ∫ z in Metric.closedBall p δ, F u z) (𝓝[<] 0)
        (𝓝 ((∫ z in Metric.closedBall p δ, F 0 z) - 2 * Real.pi * sgn p)) :=
    fun p hp => tendsto_setIntegral_closedBall_family h₁ h₂ (hS p hp) (hD p hp)
  choose! η hηpos hηlim using hη
  obtain ⟨δ₁, hδ₁, hδ₁le⟩ := exists_pos_forall_le_of_finset S η hηpos
  obtain ⟨δ₂, hδ₂, hδ₂le⟩ := exists_pos_forall_le_of_finset S
    (fun p => min (min (p.1 - x₀) (x₀ + T - p.1)) (min (p.2 - y₀) (y₀ + T - p.2)))
    (fun p hp => lt_min (lt_min (by linarith [(hSq p hp).1.1]) (by linarith [(hSq p hp).1.2]))
      (lt_min (by linarith [(hSq p hp).2.1]) (by linarith [(hSq p hp).2.2])))
  obtain ⟨d, hd, hdle⟩ := exists_pos_forall_le_of_finset S.offDiag
    (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => dist pq.1 pq.2)
    (fun pq hpq => dist_pos.mpr (Finset.mem_offDiag.mp hpq).2.2)
  set δ : ℝ := min δ₁ (min (δ₂ / 2) (d / 3)) with hδdef
  have hδ : 0 < δ := lt_min hδ₁ (lt_min (by positivity) (by positivity))
  have hδδ₁ : δ ≤ δ₁ := min_le_left _ _
  have hδδ₂ : δ ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδd : δ ≤ d / 3 := (min_le_right _ _).trans (min_le_right _ _)
  set Sq : Set (ℝ × ℝ) := Ioc x₀ (x₀ + T) ×ˢ Ioc y₀ (y₀ + T) with hSqdef
  set U : Set (ℝ × ℝ) := ⋃ p ∈ S, Metric.closedBall p δ with hU
  -- the small squares lie in the period square and are pairwise disjoint
  have hballSq : ∀ p ∈ S, Metric.closedBall p δ ⊆ Sq := by
    intro p hp z hz
    have hz' : dist z p ≤ δ := Metric.mem_closedBall.mp hz
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le] at hz'
    have hm := hδ₂le p hp
    simp only [le_min_iff] at hm
    exact ⟨⟨by linarith [hz'.1.1, hm.1.1], by linarith [hz'.1.2, hm.1.2]⟩,
      ⟨by linarith [hz'.2.1, hm.2.1], by linarith [hz'.2.2, hm.2.2]⟩⟩
  have hUSq : U ⊆ Sq := iUnion₂_subset hballSq
  have hdisj : Set.Pairwise (S : Set (ℝ × ℝ))
      (Function.onFun Disjoint fun p => Metric.closedBall p δ) := by
    intro p hp q hq hpq
    refine Metric.closedBall_disjoint_closedBall ?_
    have := hdle (p, q) (Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩)
    simp only at this
    linarith
  have hUmeas : MeasurableSet U :=
    S.measurableSet_biUnion fun p _ => Metric.isClosed_closedBall.measurableSet
  -- the limits over the squares and off the squares
  have hpos : Tendsto (fun u : ℝ => ∑ p ∈ S, ∫ z in Metric.closedBall p δ, F u z) (𝓝[>] 0)
      (𝓝 (∑ p ∈ S, ((∫ z in Metric.closedBall p δ, F 0 z) + 2 * Real.pi * sgn p))) :=
    tendsto_finsetSum S fun p hp => (hηlim p hp δ hδ (hδδ₁.trans (hδ₁le p hp))).1
  have hneg : Tendsto (fun u : ℝ => ∑ p ∈ S, ∫ z in Metric.closedBall p δ, F u z) (𝓝[<] 0)
      (𝓝 (∑ p ∈ S, ((∫ z in Metric.closedBall p δ, F 0 z) - 2 * Real.pi * sgn p))) :=
    tendsto_finsetSum S fun p hp => (hηlim p hp δ hδ (hδδ₁.trans (hδ₁le p hp))).2
  have hoff : Tendsto (fun u : ℝ => ∫ z in Sq \ U, F u z) (𝓝 0) (𝓝 (∫ z in Sq \ U, F 0 z)) :=
    tendsto_integral_gaussIntegrand_off_balls hT ha hb hδ h₁ h₂ hSq honly
  -- the decomposition of the Gauss integral for `u ≠ 0`
  have hdecomp : ∀ u ∈ Icc a b, u ≠ 0 → gaussLinking T (c₁ u) (c₂ u)
      = (∑ p ∈ S, ∫ z in Metric.closedBall p δ, F u z) + ∫ z in Sq \ U, F u z := by
    intro u hu hu0
    have hne : ∀ s t, c₁ u s ≠ c₂ u t := fun s t h => hu0 (honly u hu s t h).1
    have hc₁ : ContDiff ℝ 1 (c₁ u) :=
      (h₁.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
    have hc₂ : ContDiff ℝ 1 (c₂ u) :=
      (h₂.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
    rw [gaussLinking_eq_setIntegral_square hT.le hc₁ hc₂ (hp₁ u) (hp₂ u) hne x₀ y₀]
    have hcont : Continuous (F u) := continuous_gaussIntegrand_of_contDiff hc₁ hc₂ hne
    have hint : IntegrableOn (F u) Sq :=
      (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hdiff := setIntegral_sdiff hUmeas hint hUSq
    have hsum : ∫ z in U, F u z = ∑ p ∈ S, ∫ z in Metric.closedBall p δ, F u z :=
      integral_biUnion_finset S (fun p _ => Metric.isClosed_closedBall.measurableSet) hdisj
        (fun p hp => hint.mono_set (hballSq p hp))
    change ∫ z in Sq, F u z = _
    rw [← hsum]
    linarith
  -- the Gauss integral is constant on each side
  have hright : ∀ u ∈ Ioc 0 b, gaussLinking T (c₁ u) (c₂ u) = gaussLinking T (c₁ b) (c₂ b) := by
    intro u hu
    refine gaussLinking_eq_of_disjoint_on_uIcc h₁ h₂ hp₁ hp₂ ?_
    intro v hv s t h
    rw [uIcc_of_le hu.2] at hv
    have := (honly v ⟨by linarith [hv.1, hu.1], hv.2⟩ s t h).1
    linarith [hv.1, hu.1]
  have hleft : ∀ u ∈ Ico a 0, gaussLinking T (c₁ u) (c₂ u) = gaussLinking T (c₁ a) (c₂ a) := by
    intro u hu
    refine gaussLinking_eq_of_disjoint_on_uIcc h₁ h₂ hp₁ hp₂ ?_
    intro v hv s t h
    rw [uIcc_of_ge hu.1] at hv
    have := (honly v ⟨hv.1, by linarith [hv.2, hu.2]⟩ s t h).1
    linarith [hv.2, hu.2]
  -- the two one-sided limits
  have hlimb := (hpos.add (hoff.mono_left nhdsWithin_le_nhds)).congr'
    (f₂ := fun _ : ℝ => gaussLinking T (c₁ b) (c₂ b)) (by
      filter_upwards [Ioc_mem_nhdsGT hb] with u hu
      rw [← hright u hu, hdecomp u ⟨by linarith [hu.1], hu.2⟩ hu.1.ne'])
  have hlima := (hneg.add (hoff.mono_left nhdsWithin_le_nhds)).congr'
    (f₂ := fun _ : ℝ => gaussLinking T (c₁ a) (c₂ a)) (by
      filter_upwards [Ico_mem_nhdsLT ha] with u hu
      rw [← hleft u hu, hdecomp u ⟨hu.1, by linarith [hu.2]⟩ hu.2.ne])
  have eb := tendsto_nhds_unique tendsto_const_nhds hlimb
  have ea := tendsto_nhds_unique tendsto_const_nhds hlima
  rw [eb, ea, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

end Square

/-- **The jump of the Gauss linking integral across a transversal double point.**  Let `c₁ u`,
`c₂ u` be two families of `T`-periodic curves in `ℝ × ℝ × ℝ`, twice continuously differentiable in
`(u, s)`.  Suppose that for `u ∈ [a, b]`, where `a < 0 < b`, the two curves meet only for `u = 0`,
and then only at the point `c₁ 0 s₀ = c₂ 0 t₀` (the parameters being determined up to periods), and
that there the velocities `A`, `B` of the two curves and the difference `w` of the velocities of
the two moving points are linearly independent.  Then the Gauss linking integral at `u = b` exceeds
that at `u = a` by `4 π sign (det (A, B, w))`: the linking number changes by `± 1`. -/
theorem gaussLinking_jump {T a b s₀ t₀ : ℝ} (hT : 0 < T) (ha : a < 0)
    (hb : 0 < b) (h₁ : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₁ p.1 p.2))
    (h₂ : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₂ p.1 p.2))
    (hp₁ : ∀ u s, c₁ u (s + T) = c₁ u s) (hp₂ : ∀ u t, c₂ u (t + T) = c₂ u t)
    (h0 : c₁ 0 s₀ = c₂ 0 t₀)
    (honly : ∀ u ∈ Icc a b, ∀ s t, c₁ u s = c₂ u t →
      u = 0 ∧ (∃ m : ℤ, s = s₀ + m * T) ∧ (∃ n : ℤ, t = t₀ + n * T))
    (hD : det3 (deriv (c₁ 0) s₀) (deriv (c₂ 0) t₀)
      (deriv (fun v => c₁ v s₀) 0 - deriv (fun v => c₂ v t₀) 0) ≠ 0) :
    gaussLinking T (c₁ b) (c₂ b) - gaussLinking T (c₁ a) (c₂ a)
      = 4 * Real.pi * Real.sign (det3 (deriv (c₁ 0) s₀) (deriv (c₂ 0) t₀)
          (deriv (fun v => c₁ v s₀) 0 - deriv (fun v => c₂ v t₀) 0)) := by
  have key := gaussLinking_jump_finset (x₀ := s₀ - T / 2) (y₀ := t₀ - T / 2) hT ha hb h₁ h₂ hp₁ hp₂
    {(s₀, t₀)}
    (by
      intro p hp
      rw [Finset.mem_singleton.mp hp]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    (by
      intro p hp
      rw [Finset.mem_singleton.mp hp]
      exact h0)
    (by
      intro u hu s t h
      obtain ⟨hu0, hm, hn⟩ := honly u hu s t h
      exact ⟨hu0, (s₀, t₀), Finset.mem_singleton_self _, hm, hn⟩)
    (by
      intro p hp
      rw [Finset.mem_singleton.mp hp]
      exact hD)
  rw [Finset.sum_singleton] at key
  exact key

end GaussLinking
