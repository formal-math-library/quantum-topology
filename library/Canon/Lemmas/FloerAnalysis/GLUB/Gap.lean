/-
The gap of a trajectory near a broken pair, from two centre functionals.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.BrokenTimes

/-!
# The gap near a broken pair

A centre functional for a pair is a continuous `Φ u r`, covariant under translation, which near a
splice has exactly one zero `r` close to the time of the splice.  Two of them, for the two pieces,
give the gap: a continuous function of the trajectory, invariant under translation, which differs
little from the distance of the times of every nearby splice.  Existence and uniqueness of
trajectories centred at `(-T, T)` become existence and uniqueness of orbits with a given gap.

## Main results

* `FloerAnalysis.GLUB.IsCentre`: centre functionals.
* `FloerAnalysis.GLUB.exists_centre`: the centre as a continuous covariant function.
* `FloerAnalysis.GLUB.exists_gap`: the gap, in the form used by
  `FloerAnalysis.GLUB.exists_isEndSystem_of_gluing`.
-/

open Set Filter Topology

namespace FloerAnalysis.GLUB

variable {σ X A : Type*} [MetricSpace X] [TopologicalSpace A]

/-- The function `Φ u r` is a centre functional for the time `pick a b` of the splices of `f₁`
and `f₂`: continuous, covariant under translation, and, on trajectories close enough to a splice,
with exactly one zero near that time, arbitrarily close to it. -/
structure IsCentre (U : A → σ → ℝ → X) (f₁ f₂ : σ → ℝ → X) (pick : ℝ → ℝ → ℝ)
    (Φ : A → ℝ → ℝ) : Prop where
  /-- The functional is continuous. -/
  continuous : Continuous fun p : A × ℝ => Φ p.1 p.2
  /-- The functional is covariant. -/
  shift : ∀ u v c, (∀ s t, U v s t = U u s (t + c)) → ∀ r, Φ v r = Φ u (r + c)
  /-- Near a splice there is exactly one zero near the time. -/
  exists_unique : ∃ δ > 0, ∀ η > 0, ∃ ε > 0, ∀ u a b, IsSplicedAt f₁ f₂ ε a b (U u) →
    ∃ r, |r - pick a b| ≤ η ∧ Φ u r = 0 ∧ ∀ r', |r' - pick a b| ≤ δ → Φ u r' = 0 → r' = r

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {ev : A → C(K, X)} {π : σ → ℝ → K}
  {f₁ f₂ : σ → ℝ → X} {x y z : X}

/-- **The centre.**  A centre functional gives, near the pair, a continuous covariant function
which is within `η` of the time of every nearby splice and is the only zero near that time. -/
theorem exists_centre (hev : Continuous ev) (h₁ : HasLimits f₁ x y) (h₂ : HasLimits f₂ y z)
    (hne₁ : ∃ s t, f₁ s t ≠ x) (hne₂ : ∃ s t, f₂ s t ≠ z) (hc₁ : ∀ s, Continuous (f₁ s))
    (hc₂ : ∀ s, Continuous (f₂ s)) {pick : ℝ → ℝ → ℝ}
    (hpick : ∀ a b a' b' η, |a' - a| ≤ η → |b' - b| ≤ η → |pick a' b' - pick a b| ≤ η)
    (hpick' : ∀ a b c, pick (a - c) (b - c) = pick a b - c) {Φ : A → ℝ → ℝ}
    (hΦ : IsCentre (fun u s t => ev u (π s t)) f₁ f₂ pick Φ) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∃ c : A → ℝ,
      ContinuousOn c {u | IsNearBroken f₁ f₂ ε fun s t => ev u (π s t)} ∧
      (∀ u v τ, IsNearBroken f₁ f₂ ε (fun s t => ev u (π s t)) →
        (∀ s t, ev v (π s t) = ev u (π s (t + τ))) → c v = c u - τ) ∧
      ∃ ρ > 0, ∀ u a b, IsSplicedAt f₁ f₂ ε a b (fun s t => ev u (π s t)) →
        IsNearBroken f₁ f₂ ε (fun s t => ev u (π s t)) →
          |c u - pick a b| ≤ η ∧ Φ u (c u) = 0 ∧
            ∀ r, |r - pick a b| ≤ ρ → Φ u r = 0 → r = c u := by
  classical
  obtain ⟨δ, hδ, hu⟩ := hΦ.exists_unique
  have hη' : 0 < min (η / 2) (δ / 4) := by positivity
  obtain ⟨ε₁, hε₁, H₁⟩ := hu (min (η / 2) (δ / 4)) hη'
  obtain ⟨ε₂, hε₂, H₂⟩ := exists_times_close h₁ h₂ hne₁ hne₂ hc₁ hc₂ hη'
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  set U : A → σ → ℝ → X := fun u s t => ev u (π s t)
  let c : A → ℝ := fun u =>
    if h : ∃ p : ℝ × ℝ, IsSplicedAt f₁ f₂ ε p.1 p.2 (U u) then
      (H₁ u h.choose.1 h.choose.2 (h.choose_spec.mono hε (min_le_left _ _))).choose
    else 0
  -- the centre is the same zero for every splice
  have key : ∀ u a b, IsSplicedAt f₁ f₂ ε a b (U u) → |c u - pick a b| ≤ min η (δ / 2) ∧
      Φ u (c u) = 0 ∧ ∀ r, |r - pick a b| ≤ δ / 2 → Φ u r = 0 → r = c u := by
    intro u a b hab
    have h : ∃ p : ℝ × ℝ, IsSplicedAt f₁ f₂ ε p.1 p.2 (U u) := ⟨(a, b), hab⟩
    have hc : c u =
        (H₁ u h.choose.1 h.choose.2 (h.choose_spec.mono hε (min_le_left _ _))).choose := dif_pos h
    obtain ⟨hr, hr0, hruniq⟩ :=
      (H₁ u h.choose.1 h.choose.2 (h.choose_spec.mono hε (min_le_left _ _))).choose_spec
    rw [← hc] at hr hr0 hruniq
    obtain ⟨hd₁, hd₂⟩ := H₂ ε hε (min_le_right _ _) _ _ _ _ _ hab h.choose_spec
    have hp := hpick _ _ _ _ _ hd₁ hd₂
    have e1 := min_le_left (η / 2) (δ / 4)
    have e2 := min_le_right (η / 2) (δ / 4)
    refine ⟨le_min ?_ ?_, hr0, fun r hrab hr' => hruniq r ?_ hr'⟩
    · have := abs_sub_le (c u) (pick h.choose.1 h.choose.2) (pick a b)
      linarith
    · have := abs_sub_le (c u) (pick h.choose.1 h.choose.2) (pick a b)
      linarith
    · have := abs_sub_le r (pick a b) (pick h.choose.1 h.choose.2)
      rw [abs_sub_comm (pick a b)] at this
      linarith
  refine ⟨ε, hε, c, ?_, ?_, δ / 2, half_pos hδ, fun u a b hab _ =>
    ⟨(key u a b hab).1.trans (min_le_left _ _), (key u a b hab).2⟩⟩
  · -- continuity
    rintro u ⟨a, b, d, hd, hab, hdist⟩
    refine (Metric.tendsto_nhds.2 fun r hr => ?_).mono_left nhdsWithin_le_nhds
    have hsp : ∀ᶠ v in 𝓝 u, IsSplicedAt f₁ f₂ ε a b (U v) := by
      filter_upwards [(hev.tendsto u).eventually (Metric.ball_mem_nhds _ (sub_pos.2 hd))] with v hv
      refine ⟨hab, fun s t => (dist_triangle _ (ev u (π s t)) _).trans ?_⟩
      have := (ContinuousMap.dist_apply_le_dist (f := ev v) (g := ev u) (π s t)).trans_lt hv
      linarith [hdist s t]
    have hu0 := key u a b ⟨hab, fun s t => (hdist s t).trans hd.le⟩
    set Z : Set ℝ := Icc (pick a b - δ / 2) (pick a b + δ / 2) ∩ {r' | r ≤ |r' - c u|}
    have hZ : IsCompact Z :=
      isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
    have hZne : ∀ r' ∈ Z, Φ u r' ≠ 0 := fun r' hr' h0 => by
      have := hu0.2.2 r' (abs_le.2 ⟨by linarith [hr'.1.1], by linarith [hr'.1.2]⟩) h0
      have h2 : r ≤ |r' - c u| := hr'.2
      rw [this, sub_self, abs_zero] at h2
      linarith
    filter_upwards [hsp, hZ.eventually_forall_of_forall_eventually (P := fun v r' => Φ v r' ≠ 0)
      fun r' hr' =>
        (hΦ.continuous.continuousAt (x := (u, r'))).eventually_ne (hZne r' hr')]
      with v hv hvZ
    obtain ⟨hv1, hv0, -⟩ := key v a b hv
    obtain ⟨hlo, hhi⟩ := abs_le.1 (hv1.trans (min_le_right _ _))
    rw [Real.dist_eq]
    by_contra hfar
    exact hvZ (c v) ⟨⟨by linarith, by linarith⟩, not_lt.1 hfar⟩ hv0
  · intro u v τ hu hτ
    obtain ⟨a, b, hab⟩ := hu.exists_isSplicedAt
    obtain ⟨hu1, hu0, -⟩ := key u a b hab
    have hv : IsSplicedAt f₁ f₂ ε (a - τ) (b - τ) (U v) := by
      have : U v = fun s t => U u s (t + τ) := funext fun s => funext fun t => hτ s t
      rw [this]
      exact hab.shift τ
    obtain ⟨-, -, huniq⟩ := key v _ _ hv
    refine (huniq (c u - τ) ?_ ?_).symm
    · rw [hpick' a b τ, sub_sub_sub_cancel_right]
      exact hu1.trans (min_le_right _ _)
    · rw [hΦ.shift u v τ hτ, sub_add_cancel, hu0]

/-- **The gap of a trajectory near a broken pair**, with gluing stated for trajectories centred
at `(-T, T)` turned into gluing stated for the gap. -/
theorem exists_gap [TopologicalSpace σ] [CompactSpace σ] (hev : Continuous ev) {M : Type*}
    {q : A → M} (htrans : ∀ u v, q u = q v → ∃ c : ℝ, ∀ s t, ev u (π s t) = ev v (π s (t + c)))
    (hshift : ∀ u (c : ℝ), ∃ v, q v = q u ∧ ∀ s t, ev v (π s t) = ev u (π s (t + c)))
    (h₁ : HasLimits f₁ x y) (h₂ : HasLimits f₂ y z) (hne₁ : ∃ s t, f₁ s t ≠ x)
    (hne₂ : ∃ s t, f₂ s t ≠ z) (hc₁ : Continuous fun p : σ × ℝ => f₁ p.1 p.2)
    (hc₂ : Continuous fun p : σ × ℝ => f₂ p.1 p.2) {Φ₁ Φ₂ : A → ℝ → ℝ}
    (hΦ₁ : IsCentre (fun u s t => ev u (π s t)) f₁ f₂ (fun a _ => a) Φ₁)
    (hΦ₂ : IsCentre (fun u s t => ev u (π s t)) f₁ f₂ (fun _ b => b) Φ₂)
    (hex : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ u,
      IsSplicedAt f₁ f₂ ε (-T) T (fun s t => ev u (π s t)) ∧ Φ₁ u (-T) = 0 ∧ Φ₂ u T = 0)
    (huniq : ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ u v,
      IsSplicedAt f₁ f₂ ε (-T) T (fun s t => ev u (π s t)) → Φ₁ u (-T) = 0 → Φ₂ u T = 0 →
      IsSplicedAt f₁ f₂ ε (-T) T (fun s t => ev v (π s t)) → Φ₁ v (-T) = 0 → Φ₂ v T = 0 →
        q u = q v) :
    ∃ (gap : A → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧
      ContinuousOn gap {u | IsNearBroken f₁ f₂ ε₀ fun s t => ev u (π s t)} ∧
      (∀ u v, IsNearBroken f₁ f₂ ε₀ (fun s t => ev u (π s t)) → q u = q v → gap u = gap v) ∧
      (∀ u a b d, d < ε₀ → ε₀⁻¹ < b - a →
        (∀ s t, dist (ev u (π s t)) (splice f₁ f₂ a b s t) ≤ d) → |gap u - (b - a)| ≤ 1) ∧
      (∀ ε > 0, ∃ T : ℝ, ∀ g > T,
        ∃ u, IsNearBroken f₁ f₂ ε (fun s t => ev u (π s t)) ∧ gap u = g) ∧
      ∃ ε > 0, ∀ u v, IsNearBroken f₁ f₂ ε (fun s t => ev u (π s t)) →
        IsNearBroken f₁ f₂ ε (fun s t => ev v (π s t)) → gap u = gap v → q u = q v := by
  obtain ⟨εU, hεU, TU, hU⟩ := huniq
  obtain ⟨ηS, hηS, G, hS⟩ := exists_dist_splice_le h₁ h₂ hc₁ hc₂ (half_pos hεU)
  have hη : 0 < min ηS (1 / 2) := by positivity
  have hcs₁ : ∀ s, Continuous (f₁ s) := fun s => hc₁.comp (continuous_const.prodMk continuous_id)
  have hcs₂ : ∀ s, Continuous (f₂ s) := fun s => hc₂.comp (continuous_const.prodMk continuous_id)
  obtain ⟨e₁, he₁, c₁, hcont₁, hshift₁, ρ₁, hρ₁, hc₁'⟩ := exists_centre hev h₁ h₂ hne₁ hne₂ hcs₁
    hcs₂ (pick := fun a _ => a) (fun _ _ _ _ _ h _ => h) (fun _ _ _ => rfl) hΦ₁ hη
  obtain ⟨e₂, he₂, c₂, hcont₂, hshift₂, ρ₂, hρ₂, hc₂'⟩ := exists_centre hev h₁ h₂ hne₁ hne₂ hcs₁
    hcs₂ (pick := fun _ b => b) (fun _ _ _ _ _ _ h => h) (fun _ _ _ => rfl) hΦ₂ hη
  set ε₀ := min e₁ e₂
  have hε₀ : 0 < ε₀ := lt_min he₁ he₂
  have hsub₁ : ∀ {u}, IsNearBroken f₁ f₂ ε₀ u → IsNearBroken f₁ f₂ e₁ u := fun h =>
    h.mono hε₀ (min_le_left _ _)
  have hsub₂ : ∀ {u}, IsNearBroken f₁ f₂ ε₀ u → IsNearBroken f₁ f₂ e₂ u := fun h =>
    h.mono hε₀ (min_le_right _ _)
  -- both centres of a spliced trajectory
  have hboth : ∀ {ε u a b}, 0 < ε → ε ≤ ε₀ →
      IsSplicedAt f₁ f₂ ε a b (fun s t => ev u (π s t)) →
      IsNearBroken f₁ f₂ ε₀ (fun s t => ev u (π s t)) →
      (|c₁ u - a| ≤ min ηS (1 / 2) ∧ Φ₁ u (c₁ u) = 0 ∧
        ∀ r, |r - a| ≤ ρ₁ → Φ₁ u r = 0 → r = c₁ u) ∧
      |c₂ u - b| ≤ min ηS (1 / 2) ∧ Φ₂ u (c₂ u) = 0 ∧
        ∀ r, |r - b| ≤ ρ₂ → Φ₂ u r = 0 → r = c₂ u := fun hε hle hab hN =>
    ⟨hc₁' _ _ _ (hab.mono hε (hle.trans (min_le_left _ _))) (hsub₁ hN),
      hc₂' _ _ _ (hab.mono hε (hle.trans (min_le_right _ _))) (hsub₂ hN)⟩
  refine ⟨fun u => c₂ u - c₁ u, ε₀, hε₀, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hcont₂.mono fun u h => hsub₂ h).sub (hcont₁.mono fun u h => hsub₁ h)
  · intro u v hu huv
    obtain ⟨c, hc⟩ := htrans v u huv.symm
    show c₂ u - c₁ u = c₂ v - c₁ v
    rw [hshift₁ u v c (hsub₁ hu) hc, hshift₂ u v c (hsub₂ hu) hc]
    ring
  · intro u a b d hd hab hdist
    have hN : IsNearBroken f₁ f₂ ε₀ fun s t => ev u (π s t) := ⟨a, b, d, hd, hab, hdist⟩
    obtain ⟨⟨h1, -, -⟩, h2, -, -⟩ :=
      hboth hε₀ le_rfl ⟨hab, fun s t => (hdist s t).trans hd.le⟩ hN
    have e := min_le_right ηS (1 / 2)
    obtain ⟨h1l, h1u⟩ := abs_le.1 h1
    obtain ⟨h2l, h2u⟩ := abs_le.1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · intro ε hε
    have hε' : 0 < min (ε / 2) (ε₀ / 2) := by positivity
    obtain ⟨T₀, hT₀⟩ := hex _ hε'
    refine ⟨2 * T₀, fun g hg => ?_⟩
    obtain ⟨u, hu, hu1, hu2⟩ := hT₀ (g / 2) (by linarith)
    have e1 := min_le_left (ε / 2) (ε₀ / 2)
    have e2 := min_le_right (ε / 2) (ε₀ / 2)
    refine ⟨u, hu.isNearBroken hε' (by linarith), ?_⟩
    obtain ⟨⟨-, -, hr₁⟩, -, -, hr₂⟩ :=
      hboth hε' (by linarith) hu (hu.isNearBroken hε' (by linarith))
    show c₂ u - c₁ u = g
    rw [← hr₁ _ (by simpa using hρ₁.le) hu1, ← hr₂ _ (by simpa using hρ₂.le) hu2]
    ring
  · set ε := min (min (εU / 2) (ε₀ / 2)) (1 / (|TU| * 2 + |G| + εU⁻¹ + 3))
    have hden : 0 < |TU| * 2 + |G| + εU⁻¹ + 3 := by positivity
    have hε : 0 < ε := by positivity
    have hinv : |TU| * 2 + |G| + εU⁻¹ + 3 ≤ ε⁻¹ := by
      rw [le_inv_comm₀ hden hε, ← one_div]
      exact min_le_right _ _
    have hεhalf : ε ≤ εU / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hεε₀ : ε ≤ ε₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨ε, hε, fun u v hu hv hgap => ?_⟩
    -- centre both trajectories
    have hcentred : ∀ w, IsNearBroken f₁ f₂ ε (fun s t => ev w (π s t)) → ∀ T, 2 * T = c₂ w - c₁ w →
        TU < T ∧ ∃ w', q w' = q w ∧
          IsSplicedAt f₁ f₂ εU (-T) T (fun s t => ev w' (π s t)) ∧ Φ₁ w' (-T) = 0 ∧
            Φ₂ w' T = 0 := by
      intro w hw T hT
      obtain ⟨w', hw', hev'⟩ := hshift w ((c₁ w + c₂ w) / 2)
      have hN' : IsNearBroken f₁ f₂ ε (fun s t => ev w' (π s t)) := by
        simp only [hev']
        exact hw.shift _
      obtain ⟨a, b, hab⟩ := hN'.exists_isSplicedAt
      obtain ⟨⟨h1, h1z, -⟩, h2, h2z, -⟩ :=
        hboth hε (by linarith) hab (hN'.mono hε (by linarith))
      have e1 : c₁ w' = -T := by
        rw [hshift₁ w w' _ (hsub₁ (hw.mono hε (by linarith))) hev']
        linarith
      have e2 : c₂ w' = T := by
        rw [hshift₂ w w' _ (hsub₂ (hw.mono hε (by linarith))) hev']
        linarith
      rw [e1] at h1 h1z
      rw [e2] at h2 h2z
      have eη := min_le_left ηS (1 / 2)
      have eh := min_le_right ηS (1 / 2)
      obtain ⟨h1l, h1u⟩ := abs_le.1 h1
      obtain ⟨h2l, h2u⟩ := abs_le.1 h2
      have habl := hab.1
      have hG := le_abs_self G
      have hT' := le_abs_self TU
      have hG' := abs_nonneg G
      have hT'' := abs_nonneg TU
      have hεU' : 0 < εU⁻¹ := inv_pos.2 hεU
      refine ⟨by linarith, w', hw', ⟨by linarith, fun s t => ?_⟩, h1z, h2z⟩
      have h3 := hS a b (-T) T (by linarith) (h1.trans eη) (h2.trans eη) s t
      have h4 := hab.2 s t
      linarith [dist_triangle (ev w' (π s t)) (splice f₁ f₂ a b s t)
        (splice f₁ f₂ (-T) T s t)]
    obtain ⟨T, hT⟩ : ∃ T, 2 * T = c₂ u - c₁ u := ⟨(c₂ u - c₁ u) / 2, by ring⟩
    obtain ⟨hTU, u', hu', hus, hu1, hu2⟩ := hcentred u hu T hT
    obtain ⟨-, v', hv', hvs, hv1, hv2⟩ := hcentred v hv T (hT.trans hgap)
    rw [← hu', ← hv']
    exact hU T hTU u' v' hus hu1 hu2 hvs hv1 hv2

end FloerAnalysis.GLUB
