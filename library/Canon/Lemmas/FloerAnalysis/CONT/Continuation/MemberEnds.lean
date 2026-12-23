/-
The ends of a space of time-pinned solutions.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.Assembly
import Canon.Lemmas.FloerAnalysis.GLUB.Gap

/-!
# The ends of a space of continuation solutions

The solutions of a continuation equation are not translated, and near a broken one the member
stays at bounded time while the disc of the path at that end moves away.  Reading a solution `u`
as `t ↦ (u t, g t)`, with `g` strictly monotone from `-1` to `1`, makes both facts formal: no
solution is a translate of another, and a splice close to a solution has its member near time
zero.  So the neighbourhoods, centres and compactification of broken trajectories apply.

## Main results

* `FloerAnalysis.Continuation.exists_gap_timed`: the length of the neck near a broken solution,
  from one centre functional.
* `FloerAnalysis.Continuation.exists_isEndSystem_of_members`: with gluing and breaking, a
  one-manifold of solutions has one end for each broken solution, along which the solutions are
  the glued ones.
-/

open Set Filter Topology
open scoped Manifold

noncomputable section

namespace FloerAnalysis.Continuation

open GLUB

variable {σ W K : Type*} [MetricSpace W] [TopologicalSpace K] [CompactSpace K]

/-- Attaching a fixed function to a continuous map does not increase distances. -/
theorem continuous_prodMk_right (τ : C(K, ℝ)) : Continuous fun f : C(K, W) => f.prodMk τ := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g => ?_).continuous
  rw [NNReal.coe_one, one_mul, ContinuousMap.dist_le dist_nonneg]
  intro k
  simp only [ContinuousMap.prod_eval, Prod.dist_eq, dist_self]
  exact max_le (ContinuousMap.dist_apply_le_dist k) dist_nonneg

/-- Limits of a piece and of a function of the time are the limits of the pair. -/
theorem hasLimits_prodMk {f : σ → ℝ → W} {x y : W} {φ : ℝ → ℝ} {a b : ℝ} (h : HasLimits f x y)
    (hbot : Tendsto φ atBot (𝓝 a)) (htop : Tendsto φ atTop (𝓝 b)) :
    HasLimits (fun s t => (f s t, φ t)) (x, a) (y, b) := by
  constructor <;> intro ε hε
  · obtain ⟨R, hR⟩ := h.atBot ε hε
    obtain ⟨R', hR'⟩ := (eventually_atBot.1 (Metric.tendsto_nhds.1 hbot ε hε))
    exact ⟨min R R', fun s t ht => max_lt (hR s t (ht.trans (min_le_left _ _)))
      (hR' t (ht.trans (min_le_right _ _)))⟩
  · obtain ⟨R, hR⟩ := h.atTop ε hε
    obtain ⟨R', hR'⟩ := (eventually_atTop.1 (Metric.tendsto_nhds.1 htop ε hε))
    exact ⟨max R R', fun s t ht => max_lt (hR s t ((le_max_left _ _).trans ht))
      (hR' t ((le_max_right _ _).trans ht))⟩

variable {f₁ f₂ : σ → ℝ → W} {φ₁ φ₂ g : ℝ → ℝ} {u : σ → ℝ → W} {ε a b : ℝ}

/-- A solution with its time is close to a splice with times exactly when the solution is close
to the splice and its time to that of the splice. -/
theorem isSplicedAt_prodMk_iff [Nonempty σ] :
    IsSplicedAt (fun s t => (f₁ s t, φ₁ t)) (fun s t => (f₂ s t, φ₂ t)) ε a b
        (fun s t => (u s t, g t)) ↔
      IsSplicedAt f₁ f₂ ε a b u ∧
        ∀ t, |g t - if t ≤ (a + b) / 2 then φ₁ (t - a) else φ₂ (t - b)| ≤ ε := by
  have key : ∀ s t, splice (fun s t => (f₁ s t, φ₁ t)) (fun s t => (f₂ s t, φ₂ t)) a b s t =
      (splice f₁ f₂ a b s t, if t ≤ (a + b) / 2 then φ₁ (t - a) else φ₂ (t - b)) := fun s t => by
    by_cases h : t ≤ (a + b) / 2 <;> simp [splice, h]
  simp only [IsSplicedAt, key, Prod.dist_eq, max_le_iff, Real.dist_eq]
  constructor
  · exact fun h => ⟨⟨h.1, fun s t => (h.2 s t).1⟩, fun t => (h.2 (Classical.arbitrary σ) t).2⟩
  · exact fun h => ⟨h.1.1, fun s t => ⟨h.1.2 s t, h.2 t⟩⟩

variable [TopologicalSpace σ] [CompactSpace σ] [Nonempty σ]
  {M : Type*} [TopologicalSpace M] {ev : M → C(K, W)} {π : σ → ℝ → K} {τ : C(K, ℝ)}
  {x y z : W} {a₁ m b₂ : ℝ} {pick : ℝ → ℝ → ℝ} {times : ℝ → ℝ × ℝ}

/-- **The neck near a broken solution.**  A functional with exactly one zero near the moving time
of every nearby splice pinned at zero, and one solution for each long pinned splice with a zero,
give a length of the neck in the form used by
`FloerAnalysis.GLUB.exists_isEndSystem_of_gluing`. -/
theorem exists_gap_timed (hev : Continuous ev)
    (hinj : ∀ u v, (∀ s t, ev u (π s t) = ev v (π s t)) → u = v) (hτ : ∀ s t, τ (π s t) = g t)
    (hg : StrictMono g) (h₁ : HasLimits f₁ x y) (h₂ : HasLimits f₂ y z)
    (hφ₁b : Tendsto φ₁ atBot (𝓝 a₁)) (hφ₁t : Tendsto φ₁ atTop (𝓝 m))
    (hφ₂b : Tendsto φ₂ atBot (𝓝 m)) (hφ₂t : Tendsto φ₂ atTop (𝓝 b₂))
    (hc₁ : Continuous fun q : σ × ℝ => f₁ q.1 q.2) (hc₂ : Continuous fun q : σ × ℝ => f₂ q.1 q.2)
    (hφ₁c : Continuous φ₁) (hφ₂c : Continuous φ₂)
    (hne₁ : ∃ s t, (f₁ s t, φ₁ t) ≠ (x, a₁)) (hne₂ : ∃ s t, (f₂ s t, φ₂ t) ≠ (z, b₂))
    (hpick : ∀ a b a' b' η, |a' - a| ≤ η → |b' - b| ≤ η → |pick a' b' - pick a b| ≤ η)
    (hpick' : ∀ a b c, pick (a - c) (b - c) = pick a b - c)
    (hpt : ∀ r, pick (times r).1 (times r).2 = r)
    (hlip : ∀ r r', |(times r').1 - (times r).1| ≤ |r' - r| ∧
      |(times r').2 - (times r).2| ≤ |r' - r|)
    (hlen : Function.Bijective fun r => (times r).2 - (times r).1)
    (hpin : ∀ η > 0, ∃ ε > 0, ∀ a b, ε⁻¹ < b - a →
      (∀ t, |g t - if t ≤ (a + b) / 2 then φ₁ (t - a) else φ₂ (t - b)| ≤ ε) →
        |(times (pick a b)).1 - a| ≤ η ∧ |(times (pick a b)).2 - b| ≤ η)
    (htimed : ∀ ε > 0, ∃ G : ℝ, ∀ r, G < (times r).2 - (times r).1 → ∀ t,
      |g t - if t ≤ ((times r).1 + (times r).2) / 2 then φ₁ (t - (times r).1)
        else φ₂ (t - (times r).2)| ≤ ε)
    {Φ : M → ℝ → ℝ} (hΦc : Continuous fun q : M × ℝ => Φ q.1 q.2)
    (hΦ : ∃ δ > 0, ∀ η > 0, ∃ ε > 0, ∀ u r,
      IsSplicedAt f₁ f₂ ε (times r).1 (times r).2 (fun s t => ev u (π s t)) →
        ∃ r', |r' - r| ≤ η ∧ Φ u r' = 0 ∧ ∀ r'', |r'' - r| ≤ δ → Φ u r'' = 0 → r'' = r')
    (hex : ∀ ε > 0, ∃ T₀ : ℝ, ∀ r, T₀ < (times r).2 - (times r).1 → ∃ u,
      IsSplicedAt f₁ f₂ ε (times r).1 (times r).2 (fun s t => ev u (π s t)) ∧ Φ u r = 0)
    (huniq : ∃ ε > 0, ∃ T₀ : ℝ, ∀ r, T₀ < (times r).2 - (times r).1 → ∀ u v,
      IsSplicedAt f₁ f₂ ε (times r).1 (times r).2 (fun s t => ev u (π s t)) → Φ u r = 0 →
      IsSplicedAt f₁ f₂ ε (times r).1 (times r).2 (fun s t => ev v (π s t)) → Φ v r = 0 →
        u = v) :
    ∃ (gap : M → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧
      ContinuousOn gap {u | IsNearBroken (fun s t => (f₁ s t, φ₁ t)) (fun s t => (f₂ s t, φ₂ t))
        ε₀ fun s t => (ev u).prodMk τ (π s t)} ∧
      (∀ u a b d, d < ε₀ → ε₀⁻¹ < b - a → (∀ s t, dist ((ev u).prodMk τ (π s t))
        (splice (fun s t => (f₁ s t, φ₁ t)) (fun s t => (f₂ s t, φ₂ t)) a b s t) ≤ d) →
          |gap u - (b - a)| ≤ 1) ∧
      (∀ ε > 0, ∃ T : ℝ, ∀ r, T < (times r).2 - (times r).1 → ∃ u,
        IsSplicedAt f₁ f₂ ε (times r).1 (times r).2 (fun s t => ev u (π s t)) ∧ Φ u r = 0 ∧
          IsNearBroken (fun s t => (f₁ s t, φ₁ t)) (fun s t => (f₂ s t, φ₂ t)) ε
            (fun s t => (ev u).prodMk τ (π s t)) ∧ gap u = (times r).2 - (times r).1) ∧
      ∃ ε > 0, ∀ u v, IsNearBroken (fun s t => (f₁ s t, φ₁ t)) (fun s t => (f₂ s t, φ₂ t)) ε
          (fun s t => (ev u).prodMk τ (π s t)) →
        IsNearBroken (fun s t => (f₁ s t, φ₁ t)) (fun s t => (f₂ s t, φ₂ t)) ε
          (fun s t => (ev v).prodMk τ (π s t)) → gap u = gap v → u = v := by
  set F₁ : σ → ℝ → W × ℝ := fun s t => (f₁ s t, φ₁ t)
  set F₂ : σ → ℝ → W × ℝ := fun s t => (f₂ s t, φ₂ t)
  set U : M → σ → ℝ → W × ℝ := fun u s t => (ev u).prodMk τ (π s t) with hUdef
  have hU : ∀ u, U u = fun s t => (ev u (π s t), g t) := fun u => by
    funext s t
    simp [U, hτ]
  have hev' : Continuous fun u => (ev u).prodMk τ := (continuous_prodMk_right τ).comp hev
  have hF₁ : HasLimits F₁ (x, a₁) (y, m) := hasLimits_prodMk h₁ hφ₁b hφ₁t
  have hF₂ : HasLimits F₂ (y, m) (z, b₂) := hasLimits_prodMk h₂ hφ₂b hφ₂t
  have hC₁ : Continuous fun q : σ × ℝ => F₁ q.1 q.2 := hc₁.prodMk (hφ₁c.comp continuous_snd)
  have hC₂ : Continuous fun q : σ × ℝ => F₂ q.1 q.2 := hc₂.prodMk (hφ₂c.comp continuous_snd)
  have hsplit : ∀ {u ε a b}, IsSplicedAt F₁ F₂ ε a b (U u) ↔
      IsSplicedAt f₁ f₂ ε a b (fun s t => ev u (π s t)) ∧
        ∀ t, |g t - if t ≤ (a + b) / 2 then φ₁ (t - a) else φ₂ (t - b)| ≤ ε := fun {u ε a b} => by
    rw [hU u]
    exact isSplicedAt_prodMk_iff
  -- a splice close to a solution is close to a pinned one
  have hmove : ∀ η > 0, ∀ κ > 0, ∃ ε > 0, ∀ u a b, IsSplicedAt F₁ F₂ ε a b (U u) →
      (|(times (pick a b)).1 - a| ≤ η ∧ |(times (pick a b)).2 - b| ≤ η) ∧
      IsSplicedAt f₁ f₂ κ (times (pick a b)).1 (times (pick a b)).2
        (fun s t => ev u (π s t)) := by
    intro η hη κ hκ
    obtain ⟨η', hη', G, hS⟩ := exists_dist_splice_le h₁ h₂ hc₁ hc₂ (half_pos hκ)
    obtain ⟨e, he, hpin'⟩ := hpin (min (min η η') 1) (by positivity)
    refine ⟨min (min e (κ / 2)) (1 / (|G| + κ⁻¹ + 3)), by positivity, fun u a b h => ?_⟩
    set ε := min (min e (κ / 2)) (1 / (|G| + κ⁻¹ + 3))
    have hε : 0 < ε := by positivity
    have hinv : |G| + κ⁻¹ + 3 ≤ ε⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hε, ← one_div]
      exact min_le_right _ _
    obtain ⟨hW, ht⟩ := hsplit.1 h
    have hle : ε ≤ e := (min_le_left _ _).trans (min_le_left _ _)
    obtain ⟨h1, h2⟩ := hpin' a b ((inv_anti₀ hε hle).trans_lt h.1) fun t => (ht t).trans hle
    have m1 := (min_le_left (min η η') 1).trans (min_le_left η η')
    have m2 := (min_le_left (min η η') 1).trans (min_le_right η η')
    have m3 := min_le_right (min η η') 1
    obtain ⟨h1l, h1u⟩ := abs_le.1 h1
    obtain ⟨h2l, h2u⟩ := abs_le.1 h2
    have hG := le_abs_self G
    have hκ' := inv_pos.2 hκ
    have hab := h.1
    refine ⟨⟨h1.trans m1, h2.trans m1⟩, by linarith [abs_nonneg G], fun s t => ?_⟩
    have e1 := hS a b _ _ (by linarith) (h1.trans m2) (h2.trans m2) s t
    have e2 := hW.2 s t
    have e3 := (min_le_left _ _ : ε ≤ min e (κ / 2)).trans (min_le_right _ _)
    linarith [dist_triangle (ev u (π s t)) (splice f₁ f₂ a b s t)
      (splice f₁ f₂ (times (pick a b)).1 (times (pick a b)).2 s t)]
  have hcentre : IsCentre U F₁ F₂ pick Φ := by
    refine ⟨hΦc, fun u v c huv r => ?_, ?_⟩
    · obtain ⟨s₀⟩ := (inferInstance : Nonempty σ)
      have hc : (0 : ℝ) + c = 0 := hg.injective (by
        have := (congrArg Prod.snd (huv s₀ 0)).symm
        simpa [hU] using this)
      rw [zero_add] at hc
      subst hc
      rw [add_zero, hinj v u fun s t => by
        simpa [hU] using congrArg Prod.fst (huv s t)]
    · obtain ⟨δ, hδ, hu⟩ := hΦ
      refine ⟨δ, hδ, fun η hη => ?_⟩
      obtain ⟨κ, hκ, H⟩ := hu η hη
      obtain ⟨ε, hε, H'⟩ := hmove η hη κ hκ
      exact ⟨ε, hε, fun u a b h => H u _ (H' u a b h).2⟩
  have hcs₁ : ∀ s, Continuous (F₁ s) := fun s =>
    hC₁.comp (continuous_const.prodMk continuous_id)
  have hcs₂ : ∀ s, Continuous (F₂ s) := fun s =>
    hC₂.comp (continuous_const.prodMk continuous_id)
  obtain ⟨εU, hεU, TU, hU'⟩ := huniq
  obtain ⟨ηS, hηS, G, hS⟩ := exists_dist_splice_le hF₁ hF₂ hC₁ hC₂ (half_pos hεU)
  set η := min (ηS / 2) (1 / 4)
  have hη : 0 < η := by positivity
  obtain ⟨e₁, he₁, c, hcont, -, ρ, hρ, hc'⟩ :=
    exists_centre hev' hF₁ hF₂ hne₁ hne₂ hcs₁ hcs₂ hpick hpick' hcentre hη
  obtain ⟨e₂, he₂, hmove'⟩ := hmove η hη εU hεU
  set ε₀ := min e₁ e₂
  have hε₀ : 0 < ε₀ := lt_min he₁ he₂
  -- the times of a nearby splice
  have hnear : ∀ u a b, IsSplicedAt F₁ F₂ ε₀ a b (U u) → IsNearBroken F₁ F₂ e₁ (U u) →
      |(times (c u)).1 - a| ≤ 2 * η ∧ |(times (c u)).2 - b| ≤ 2 * η ∧ Φ u (c u) = 0 ∧
        ∀ r, |r - pick a b| ≤ ρ → Φ u r = 0 → r = c u := by
    intro u a b h hN
    obtain ⟨h1, h2, h3⟩ := hc' u a b (h.mono hε₀ (min_le_left _ _)) hN
    obtain ⟨⟨p1, p2⟩, -⟩ := hmove' u a b (h.mono hε₀ (min_le_right _ _))
    obtain ⟨l1, l2⟩ := hlip (pick a b) (c u)
    refine ⟨?_, ?_, h2, h3⟩
    · linarith [abs_sub_le (times (c u)).1 (times (pick a b)).1 a]
    · linarith [abs_sub_le (times (c u)).2 (times (pick a b)).2 b]
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  refine ⟨fun u => (times (c u)).2 - (times (c u)).1, ε₀, hε₀, ?_, ?_, ?_, ?_⟩
  · have htc : ∀ i : ℝ × ℝ → ℝ, (∀ r r', |i (times r') - i (times r)| ≤ |r' - r|) →
        Continuous fun r => i (times r) := fun i hi =>
      (LipschitzWith.of_dist_le_mul (K := 1) fun r r' => by
        simpa [Real.dist_eq] using hi r' r).continuous
    have hcon := hcont.mono fun u (hu : IsNearBroken F₁ F₂ ε₀ (U u)) =>
      IsNearBroken.mono hu hε₀ (min_le_left e₁ e₂)
    exact ((htc Prod.snd fun r r' => (hlip r r').2).comp_continuousOn hcon).sub
      ((htc Prod.fst fun r r' => (hlip r r').1).comp_continuousOn hcon)
  · intro u a b d hd hab hdist
    have hN : IsNearBroken F₁ F₂ ε₀ (U u) := ⟨a, b, d, hd, hab, hdist⟩
    obtain ⟨p1, p2, -⟩ := hnear u a b ⟨hab, fun s t => (hdist s t).trans hd.le⟩
      (hN.mono hε₀ (min_le_left _ _))
    obtain ⟨p1l, p1u⟩ := abs_le.1 p1
    obtain ⟨p2l, p2u⟩ := abs_le.1 p2
    show |(times (c u)).2 - (times (c u)).1 - (b - a)| ≤ 1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · intro ε hε
    set ε' := min (ε / 2) (ε₀ / 2) with hε'def
    have hε' : 0 < ε' := by positivity
    obtain ⟨G', hG'⟩ := htimed ε' hε'
    obtain ⟨T₀, hT₀⟩ := hex ε' hε'
    refine ⟨max G' T₀, fun r hl => ?_⟩
    obtain ⟨u, hu, hu0⟩ := hT₀ r ((le_max_right _ _).trans_lt hl)
    have hsp : IsSplicedAt F₁ F₂ ε' (times r).1 (times r).2 (U u) :=
      hsplit.2 ⟨hu, hG' r ((le_max_left _ _).trans_lt hl)⟩
    have e1 := min_le_left (ε / 2) (ε₀ / 2)
    have e2 := min_le_right (ε / 2) (ε₀ / 2)
    refine ⟨u, hu.mono hε' (by linarith), hu0,
      hsp.isNearBroken hε' (by linarith [hε'def.le, hε'def.ge]), ?_⟩
    obtain ⟨-, -, -, h3⟩ := hnear u _ _ (hsp.mono hε' (by linarith [hε'def.le]))
      ((hsp.isNearBroken hε' (show ε' < ε₀ by linarith [hε'def.le])).mono hε₀ (min_le_left _ _))
    have hr : r = c u := h3 r (by rw [hpt, sub_self, abs_zero]; exact hρ.le) hu0
    simp only [← hr]
  · set ε := min (min (εU / 2) (ε₀ / 2)) (1 / (|TU| + |G| + εU⁻¹ + 3)) with hεdef
    have hε : 0 < ε := by positivity
    have hinv : |TU| + |G| + εU⁻¹ + 3 ≤ ε⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hε, ← one_div]
      exact min_le_right _ _
    have hεU2 : ε ≤ εU / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hεε₀ : ε ≤ ε₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hcentred : ∀ w, IsNearBroken F₁ F₂ ε (U w) → TU < (times (c w)).2 - (times (c w)).1 ∧
        IsSplicedAt f₁ f₂ εU (times (c w)).1 (times (c w)).2 (fun s t => ev w (π s t)) ∧
          Φ w (c w) = 0 := by
      intro w hw
      obtain ⟨a, b, hab⟩ := hw.exists_isSplicedAt
      obtain ⟨p1, p2, h0, -⟩ := hnear w a b (hab.mono hε (by linarith))
        (hw.mono hε (by linarith [min_le_left e₁ e₂]))
      have hηS' : η ≤ ηS / 2 := min_le_left _ _
      obtain ⟨p1l, p1u⟩ := abs_le.1 p1
      obtain ⟨p2l, p2u⟩ := abs_le.1 p2
      have habl := hab.1
      have hG := le_abs_self G
      have hG0 := abs_nonneg G
      have hT := le_abs_self TU
      have hT0 := abs_nonneg TU
      have hεU' := inv_pos.2 hεU
      refine ⟨by linarith, ((hsplit (u := w) (a := (times (c w)).1) (b := (times (c w)).2)
        (ε := εU)).1 ⟨by linarith, fun s t => ?_⟩).1, h0⟩
      have e1 := hS a b _ _ (by linarith) (p1.trans (by linarith)) (p2.trans (by linarith)) s t
      have e2 := hab.2 s t
      linarith [dist_triangle (U w s t) (splice F₁ F₂ a b s t)
        (splice F₁ F₂ (times (c w)).1 (times (c w)).2 s t)]
    refine ⟨ε, hε, fun u v hu hv huv => ?_⟩
    obtain ⟨hT, hus, hu0⟩ := hcentred u hu
    obtain ⟨-, hvs, hv0⟩ := hcentred v hv
    rw [← hlen.1 huv] at hvs hv0
    exact hU' (c u) hT u v hus hu0 hvs hv0

/-- **The ends of a one-manifold of time-pinned solutions.**  The pairs on the left are a piece
`f₀ i` moving to `-∞` and a member `h₀ i` at time zero; on the right a member `h₁ i` and a piece
`f₁ i` moving to `∞`.  With a centre functional for the moving piece, exactly one solution for
each long neck and breaking of sequences, the solutions have a system of ends, one for each pair,
and far out the point `t` of a half line is the solution glued with neck `T₀ + t`: it is close to
the pair spliced at that time and the centre functional vanishes there. -/
theorem exists_isEndSystem_of_members {M ι₀ ι₁ : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [Finite ι₀] [Finite ι₁]
    (hM : ∀ q : M, ∃ Φ : OpenPartialHomeomorph M ℝ, q ∈ Φ.source)
    {ev : M → C(K, W)} (hev : Continuous ev)
    (hinj : ∀ u v, (∀ s t, ev u (π s t) = ev v (π s t)) → u = v)
    (hτ : ∀ s t, τ (π s t) = g t) (hgc : Continuous g) (hg : StrictMono g)
    (hbot : Tendsto g atBot (𝓝 (-1))) (htop : Tendsto g atTop (𝓝 1)) {x z : W}
    (hlim : ∀ u, HasLimits (fun s t => ev u (π s t)) x z)
    -- the pairs on the left
    {y₀ : ι₀ → W} {f₀ h₀ : ι₀ → σ → ℝ → W} (hf₀ : ∀ i, HasLimits (f₀ i) x (y₀ i))
    (hh₀ : ∀ i, HasLimits (h₀ i) (y₀ i) z)
    (hf₀c : ∀ i, Continuous fun q : σ × ℝ => f₀ i q.1 q.2)
    (hh₀c : ∀ i, Continuous fun q : σ × ℝ => h₀ i q.1 q.2) (hne₀ : ∀ i, ∃ s t, f₀ i s t ≠ x)
    (hdiff₀ : Pairwise fun i j =>
      ¬((∃ r : ℝ, ∀ s t, f₀ i s t = f₀ j s (t - r)) ∧ h₀ i = h₀ j))
    {Φ₀ : ι₀ → M → ℝ → ℝ} (hΦ₀c : ∀ i, Continuous fun q : M × ℝ => Φ₀ i q.1 q.2)
    (hΦ₀ : ∀ i, ∃ δ > 0, ∀ η > 0, ∃ ε > 0, ∀ u r,
      IsSplicedAt (f₀ i) (h₀ i) ε r 0 (fun s t => ev u (π s t)) →
        ∃ r', |r' - r| ≤ η ∧ Φ₀ i u r' = 0 ∧
          ∀ r'', |r'' - r| ≤ δ → Φ₀ i u r'' = 0 → r'' = r')
    (hex₀ : ∀ i, ∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ u,
      IsSplicedAt (f₀ i) (h₀ i) ε (-T) 0 (fun s t => ev u (π s t)) ∧ Φ₀ i u (-T) = 0)
    (huniq₀ : ∀ i, ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ u v,
      IsSplicedAt (f₀ i) (h₀ i) ε (-T) 0 (fun s t => ev u (π s t)) → Φ₀ i u (-T) = 0 →
      IsSplicedAt (f₀ i) (h₀ i) ε (-T) 0 (fun s t => ev v (π s t)) → Φ₀ i v (-T) = 0 → u = v)
    -- the pairs on the right
    {y₁ : ι₁ → W} {h₁ f₁ : ι₁ → σ → ℝ → W} (hh₁ : ∀ i, HasLimits (h₁ i) x (y₁ i))
    (hf₁ : ∀ i, HasLimits (f₁ i) (y₁ i) z)
    (hh₁c : ∀ i, Continuous fun q : σ × ℝ => h₁ i q.1 q.2)
    (hf₁c : ∀ i, Continuous fun q : σ × ℝ => f₁ i q.1 q.2) (hne₁ : ∀ i, ∃ s t, f₁ i s t ≠ z)
    (hdiff₁ : Pairwise fun i j =>
      ¬(h₁ i = h₁ j ∧ ∃ r : ℝ, ∀ s t, f₁ i s t = f₁ j s (t - r)))
    {Φ₁ : ι₁ → M → ℝ → ℝ} (hΦ₁c : ∀ i, Continuous fun q : M × ℝ => Φ₁ i q.1 q.2)
    (hΦ₁ : ∀ i, ∃ δ > 0, ∀ η > 0, ∃ ε > 0, ∀ u r,
      IsSplicedAt (h₁ i) (f₁ i) ε 0 r (fun s t => ev u (π s t)) →
        ∃ r', |r' - r| ≤ η ∧ Φ₁ i u r' = 0 ∧
          ∀ r'', |r'' - r| ≤ δ → Φ₁ i u r'' = 0 → r'' = r')
    (hex₁ : ∀ i, ∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ u,
      IsSplicedAt (h₁ i) (f₁ i) ε 0 T (fun s t => ev u (π s t)) ∧ Φ₁ i u T = 0)
    (huniq₁ : ∀ i, ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ u v,
      IsSplicedAt (h₁ i) (f₁ i) ε 0 T (fun s t => ev u (π s t)) → Φ₁ i u T = 0 →
      IsSplicedAt (h₁ i) (f₁ i) ε 0 T (fun s t => ev v (π s t)) → Φ₁ i v T = 0 → u = v)
    -- breaking
    (hbreak : ∀ w : ℕ → M, (∃ q, ∃ k : ℕ → ℕ, StrictMono k ∧
        Tendsto (fun n => w (k n)) atTop (𝓝 q)) ∨
      (∃ i, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop,
        ∃ r, IsSplicedAt (f₀ i) (h₀ i) ε r 0 fun s t => ev (w (k n)) (π s t)) ∨
      ∃ i, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop,
        ∃ r, IsSplicedAt (h₁ i) (f₁ i) ε 0 r fun s t => ev (w (k n)) (π s t)) :
    ∃ (e : ι₀ ⊕ ι₁ → ℝ → M) (T₀ : ℝ), IsEndSystem e ∧
      (∀ i, ∀ ε > 0, ∀ᶠ l in atTop,
        IsSplicedAt (f₀ i) (h₀ i) ε (-(T₀ + l)) 0 (fun s t => ev (e (Sum.inl i) l) (π s t)) ∧
          Φ₀ i (e (Sum.inl i) l) (-(T₀ + l)) = 0) ∧
      ∀ i, ∀ ε > 0, ∀ᶠ l in atTop,
        IsSplicedAt (h₁ i) (f₁ i) ε 0 (T₀ + l) (fun s t => ev (e (Sum.inr i) l) (π s t)) ∧
          Φ₁ i (e (Sum.inr i) l) (T₀ + l) = 0 := by
  have hlt₁ : ∀ t, g t < 1 := fun t =>
    (hg (lt_add_one t)).trans_le (hg.monotone.ge_of_tendsto htop _)
  have hgt₁ : ∀ t, -1 < g t := fun t =>
    (hg.monotone.le_of_tendsto hbot _).trans_lt (hg (sub_one_lt t))
  -- the time of a member near a solution is near zero
  have hpin : ∀ η > 0, ∃ ε > 0, ∀ b, |g b - g 0| ≤ ε → |b| ≤ η := fun η hη => by
    have h1 := hg hη
    have h2 := hg (neg_lt_zero.2 hη)
    refine ⟨min (g η - g 0) (g 0 - g (-η)) / 2,
      half_pos (lt_min (by linarith) (by linarith)), fun b hb => ?_⟩
    obtain ⟨hbl, hbu⟩ := abs_le.1 hb
    have e1 := min_le_left (g η - g 0) (g 0 - g (-η))
    have e2 := min_le_right (g η - g 0) (g 0 - g (-η))
    refine abs_le.2 ⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩
    · linarith [hg h]
    · linarith [hg h]
  -- the time of the moving piece of a pinned splice is nearly constant
  have htimed₀ : ∀ ε > 0, ∃ G : ℝ, ∀ r, G < 0 - r → ∀ t,
      |g t - if t ≤ (r + 0) / 2 then (-1 : ℝ) else g (t - 0)| ≤ ε := fun ε hε => by
    obtain ⟨R, hR⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 hbot ε hε)
    refine ⟨-2 * R, fun r hr t => ?_⟩
    split_ifs with ht
    · exact (hR t (by linarith)).le
    · simpa using hε.le
  have htimed₁ : ∀ ε > 0, ∃ G : ℝ, ∀ r, G < r - 0 → ∀ t,
      |g t - if t ≤ (0 + r) / 2 then g (t - 0) else (1 : ℝ)| ≤ ε := fun ε hε => by
    obtain ⟨R, hR⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 htop ε hε)
    refine ⟨2 * R, fun r hr t => ?_⟩
    split_ifs with ht
    · simpa using hε.le
    · exact (hR t (by linarith [not_le.1 ht])).le
  have hg₀ : ∀ i, _ := fun i => exists_gap_timed (W := W) (f₁ := f₀ i) (f₂ := h₀ i)
    (φ₁ := fun _ => -1) (φ₂ := g) (pick := fun a _ => a) (times := fun r => (r, 0)) hev hinj hτ
    hg (hf₀ i) (hh₀ i) tendsto_const_nhds tendsto_const_nhds hbot htop (hf₀c i) (hh₀c i)
    continuous_const hgc ((hne₀ i).imp fun _ => Exists.imp fun _ h h' => h (congrArg Prod.fst h'))
    ⟨Classical.arbitrary σ, 0, fun h => (hlt₁ 0).ne (congrArg Prod.snd h)⟩
    (fun _ _ _ _ _ h _ => h) (fun _ _ _ => rfl) (fun _ => rfl) (fun r r' => by simp)
    (by
      refine ⟨fun r r' h => ?_, fun l => ⟨-l, by simp⟩⟩
      simpa using h)
    (fun η hη => by
      obtain ⟨ε, hε, H⟩ := hpin η hη
      refine ⟨ε, hε, fun a b hab h => ⟨by simpa using hη.le, ?_⟩⟩
      have hb := h b
      rw [if_neg (by linarith [inv_pos.2 hε]), sub_self] at hb
      simpa using H b hb)
    htimed₀ (hΦ₀c i) (hΦ₀ i)
    (fun ε hε => by
      obtain ⟨T₀, hT₀⟩ := hex₀ i ε hε
      exact ⟨T₀, fun r hr => by simpa using hT₀ (-r) (by simpa using hr)⟩)
    (by
      obtain ⟨ε, hε, T₀, hT₀⟩ := huniq₀ i
      exact ⟨ε, hε, T₀, fun r hr => by simpa using hT₀ (-r) (by simpa using hr)⟩)
  have hg₁ : ∀ i, _ := fun i => exists_gap_timed (W := W) (f₁ := h₁ i) (f₂ := f₁ i)
    (φ₁ := g) (φ₂ := fun _ => 1) (pick := fun _ b => b) (times := fun r => (0, r)) hev hinj hτ
    hg (hh₁ i) (hf₁ i) hbot htop tendsto_const_nhds tendsto_const_nhds (hh₁c i) (hf₁c i)
    hgc continuous_const ⟨Classical.arbitrary σ, 0, fun h => (hgt₁ 0).ne' (congrArg Prod.snd h)⟩
    ((hne₁ i).imp fun _ => Exists.imp fun _ h h' => h (congrArg Prod.fst h'))
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ => rfl) (fun _ => rfl) (fun r r' => by simp)
    (by
      refine ⟨fun r r' h => ?_, fun l => ⟨l, by simp⟩⟩
      simpa using h)
    (fun η hη => by
      obtain ⟨ε, hε, H⟩ := hpin η hη
      refine ⟨ε, hε, fun a b hab h => ⟨?_, by simpa using hη.le⟩⟩
      have ha := h a
      rw [if_pos (by linarith [inv_pos.2 hε]), sub_self] at ha
      simpa using H a ha)
    htimed₁ (hΦ₁c i) (hΦ₁ i)
    (fun ε hε => by
      obtain ⟨T₀, hT₀⟩ := hex₁ i ε hε
      exact ⟨T₀, fun r hr => hT₀ r (by simpa using hr)⟩)
    (by
      obtain ⟨ε, hε, T₀, hT₀⟩ := huniq₁ i
      exact ⟨ε, hε, T₀, fun r hr => hT₀ r (by simpa using hr)⟩)
  choose gap₀ e₀ he₀ hgc₀ hgl₀ hge₀ hgu₀ using hg₀
  choose gap₁ e₁ he₁ hgc₁ hgl₁ hge₁ hgu₁ using hg₁
  -- breaking, with the times
  have hnear : ∀ {f h : σ → ℝ → W} {φ φ' : ℝ → ℝ} (w : ℕ → M) (times : ℝ → ℝ × ℝ)
      (k : ℕ → ℕ), StrictMono k →
      (∀ ε > 0, ∃ G : ℝ, ∀ r, G < (times r).2 - (times r).1 → ∀ t,
        |g t - if t ≤ ((times r).1 + (times r).2) / 2 then φ (t - (times r).1)
          else φ' (t - (times r).2)| ≤ ε) →
      (∀ ε > 0, ∀ᶠ n in atTop, ∃ r, IsSplicedAt f h ε (times r).1 (times r).2
        fun s t => ev (w (k n)) (π s t)) →
      ∃ (k' : ℕ → ℕ) (ε : ℕ → ℝ), StrictMono k' ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ n, 0 < ε n ∧
        IsNearBroken (fun s t => (f s t, φ t)) (fun s t => (h s t, φ' t)) (ε n)
          fun s t => (ev (w (k' n))).prodMk τ (π s t) := by
    intro f h φ φ' w times k hk htimed hsp
    have key : ∀ n : ℕ, ∀ᶠ j in atTop, IsNearBroken (fun s t => (f s t, φ t))
        (fun s t => (h s t, φ' t)) (1 / ((n : ℝ) + 1))
          fun s t => (ev (w (k j))).prodMk τ (π s t) := fun n => by
      set e : ℝ := 1 / ((n : ℝ) + 1)
      have he : 0 < e := by positivity
      obtain ⟨G, hG⟩ := htimed (e / 2) (half_pos he)
      set e' : ℝ := min (e / 2) (1 / (|G| + 1))
      have he' : 0 < e' := by positivity
      filter_upwards [hsp e' he'] with j ⟨r, hr⟩
      have hGr : G < (times r).2 - (times r).1 := by
        have h1 : |G| + 1 ≤ e'⁻¹ := by
          rw [le_inv_comm₀ (by positivity) he', ← one_div]
          exact min_le_right _ _
        linarith [le_abs_self G, hr.1]
      have hsp' : IsSplicedAt (fun s t => (f s t, φ t)) (fun s t => (h s t, φ' t)) (e / 2)
          (times r).1 (times r).2 fun s t => (ev (w (k j)) (π s t), g t) :=
        isSplicedAt_prodMk_iff.2 ⟨hr.mono he' (min_le_left _ _), hG r hGr⟩
      simpa [ContinuousMap.prod_eval, hτ] using hsp'.isNearBroken (half_pos he) (half_lt_self he)
    obtain ⟨k', hk', hk''⟩ := extraction_forall_of_eventually key
    exact ⟨k ∘ k', fun n => 1 / ((n : ℝ) + 1), hk.comp hk',
      tendsto_one_div_add_atTop_nhds_zero_nat, fun n => ⟨by positivity, hk'' n⟩⟩
  refine (exists_isEndSystem_of_gluing (A := M) (q := id) (ι := ι₀ ⊕ ι₁) hM
    (ev := fun u => (ev u).prodMk τ) ((continuous_prodMk_right τ).comp hev) π IsOpenMap.id
    Function.surjective_id (fun u v huv => ⟨0, fun s t => by rw [add_zero, show u = v from huv]⟩)
    (x := (x, -1)) (z := (z, 1)) (fun u => ?_)
    (y := Sum.elim (fun i => (y₀ i, -1)) fun i => (y₁ i, 1))
    (f₁ := Sum.elim (fun i s t => (f₀ i s t, (-1 : ℝ))) fun i s t => (h₁ i s t, g t))
    (f₂ := Sum.elim (fun i s t => (h₀ i s t, g t)) fun i s t => (f₁ i s t, (1 : ℝ)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (gap := Sum.elim gap₀ gap₁) (ε₀ := Sum.elim e₀ e₁) (C := 1)
    ?_ ?_ (fun i u v _ huv => congrArg (Sum.elim gap₀ gap₁ i) huv) ?_ ?_ ?_ ?_).elim
      fun e h => ?_
  · have := hasLimits_prodMk (hlim u) hbot htop
    simpa [ContinuousMap.prod_eval, hτ] using this
  · rintro (i | i)
    exacts [hasLimits_prodMk (hf₀ i) tendsto_const_nhds tendsto_const_nhds,
      hasLimits_prodMk (hh₁ i) hbot htop]
  · rintro (i | i)
    exacts [hasLimits_prodMk (hh₀ i) hbot htop,
      hasLimits_prodMk (hf₁ i) tendsto_const_nhds tendsto_const_nhds]
  · rintro (i | i) s
    exacts [((hf₀c i).comp (Continuous.prodMk_right s)).prodMk continuous_const,
      ((hh₁c i).comp (Continuous.prodMk_right s)).prodMk hgc]
  · rintro (i | i) s
    exacts [((hh₀c i).comp (Continuous.prodMk_right s)).prodMk hgc,
      ((hf₁c i).comp (Continuous.prodMk_right s)).prodMk continuous_const]
  · rintro (i | i)
    exacts [(hne₀ i).imp fun _ => Exists.imp fun _ h h' => h (congrArg Prod.fst h'),
      ⟨Classical.arbitrary σ, 0, fun h => (hgt₁ 0).ne' (congrArg Prod.snd h)⟩]
  · rintro (i | i)
    exacts [⟨Classical.arbitrary σ, 0, fun h => (hlt₁ 0).ne (congrArg Prod.snd h)⟩,
      (hne₁ i).imp fun _ => Exists.imp fun _ h h' => h (congrArg Prod.fst h')]
  · obtain ⟨s₀⟩ := (inferInstance : Nonempty σ)
    rintro (i | i) (j | j) hij ⟨⟨r, hr⟩, r', hr'⟩
    · have h0 : r' = 0 := by
        have := hg.injective (congrArg Prod.snd (hr' s₀ r'))
        simpa using this
      subst h0
      refine hdiff₀ (fun h => hij (congrArg Sum.inl h))
        ⟨⟨r, fun s t => congrArg Prod.fst (hr s t)⟩, funext fun s => funext fun t => ?_⟩
      simpa using congrArg Prod.fst (hr' s t)
    · exact (hlt₁ 0).ne (congrArg Prod.snd (hr' s₀ 0))
    · exact (hlt₁ (0 - r')).ne (congrArg Prod.snd (hr' s₀ 0)).symm
    · have h0 : r = 0 := by
        have := hg.injective (congrArg Prod.snd (hr s₀ r))
        simpa using this
      subst h0
      refine hdiff₁ (fun h => hij (congrArg Sum.inr h))
        ⟨funext fun s => funext fun t => ?_, ⟨r', fun s t => congrArg Prod.fst (hr' s t)⟩⟩
      simpa using congrArg Prod.fst (hr s t)
  · rintro (i | i)
    exacts [he₀ i, he₁ i]
  · rintro (i | i)
    exacts [hgc₀ i, hgc₁ i]
  · rintro (i | i)
    exacts [hgl₀ i, hgl₁ i]
  · rintro (i | i) ε hε
    · obtain ⟨G, hG⟩ := hge₀ i ε hε
      refine ⟨G, fun l hl => ?_⟩
      obtain ⟨u, -, -, hu, hgu⟩ := hG (-l) (show G < 0 - -l by linarith)
      exact ⟨u, hu, show gap₀ i u = l by rw [hgu]; ring⟩
    · obtain ⟨G, hG⟩ := hge₁ i ε hε
      refine ⟨G, fun l hl => ?_⟩
      obtain ⟨u, -, -, hu, hgu⟩ := hG l (show G < l - 0 by linarith)
      exact ⟨u, hu, show gap₁ i u = l by rw [hgu]; ring⟩
  · rintro (i | i)
    exacts [hgu₀ i, hgu₁ i]
  · intro w
    rcases hbreak w with h | ⟨i, k, hk, h⟩ | ⟨i, k, hk, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨Sum.inl i, hnear w (fun r => (r, 0)) k hk htimed₀ h⟩
    · exact Or.inr ⟨Sum.inr i, hnear w (fun r => (0, r)) k hk htimed₁ h⟩
  -- far out the half lines consist of the glued solutions
  obtain ⟨T₀, he, ⟨ε₁, hε₁, heq⟩, -⟩ := h
  refine ⟨e, T₀, he, fun i ε hε => ?_, fun i ε hε => ?_⟩
  · have hm : 0 < min ε ε₁ := lt_min hε hε₁
    obtain ⟨G, hG⟩ := hge₀ i _ hm
    filter_upwards [eventually_gt_atTop (G - T₀), eventually_gt_atTop 0] with l hl hl0
    obtain ⟨u, hsp, hΦ, hnb, hgu⟩ := hG (-(T₀ + l)) (show G < 0 - -(T₀ + l) by linarith)
    have hgu' : gap₀ i u = T₀ + l := by
      rw [hgu]
      ring
    have hu : u = e (Sum.inl i) (gap₀ i u - T₀) :=
      heq (Sum.inl i) u (IsNearBroken.mono hnb hm (min_le_right _ _))
        (show T₀ < gap₀ i u by rw [hgu']; linarith)
    rw [hgu', add_sub_cancel_left] at hu
    exact hu ▸ ⟨hsp.mono hm (min_le_left _ _), hΦ⟩
  · have hm : 0 < min ε ε₁ := lt_min hε hε₁
    obtain ⟨G, hG⟩ := hge₁ i _ hm
    filter_upwards [eventually_gt_atTop (G - T₀), eventually_gt_atTop 0] with l hl hl0
    obtain ⟨u, hsp, hΦ, hnb, hgu⟩ := hG (T₀ + l) (show G < T₀ + l - 0 by linarith)
    have hgu' : gap₁ i u = T₀ + l := by
      rw [hgu]
      ring
    have hu : u = e (Sum.inr i) (gap₁ i u - T₀) :=
      heq (Sum.inr i) u (IsNearBroken.mono hnb hm (min_le_right _ _))
        (show T₀ < gap₁ i u by rw [hgu']; linarith)
    rw [hgu', add_sub_cancel_left] at hu
    exact hu ▸ ⟨hsp.mono hm (min_le_left _ _), hΦ⟩

end FloerAnalysis.Continuation
