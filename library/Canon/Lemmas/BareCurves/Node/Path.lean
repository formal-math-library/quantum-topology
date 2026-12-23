/-
Lemmas only: the smoothings of a node as maps of the old surface.
-/
import Canon.Lemmas.BareCurves.Node.Necks
import Canon.Lemmas.BareCurves.Node.SheetValues

/-!
# The smoothings of a node

The smoothings of a node are given by a curve of tails, along which the square of the difference of
the sheets is the product of a square and of a quadratic polynomial.  Off the node they are maps of
the old surface.

## Main result

* `BareCurves.exists_path`: these maps, a smooth family of holomorphic curves.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

open Series

/-- The factors of the difference of the sheets at a node. -/
private theorem norm_sub_monomial_le {V y : Series} (h : mulInner V (monomial 1) = y)
    (hy : ‖y - monomial 1‖ ≤ 1 / 8) : ‖V - monomial 0‖ ≤ 1 / 8 := by
  have h1 : V - monomial 0 = shift (y - monomial 1) := by
    rw [map_sub, ← h, mulInner_comm, shift_mulInner, shift_monomial, if_neg one_ne_zero]
  rw [h1]
  exact (shift.le_of_opNorm_le norm_shift_le _).trans (by rwa [one_mul])

/-- For small `r` all series are near those at the node. -/
private theorem exists_small {X S : Type} {φ : ℝ → X → Fin 3 → ℂ} {n : ℕ} {Ω : Set ℂ} {t₀ : ℝ}
    {κ : Fin n → ℂ → S} {ε : Fin n → ℂ} {O : Set (ℝ × Series × Series)}
    (hO : O ∈ 𝓝 (t₀, 0, 0)) {w : ℝ × Series × Series → S → X}
    {x y : ℝ × Series × Series → Series × Series}
    (hxy : ∀ᶠ e in 𝓝 (t₀, 0, 0), ContDiffAt ℝ ∞ x e ∧ ContDiffAt ℝ ∞ y e ∧
      HasSheetSeries φ Ω κ ε e.1 (w e) (x e) (y e)) {δ : ℝ} (hδ : 0 < δ)
    {e : ℝ → ℝ × Series × Series} {m : ℝ → ℝ} {V B : ℝ → Series}
    (he : ContDiffOn ℝ ∞ (fun r => (e r, m r, V r, B r)) (ball 0 δ)) (he0 : e 0 = (t₀, 0, 0))
    (hm0 : m 0 = 0) (hV : mulInner (V 0) (monomial 1) = (y (t₀, 0, 0)).1)
    (hy1 : ‖(y (t₀, 0, 0)).1 - monomial 1‖ ≤ 1 / 8) : ∃ δ' > 0, δ' ≤ δ ∧ ∀ r ∈ ball 0 δ',
      (e r ∈ O ∧ ContDiffAt ℝ ∞ x (e r) ∧ ContDiffAt ℝ ∞ y (e r) ∧
        HasSheetSeries φ Ω κ ε (e r).1 (w (e r)) (x (e r)) (y (e r))) ∧
      (‖V r - monomial 0‖ ≤ 1 / 7 ∧ ‖(y (e r)).1 - monomial 1‖ ≤ 1 / 7 ∧ ‖(e r).2.1‖ ≤ 1 / 40 ∧
        |m r| ≤ 1 / 40) ∧ ∀ a ∈ closedBall (0 : ℂ) 2 \ ball 0 (2 / 5),
          ‖warp (m r) r a - a‖ ≤ 1 / 40 ∧ ‖fderiv ℝ (warp (m r) r) a - .id ℝ ℂ‖ ≤ 1 / 4 := by
  have h0 := (he.contDiffAt (ball_mem_nhds 0 hδ)).continuousAt
  have he1 : Tendsto e (𝓝 0) (𝓝 (t₀, 0, 0)) := he0 ▸ h0.fst.tendsto
  have hy : ContinuousAt y (t₀, 0, 0) := hxy.self_of_nhds.2.1.continuousAt
  have h1 : ∀ᶠ r in 𝓝 0, ‖V r - monomial 0‖ ≤ 1 / 7 :=
    (h0.snd.snd.fst.sub continuousAt_const).norm.eventually_le_const
      ((norm_sub_monomial_le hV hy1).trans_lt (by norm_num))
  have h2 : ∀ᶠ r in 𝓝 0, ‖(y (e r)).1 - monomial 1‖ ≤ 1 / 7 :=
    he1.eventually ((hy.fst.sub continuousAt_const).norm.eventually_le_const
      (hy1.trans_lt (by norm_num)))
  have h3 : ∀ᶠ r in 𝓝 0, ‖(e r).2.1‖ ≤ 1 / 40 :=
    h0.fst.snd.fst.norm.eventually_le_const (by simp [he0])
  have h4 : ∀ᶠ r in 𝓝 0, |m r| ≤ 1 / 40 :=
    h0.snd.fst.norm.eventually_le_const (by simp [hm0])
  have h5 : Tendsto (fun r => (m r, r)) (𝓝 0) (𝓝 0) := by
    have h := h0.snd.fst.tendsto.prodMk_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))
    rwa [hm0] at h
  obtain ⟨δ', hδ', h6⟩ := Metric.eventually_nhds_iff_ball.1 (((he1.eventually
    ((eventually_mem_set.2 hO).and hxy)).and (h1.and (h2.and (h3.and h4)))).and
      (h5.eventually eventually_norm_warp_sub_le))
  exact ⟨min δ' δ, lt_min hδ' hδ, min_le_right _ _, fun r hr =>
    ⟨(h6 r (ball_subset_ball (min_le_left _ _) hr)).1.1,
      (h6 r (ball_subset_ball (min_le_left _ _) hr)).1.2,
      (h6 r (ball_subset_ball (min_le_left _ _) hr)).2⟩⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ}

/-- **The smoothings of a node as maps of the old surface.**  Near the node the sheets are the neck
`a ↦ (a - r / a, ε k * (a + r / a), 0)`, and off the node they are the sheets of `w (e r)` with
their tails. -/
theorem exists_path [T2Space S] (hE : Module.finrank ℝ E = 6) {u : S → X} {κ : Fin n → ℂ → S}
    (h : HasSheets J' i t₀ u φ U Ω κ) (hu : ∀ p, HasComplexPlaneAt (J' t₀) u p) {ε : Fin n → ℂ}
    (hε : ∀ k, ‖ε k‖ = 1 ∧ (Ω = halfDisc 2 → (ε k).im = 0)) {O : Set (ℝ × Series × Series)}
    (hO : O ∈ 𝓝 (t₀, 0, 0)) {w : ℝ × Series × Series → S → X}
    (hw : ContMDiffOn (𝓘(ℝ, ℝ × Series × Series).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : (ℝ × Series × Series) × S => w q.1 q.2) (O ×ˢ univ)) (hw0 : w (t₀, 0, 0) = u)
    (hT : ∀ e ∈ O, IsTailed J' i φ U Ω κ ε e (w e))
    (hb : ∀ e ∈ O, ∀ p ∈ (𝓡∂ 2).boundary S, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a) → ∃ δ ψ,
      IsPatch (J' e.1) (w e) ((𝓡∂ 2).boundary S) 0 δ ψ ∧ ψ 0 = p ∧
        ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ ψ (halfBall 0 δ) ∧
          Function.Injective (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) ψ (halfBall 0 δ) 0))
    {x y : ℝ × Series × Series → Series × Series}
    (hxy : ∀ᶠ e in 𝓝 (t₀, 0, 0), ContDiffAt ℝ ∞ x e ∧ ContDiffAt ℝ ∞ y e ∧
      HasSheetSeries φ Ω κ ε e.1 (w e) (x e) (y e)) {δ : ℝ} (hδ : 0 < δ)
    {e : ℝ → ℝ × Series × Series} {m : ℝ → ℝ} {V B : ℝ → Series}
    (he : ContDiffOn ℝ ∞ (fun r => (e r, m r, V r, B r)) (ball 0 δ)) (he0 : e 0 = (t₀, 0, 0))
    (hm0 : m 0 = 0) (hV : mulInner (V 0) (monomial 1) = (y (t₀, 0, 0)).1)
    (hy1 : ‖(y (t₀, 0, 0)).1 - monomial 1‖ ≤ 1 / 8)
    (heq : ∀ r ∈ ball 0 δ, ∀ s : ℂ, 1 / 2 ≤ ‖s‖ → ‖s‖ ≤ 1 →
      ((y (e r)).1.inner s + (e r).2.1.outer s) ^ 2 =
        (V r).inner s ^ 2 * ((s - m r) ^ 2 + 4 * r) ∧
      (y (e r)).2.inner s + (e r).2.2.outer s =
        (B r).inner s * ((y (e r)).1.inner s + (e r).2.1.outer s)) :
    ∃ ρ > 0, ρ ^ 2 ≤ δ ∧ ρ < 1 / 2 ∧ ∃ path : ℝ → S → X, path 0 = u ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : ℝ × S => path q.1 q.2)
        {q | q.1 ∈ ball 0 (ρ ^ 2) ∧ ∀ k, ∀ a ∈ Ω, q.2 = κ k a → a ≠ 0 ∧ |q.1| < ρ * ‖a‖} ∧
      ∀ r ∈ ball 0 (ρ ^ 2),
        (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 3 / 4 → |r| ≤ ρ * ‖a‖ → ((e r).1, path r (κ k a)) ∈ U ∧
          ‖φ (e r).1 (path r (κ k a)) 0‖ < 1 ∧
          neckChart (m r) (x (e r)).1 (x (e r)).2 (V r) (B r) (φ (e r).1 (path r (κ k a))) =
            ![a - r / a, ε k * (a + r / a), 0]) ∧
        (∀ k, ∀ a ∈ Ω, 1 / 2 ≤ ‖a‖ → ‖a‖ ≤ 7 / 4 → ∃ b ∈ Ω, |r| < ρ * ‖b‖ ∧
          ((e r).1, path r (κ k b)) ∈ U ∧ φ (e r).1 (path r (κ k b)) =
            φ (e r).1 (w (e r) (κ k a)) + cutTail (ε k) (e r).2 a) ∧
        (∀ k, ∀ b ∈ Ω, 3 / 4 ≤ ‖b‖ → ‖b‖ ≤ 7 / 4 → ∃ a ∈ Ω, 1 / 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 7 / 4 ∧
          ((e r).1, path r (κ k b)) ∈ U ∧ φ (e r).1 (path r (κ k b)) =
            φ (e r).1 (w (e r) (κ k a)) + cutTail (ε k) (e r).2 a) ∧
        (∀ p, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a) → path r p = w (e r) p) ∧
        IsCurveOn (J' (e r).1) (range i) (path r)
          {p | ∀ k, ∀ a ∈ Ω, p = κ k a → |r| < ρ * ‖a‖} := by
  obtain ⟨O', hOO, hO', h0⟩ := _root_.mem_nhds_iff.1 hO
  obtain ⟨δ', hδ', hδδ, hs⟩ := exists_small (hO'.mem_nhds h0) hxy hδ he he0 hm0 hV hy1
  have hδ0 : ball (0 : ℝ) δ' ⊆ ball 0 δ := ball_subset_ball hδδ
  replace he := he.mono hδ0
  have hus : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u := hw0 ▸ (hT _ (hOO h0)).contMDiff
  -- the coordinates of the neck
  have hN : IsFlatChart (fun r => J' (e r).1) i (fun r p =>
      neckChart (m r) (x (e r)).1 (x (e r)).2 (V r) (B r) (φ (e r).1 p))
      {q | q.1 ∈ ball 0 δ' ∧ ((e q.1).1, q.2) ∈ U ∧ ‖φ (e q.1).1 q.2 0‖ < 1} := by
    have hx : ContDiffOn ℝ ∞ (fun r => x (e r)) (ball 0 δ') := fun r hr =>
      (hs r hr).1.2.1.comp_contDiffWithinAt r (he.fst r hr)
    exact h.isFlatChart.neckChart he.fst.fst
      (he.snd.fst.prodMk (hx.fst.prodMk (hx.snd.prodMk he.snd.snd)))
      (fun r hr => (hs r hr).2.1.1.trans (by norm_num)) (L := .refl ℂ _) fun z => Iff.rfl
  have hB : mulInner (B 0) (y (t₀, 0, 0)).1 = (y (t₀, 0, 0)).2 := by
    have h1 := (eq_of_inner_add_outer_eq fun s hs hs' =>
      (heq 0 (mem_ball_self hδ) s hs hs').2.trans (inner_mul_inner_add_outer hs hs' _ _ _)).1
    rw [he0, map_zero, add_zero] at h1
    exact h1.symm
  have hu0 (k : Fin n) (a : ℂ) (ha : a ∈ Ω) (ha1 : ‖a‖ ≤ 1) :
      neckChart (m 0) (x (e 0)).1 (x (e 0)).2 (V 0) (B 0) (φ (e 0).1 (u (κ k a))) =
        ![a, ε k * a, 0] := by
    have h1 := hxy.self_of_nhds.2.2.neckChart_eq
      ((hs 0 (mem_ball_self hδ')).2.1.1.trans (by norm_num)) hV hB k ha ha1
    rwa [hm0, he0, ← hw0]
  -- all values near those at the node
  have hin (k : Fin n) : ∀ᶠ q : ℝ × ℂ in 𝓝 (0, 0), ∀ a ∈ Ω ∩ {a | ‖a‖ ≤ 4 / 5}, ∃ p,
      (q.1 ∈ ball 0 δ' ∧ ((e q.1).1, p) ∈ U ∧ ‖φ (e q.1).1 p 0‖ < 1) ∧
        neckChart (m q.1) (x (e q.1)).1 (x (e q.1)).2 (V q.1) (B q.1) (φ (e q.1).1 p) =
          ![a - q.2, ε k * (a + q.2), 0] := by
    refine hN.eventually_forall_exists_eq hE univ_mem (h.isCompact_inter (by norm_num))
      (t := Prod.fst) (H := fun q a => ![a - q.2, ε k * (a + q.2), 0]) ?_ fun a ha =>
        ⟨u (κ k a), ⟨mem_ball_self hδ', ?_, ?_⟩, ?_⟩
    · refine (continuous_fst.fst.prodMk (continuous_pi fun j => ?_)).continuousOn
      fin_cases j
      · exact continuous_snd.sub continuous_fst.snd
      · exact continuous_const.mul (continuous_snd.add continuous_fst.snd)
      · exact continuous_const
    · simpa only [he0] using (h.mem k a ha.1).1
    · simpa only [he0, h.apply_zero k a ha.1] using lt_of_le_of_lt ha.2 (by norm_num)
    · simpa only [sub_zero, add_zero] using hu0 k a ha.1 (le_trans ha.2 (by norm_num))
  have hout (k : Fin n) : ∀ᶠ r in 𝓝 0, ∀ s ∈ Ω ∩ {a | ‖a‖ ≤ 9 / 5} ∩ {a | 7 / 10 ≤ ‖a‖}, ∃ p,
      ((e r).1, p) ∈ U ∧
        φ (e r).1 p = φ (e r).1 (w (e r) (κ k s)) + cutTail (ε k) (e r).2 s := by
    refine h.isFlatChart.eventually_forall_exists_eq hE (ball_mem_nhds 0 hδ')
      ((h.isCompact_inter (by norm_num)).inter_right (isClosed_le continuous_const continuous_norm))
      (t := fun r => (e r).1)
      (H := fun r s => φ (e r).1 (w (e r) (κ k s)) + cutTail (ε k) (e r).2 s) ?_ fun s hs =>
        ⟨u (κ k s), ?_, ?_⟩
    · refine (he.fst.fst.continuousOn.comp continuousOn_fst fun q hq => hq.1).prodMk
        ((h.contDiffOn_add_cutTail (hw.mono (prod_mono_left hOO)) (fun e he => hT e (hOO he))
          k).continuousOn.comp (f := fun q : ℝ × ℂ => (e q.1, q.2))
            ((he.fst.continuousOn.comp continuousOn_fst fun q hq => hq.1).prodMk continuousOn_snd)
              fun q hq => ⟨(hs q.1 hq.1).1.1, hq.2.1.1, ?_, ?_⟩)
      · exact lt_of_lt_of_le (by norm_num) hq.2.2
      · exact lt_of_le_of_lt hq.2.1.2 (by norm_num)
    · simpa only [he0] using (h.mem k s hs.1.1).1
    · rw [he0, hw0]
      exact (add_zero _).symm.trans (congrArg _ (cutTail_zero _ _).symm)
  obtain ⟨ρ₁, hρ₁, hin⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 hin)
  obtain ⟨ρ₂, hρ₂, hout⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 hout)
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ > 0, ρ ≤ min (1 / 40) (min δ' (min ρ₂ (ρ₁ / 2))) :=
    ⟨_, by positivity, le_rfl⟩
  simp only [le_min_iff] at hρ
  obtain ⟨hρ, hρδ, hρ2, hρ1⟩ := hρ
  have hρρ : ρ ^ 2 ≤ ρ := by nlinarith
  have hball (r : ℝ) (hr : r ∈ ball 0 (ρ ^ 2)) : r ∈ ball 0 δ' :=
    ball_subset_ball (hρρ.trans hρδ) hr
  have : Nonempty (S → X) := ⟨u⟩
  have key (r : ℝ) (hr : r ∈ ball 0 (ρ ^ 2)) := by
    obtain ⟨⟨h1, -, -, h2⟩, ⟨h3, h4, h5, h6⟩, h7⟩ := hs r (hball r hr)
    refine h.exists_values (hT _ (hOO h1)) h2 hρ0 hρ (mem_ball_zero_iff.1 hr) h7 h6 h3 h4 h5
      (heq r (hδ0 (hball r hr))) (fun k a ha ha' hra => ?_) fun k s hs h8 h9 =>
        hout r (ball_subset_ball (hρρ.trans hρ2) hr) k s ⟨⟨hs, h9⟩, h8⟩
    have h8 : ‖(r : ℂ) / a‖ ≤ ρ := by
      rw [norm_div, Complex.norm_real]
      exact div_le_of_le_mul₀ (norm_nonneg a) hρ0.le hra
    obtain ⟨p, hp1, hp2⟩ := hin (r, r / a) (by
      rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt ((mem_ball_zero_iff.1 hr).trans_le (by linarith)) (by linarith)) k a ⟨ha, ha'⟩
    exact ⟨p, hp1.2.1, hp1.2.2, hp2⟩
  choose! path hpath using key
  have h1 (r : ℝ) (hr : r ∈ ball 0 (ρ ^ 2)) (k : Fin n) (a : ℂ) (ha : a ∈ Ω) (ha' : ‖a‖ ≤ 4 / 5)
      (hra : |r| ≤ ρ * ‖a‖) : (r ∈ ball 0 δ' ∧ ((e r).1, path r (κ k a)) ∈ U ∧
        ‖φ (e r).1 (path r (κ k a)) 0‖ < 1) ∧
      neckChart (m r) (x (e r)).1 (x (e r)).2 (V r) (B r) (φ (e r).1 (path r (κ k a))) =
        ![a - r / a, ε k * (a + r / a), 0] :=
    have h := (hpath r hr).1 k a ha ha' hra
    ⟨⟨hball r hr, h.1, h.2.1⟩, h.2.2⟩
  have hsm := h.contMDiffOn_smoothing hus hE (hw.mono (prod_mono_left hOO))
    (fun e he => hT e (hOO he)) hρ0 hρ ((he.fst.prodMk he.snd.fst).mono hball)
    (fun r hr => (hs r (hball r hr)).1.1) (fun r hr => (hs r (hball r hr)).2.2) hN h1
    (fun r hr => (hpath r hr).2.1) fun r hr => (hpath r hr).2.2
  refine ⟨ρ, hρ0, (hρρ.trans hρδ).trans hδδ, by linarith, path, ?_, hsm, fun r hr =>
    ⟨fun k a ha ha' => (hpath r hr).1 k a ha (by linarith), fun k a ha ha1 ha2 => ?_,
      fun k b hb hb1 hb2 => ?_, (hpath r hr).2.2, ?_⟩⟩
  · funext p
    have hr : (0 : ℝ) ∈ ball 0 (ρ ^ 2) := mem_ball_self (by positivity)
    by_cases hp : ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a
    · rw [(hpath 0 hr).2.2 p hp, he0, hw0]
    push Not at hp
    obtain ⟨k, a, ha, ha1, rfl⟩ := hp
    have hua := (h.mem k a ha).1
    rcases le_total ‖a‖ (4 / 5) with ha2 | ha2
    · have h2 := h1 0 hr k a ha ha2 (by rw [abs_zero]; positivity)
      refine hN.injOn 0 h2.1 ⟨mem_ball_self hδ', ?_, ?_⟩ (h2.2.trans ?_)
      · rwa [he0]
      · rw [he0, h.apply_zero k a ha]
        linarith
      · exact Eq.trans (by simp) (hu0 k a ha (by linarith)).symm
    · have h2 := (hpath 0 hr).2.1 k a ha (by linarith) (by linarith)
        (by rw [hm0, warp_zero]; linarith)
      rw [hm0, warp_zero, he0, hw0] at h2
      exact h.isFlatChart.injOn t₀ h2.1 hua
        (h2.2.trans ((congrArg _ (cutTail_zero _ _)).trans (add_zero _)))
  · obtain ⟨b, hb, hb'⟩ := exists_warp_eq (hs r (hball r hr)).2.2 ha1 (by linarith)
    have h2 := norm_sub_norm_le b a
    have h3 := norm_sub_norm_le a b
    rw [norm_sub_rev] at h3
    have h4 := h.warp_bounds hρ0 hρ (mem_ball_zero_iff.1 hr) (hs r (hball r hr)).2.2 (a := b)
      (by linarith) (by linarith)
    have h5 := (hpath r hr).2.1 k b (h4.2.2.2.1 (hb' ▸ ha)) (by linarith) (by linarith)
      (by rwa [hb'])
    rw [hb'] at h4 h5
    exact ⟨b, h4.2.2.2.1 ha, (mem_ball_zero_iff.1 hr).trans_le (by nlinarith), h5⟩
  · have h4 := h.warp_bounds hρ0 hρ (mem_ball_zero_iff.1 hr) (hs r (hball r hr)).2.2 (a := b)
      (by linarith) (by linarith)
    have h5 : ‖warp (m r) r b‖ ≤ 7 / 4 := by
      rcases le_total 1 ‖b‖ with h5 | h5
      · rwa [warp_of_one_le h5]
      · linarith
    exact ⟨_, h4.2.2.2.2 hb, by linarith, h5,
      (hpath r hr).2.1 k b hb (by linarith) (by linarith) (by linarith)⟩
  · obtain ⟨⟨h2, -⟩, -, h3⟩ := hs r (hball r hr)
    refine h.isCurveOn hus hu (fun k => ⟨norm_ne_zero_iff.1 (by simp [(hε k).1]), (hε k).2⟩)
      (hT _ (hOO h2)) (hb _ (hOO h2)) hρ0 hρ (mem_ball_zero_iff.1 hr) h3 hN rfl
      (hsm.comp (f := fun p => (r, p)) (contMDiff_const.prodMk contMDiff_id).contMDiffOn
        fun p hp => ⟨hr, fun k a ha hpa => ⟨?_, hp k a ha hpa⟩⟩) (h1 r hr) (hpath r hr).2.1
          (hpath r hr).2.2
    rintro rfl
    have h4 := hp k 0 ha hpa
    rw [norm_zero, mul_zero] at h4
    exact (abs_nonneg r).not_gt h4

end BareCurves
