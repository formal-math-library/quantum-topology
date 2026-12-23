/-
Lemmas only: the values of smoothings of a node.
-/
import Canon.Lemmas.BareCurves.Node.SheetCurves

/-!
# The values of the smoothings of a node

Near a node a smoothing is given in the coordinates of its neck, and further away by the sheets of a
surface with tails.  In between both descriptions agree.

## Main results

* `BareCurves.IsFlatChart.eventually_forall_exists_eq`: points with given flat coordinates.
* `BareCurves.HasSheets.exists_values`: the two descriptions belong to one map.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

open Series

/-- At the node the sheets are lines in the coordinates of the neck. -/
theorem HasSheetSeries.neckChart_eq {X S : Type} {φ : ℝ → X → Fin 3 → ℂ} {n : ℕ} {Ω : Set ℂ}
    {κ : Fin n → ℂ → S} {ε : Fin n → ℂ} {t : ℝ} {w : S → X} {x y : Series × Series}
    (h : HasSheetSeries φ Ω κ ε t w x y) {V B : Series} (hV : ‖V - monomial 0‖ ≤ 1 / 2)
    (h1 : mulInner V (monomial 1) = y.1) (h2 : mulInner B y.1 = y.2) (k : Fin n) {a : ℂ}
    (ha : a ∈ Ω) (ha1 : ‖a‖ ≤ 1) :
    neckChart 0 x.1 x.2 V B (φ t (w (κ k a))) = ![a, ε k * a, 0] := by
  have h3 : y.1.inner a = V.inner a * a := by
    rw [← h1, inner_mulInner ha1, inner_eq_sum ha1 (monomial 1), sum_monomial, pow_one]
  have h4 : V.inner a ≠ 0 := inner_ne_zero hV ha1
  rw [h k a ha ha1, ← h2, inner_mulInner ha1, h3]
  ext j
  fin_cases j
  · simp [neckChart]
  · simp [neckChart, mul_left_comm (ε k), mul_div_cancel_left₀ _ h4]
  · simp [neckChart]
    ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ} {u : S → X} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → S}

/-- Near points of a flat chart there are points with any near coordinates. -/
theorem IsFlatChart.eventually_forall_exists_eq [IsManifold 𝓘(ℝ, E) ∞ X] (h : IsFlatChart J' i φ U)
    (hE : Module.finrank ℝ E = 6) {P T : Type*} [TopologicalSpace P] [TopologicalSpace T] {p₀ : P}
    {N : Set P} (hN : N ∈ 𝓝 p₀) {K : Set T} (hK : IsCompact K) {t : P → ℝ}
    {H : P → T → Fin 3 → ℂ} (hc : ContinuousOn (fun q : P × T => (t q.1, H q.1 q.2)) (N ×ˢ K))
    (h0 : ∀ a ∈ K, ∃ x, (t p₀, x) ∈ U ∧ φ (t p₀) x = H p₀ a) :
    ∀ᶠ p in 𝓝 p₀, ∀ a ∈ K, ∃ x, (t p, x) ∈ U ∧ φ (t p) x = H p a := by
  obtain rfl | ⟨a₀, ha₀⟩ := K.eq_empty_or_nonempty
  · exact .of_forall fun p a ha => ha.elim
  have : Nonempty X := ⟨(h0 a₀ ha₀).choose⟩
  obtain ⟨Z, ψ, hZ, -, h1, h2⟩ := h.exists_inverse hE
  have h3 := hK.eventually_forall_of_forall_eventually (x₀ := p₀)
    (P := fun p a => a ∈ K → (t p, H p a) ∈ Z) fun a ha => by
      obtain ⟨x, hx, hx'⟩ := h0 a ha
      have hZa : (t p₀, H p₀ a) ∈ Z := hx' ▸ (h2 _ hx).1
      have h4 := (hc (p₀, a) ⟨mem_of_mem_nhds hN, ha⟩).eventually_mem (hZ.mem_nhds hZa)
      filter_upwards [eventually_nhdsWithin_iff.1 h4, continuous_fst.continuousAt.eventually_mem hN]
        with q hq hq' hqK using hq ⟨hq', hqK⟩
  exact h3.mono fun p hp a ha => ⟨_, h1 _ (hp a ha ha)⟩

/-- **The values of a smoothing**: if there are points with the right coordinates, then they belong
to one map. -/
theorem HasSheets.exists_values (h : HasSheets J' i t₀ u φ U Ω κ) {ε : Fin n → ℂ}
    {e : ℝ × Series × Series} {w : S → X} (hT : IsTailed J' i φ U Ω κ ε e w) {x y : Series × Series}
    (hs : HasSheetSeries φ Ω κ ε e.1 w x y) {m r ρ : ℝ} {V B : Series} (hρ0 : 0 < ρ)
    (hρ : ρ ≤ 1 / 40) (hr : |r| < ρ ^ 2) (hσ : ∀ a ∈ closedBall (0 : ℂ) 2 \ ball 0 (2 / 5),
      ‖warp m r a - a‖ ≤ 1 / 40 ∧ ‖fderiv ℝ (warp m r) a - .id ℝ ℂ‖ ≤ 1 / 4)
    (hm : |m| ≤ 1 / 40) (hV : ‖V - monomial 0‖ ≤ 1 / 7) (hy : ‖y.1 - monomial 1‖ ≤ 1 / 7)
    (he : ‖e.2.1‖ ≤ 1 / 40) (heq : ∀ s : ℂ, 1 / 2 ≤ ‖s‖ → ‖s‖ ≤ 1 →
      (y.1.inner s + e.2.1.outer s) ^ 2 = V.inner s ^ 2 * ((s - m) ^ 2 + 4 * r) ∧
      y.2.inner s + e.2.2.outer s = B.inner s * (y.1.inner s + e.2.1.outer s))
    (h1 : ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 4 / 5 → |r| ≤ ρ * ‖a‖ → ∃ p, (e.1, p) ∈ U ∧ ‖φ e.1 p 0‖ < 1 ∧
      neckChart m x.1 x.2 V B (φ e.1 p) = ![a - r / a, ε k * (a + r / a), 0])
    (h2 : ∀ k, ∀ s ∈ Ω, 7 / 10 ≤ ‖s‖ → ‖s‖ ≤ 9 / 5 → ∃ p, (e.1, p) ∈ U ∧
      φ e.1 p = φ e.1 (w (κ k s)) + cutTail (ε k) e.2 s) :
    ∃ f : S → X,
      (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 4 / 5 → |r| ≤ ρ * ‖a‖ → (e.1, f (κ k a)) ∈ U ∧
        ‖φ e.1 (f (κ k a)) 0‖ < 1 ∧
        neckChart m x.1 x.2 V B (φ e.1 (f (κ k a))) = ![a - r / a, ε k * (a + r / a), 0]) ∧
      (∀ k, ∀ a ∈ Ω, 2 / 5 ≤ ‖a‖ → ‖a‖ ≤ 9 / 5 → 1 / 2 ≤ ‖warp m r a‖ →
        (e.1, f (κ k a)) ∈ U ∧ φ e.1 (f (κ k a)) =
          φ e.1 (w (κ k (warp m r a))) + cutTail (ε k) e.2 (warp m r a)) ∧
      ∀ p, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a) → f p = w p := by
  -- the value at one point
  let G (k : Fin n) (a : ℂ) (p : X) : Prop :=
    (‖a‖ ≤ 4 / 5 → (e.1, p) ∈ U ∧ ‖φ e.1 p 0‖ < 1 ∧
      neckChart m x.1 x.2 V B (φ e.1 p) = ![a - r / a, ε k * (a + r / a), 0]) ∧
    (2 / 5 ≤ ‖a‖ → 1 / 2 ≤ ‖warp m r a‖ → (e.1, p) ∈ U ∧ φ e.1 p =
      φ e.1 (w (κ k (warp m r a))) + cutTail (ε k) e.2 (warp m r a)) ∧
    (7 / 4 < ‖a‖ → p = w (κ k a))
  have hG (k : Fin n) (a : ℂ) (ha : a ∈ Ω) (ha' : ‖a‖ ≤ 9 / 5) (hra : |r| ≤ ρ * ‖a‖) :
      ∃ p, G k a p := by
    rcases le_or_gt ‖a‖ (4 / 5) with h3 | h3
    · obtain ⟨p, hp1, hp2, hp3⟩ := h1 k a ha h3 hra
      refine ⟨p, fun _ => ⟨hp1, hp2, hp3⟩, fun h4 h5 => ⟨hp1, ?_⟩, fun h4 => by linarith⟩
      have h6 := h.warp_bounds hρ0 hρ hr hσ h4 ha'
      have ha0 : 0 < ‖a‖ := by linarith
      have h7 : ‖warp m r a‖ ≤ 1 := by linarith
      have h8 : ‖(r : ℂ) / a‖ ≤ 1 / 40 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ ha0]
        exact hra.trans (by gcongr)
      have hV' : ‖V - monomial 0‖ ≤ 1 / 2 := hV.trans (by norm_num)
      have h9 := hs.add_cutTail k (h6.2.2.2.2 ha) h7 e.2
      refine eq_of_neckChart_eq (inner_ne_zero hV' hp2.le) (inner_ne_zero hV' (by rwa [h9]))
        (hp3.trans ?_)
      rw [h9]
      exact (neckChart_eq_of_sq_eq (norm_pos_iff.1 ha0) (warp_of_norm_le h3) h5 h7 hm h8 hV hy he
        (heq _ h5 h7).1 (heq _ h5 h7).2).symm
    · have h4 := h.warp_bounds hρ0 hρ hr hσ (a := a) (by linarith) ha'
      have h5 : ‖warp m r a‖ ≤ 9 / 5 := by
        rcases le_total 1 ‖a‖ with h5 | h5
        · rwa [warp_of_one_le h5]
        · linarith
      obtain ⟨p, hp1, hp2⟩ := h2 k _ (h4.2.2.2.2 ha) (by linarith) h5
      refine ⟨p, fun h6 => absurd h6 h3.not_ge, fun _ _ => ⟨hp1, hp2⟩, fun h6 =>
        h.isFlatChart.injOn e.1 hp1 (hT.mem k a ha (by linarith)) (hp2.trans ?_)⟩
      rw [warp_of_one_le (by linarith), cutTail_eq_zero _ _ (by nlinarith), add_zero]
  have key (z : S) : ∃ p, (∀ k, ∀ a ∈ Ω, z = κ k a → ‖a‖ ≤ 9 / 5 → |r| ≤ ρ * ‖a‖ → G k a p) ∧
      ((∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 9 / 5 → z ≠ κ k a) → p = w z) := by
    by_cases hz : ∃ k, ∃ a ∈ Ω, z = κ k a ∧ ‖a‖ ≤ 9 / 5 ∧ |r| ≤ ρ * ‖a‖
    · obtain ⟨k, a, ha, rfl, ha', hra⟩ := hz
      obtain ⟨p, hp⟩ := hG k a ha ha' hra
      refine ⟨p, fun l b hb he _ _ => ?_, fun h0 => absurd rfl (h0 k a ha ha')⟩
      obtain ⟨rfl, rfl⟩ := h.eq_and_eq ha hb he
      exact hp
    · exact ⟨w z, fun k a ha h3 h4 h5 => absurd ⟨k, a, ha, h3, h4, h5⟩ hz, fun _ => rfl⟩
  choose f hf using key
  have h3 {a : ℂ} (ha : 2 / 5 ≤ ‖a‖) : |r| ≤ ρ * ‖a‖ := hr.le.trans (by nlinarith)
  refine ⟨f, fun k a ha ha' hra => ((hf _).1 k a ha rfl (by linarith) hra).1 ha',
    fun k a ha ha1 ha2 => ((hf _).1 k a ha rfl ha2 (h3 ha1)).2.1 ha1, fun p hp => ?_⟩
  by_cases hp' : ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 9 / 5 → p ≠ κ k a
  · exact (hf p).2 hp'
  · push Not at hp'
    obtain ⟨k, a, ha, ha', rfl⟩ := hp'
    have h4 := not_le.1 fun h5 => hp k a ha h5 rfl
    exact ((hf _).1 k a ha rfl ha' (h3 (by linarith))).2.2 h4

end BareCurves
