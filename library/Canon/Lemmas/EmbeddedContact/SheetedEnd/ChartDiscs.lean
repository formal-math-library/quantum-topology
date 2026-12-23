/-
Discs in the planes of a fibred chart.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Clamp
import Canon.Lemmas.EmbeddedContact.Nearby.Sequence
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartMap

/-!
# Discs in fibred charts

Discs in the planes across the cylinder over a closed orbit have the same intersections with a curve
for all charts of a sequence that tends to one, if their boundaries stay off the curve.

## Main definition

* `EmbeddedContact.Ends.chartBox t₀`: a part of a chart on which it is injective.

## Main results

* `EmbeddedContact.Ends.IsFibredChart.contMDiffAt_invFunOn`: the inverse of a chart.
* `EmbeddedContact.Ends.TendstoChart.eventually_count_eq`: intersections with discs.
-/

open Filter Function Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

/-- The part of the coordinates of width one about the point `t₀` of the orbit. -/
def chartBox (t₀ : ℝ) : Set (ℝ × ℝ × ℂ) := {p | |p.2.1 - t₀| < 1 / 2 ∧ ‖p.2.2‖ < 1}

theorem isOpen_chartBox (t₀ : ℝ) : IsOpen (chartBox t₀) :=
  (isOpen_lt (f := fun p : ℝ × ℝ × ℂ => |p.2.1 - t₀|) (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun p : ℝ × ℝ × ℂ => ‖p.2.2‖) (by fun_prop) continuous_const)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {σ : ℤˣ} {C : Set M}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}

theorem IsFibredChart.injOn_chartBox (h : IsFibredChart α X σ C K Φ) (t₀ : ℝ) :
    InjOn Φ (chartBox t₀) := by
  intro p hp q hq hpq
  obtain ⟨k, rfl⟩ := h.exists_eq_add p q hp.2 hq.2 hpq
  have h1 := hp.1
  have h2 : |p.2.1 + k - t₀| < 1 / 2 := hq.1
  rw [abs_lt] at h1 h2
  have h3 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
  have h4 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
  obtain rfl : k = 0 := by
    have := Int.cast_lt.1 h3
    have := Int.cast_lt.1 h4
    omega
  simp

/-- **The inverse of a fibred chart** is smooth. -/
theorem IsFibredChart.contMDiffAt_invFunOn (h : IsFibredChart α X σ C K Φ) {t₀ : ℝ} {x : ℝ × M}
    (hx : x ∈ Φ '' chartBox t₀) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℝ × ℂ) ∞ (invFunOn Φ (chartBox t₀)) x := by
  obtain ⟨p, hp, rfl⟩ := hx
  have hl := h.isLocalDiffeomorphAt hp.2
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℝ × ℂ) ∞ hl.localInverse (Φ p) :=
    hl.localInverse_contMDiffOn.contMDiffAt
      (hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source)
  refine h1.congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ q in 𝓝 p, hl.localInverse (Φ q) = q := by
    filter_upwards [hl.localInverse.open_target.mem_nhds hl.localInverse_mem_target] with q hq
    exact hl.localInverse_left_inv hq
  rw [EventuallyEq, ← h.map_nhds_eq hp.2, eventually_map]
  filter_upwards [h2, (isOpen_chartBox t₀).mem_nhds hp] with q hq hqW
  rw [hq, (h.injOn_chartBox t₀).leftInvOn_invFunOn hqW]

variable {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {θ : ℝ} {U : Set M}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {K' : ℕ → ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
  {Φ' : ℕ → ℝ × ℝ × ℂ → ℝ × M} {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ} {x₀ : ℝ × ℝ}

/-- What holds near each point of a compact set holds on the set. -/
theorem eventually_forall_of_isCompact {A B : Type*} [TopologicalSpace B] {l : Filter A}
    {S : Set B} (hS : IsCompact S) {P : A × B → Prop} (h : ∀ y ∈ S, ∀ᶠ p in l ×ˢ 𝓝 y, P p) :
    ∀ᶠ x in l, ∀ y ∈ S, P (x, y) :=
  eventually_prod_principal_iff.1 <| Eventually.filter_mono (prod_mono le_rfl principal_le_nhdsSet)
    (hS.mem_prod_nhdsSet_of_forall h)

/-- **Discs in nearby charts** whose boundaries stay off the curves have the same intersections with
them. -/
theorem TendstoChart.eventually_count_eq (h : TendstoChart α J σ C θ U K Φ α' X' K' Φ')
    (hc : ∀ n, IsDiscCount (Z n) (c n)) {w : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hw : ‖w‖ + ρ < 1)
    (h0 : ∀ z : ℂ, ‖z‖ = 1 →
      ∀ᶠ q : ℕ × ℝ × ℝ × ℂ in atTop ×ˢ 𝓝 (x₀.1, x₀.2, w + ρ * z), Φ q.2 ∉ Z q.1) :
    ∀ᶠ q : ℕ × ℝ × ℝ in atTop ×ˢ 𝓝 x₀, c q.1 (fun z => Φ' q.1 (q.2.1, q.2.2, w + ρ * z)) =
      c q.1 fun z => Φ (x₀.1, x₀.2, w + ρ * z) := by
  obtain ⟨η, hη, hη1⟩ : ∃ η > 1, ‖w‖ + ρ * η < 1 := by
    have h1 : Tendsto (fun η : ℝ => ‖w‖ + ρ * η) (𝓝[>] 1) (𝓝 (‖w‖ + ρ * 1)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 1).mono_left
        nhdsWithin_le_nhds
    rw [mul_one] at h1
    exact ((h1.eventually_lt_const hw).and self_mem_nhdsWithin).exists.imp fun η h => ⟨h.2, h.1⟩
  let B := chartBox x₀.2
  let Ψ := invFunOn Φ B
  let p₀ (z : ℂ) : ℝ × ℝ × ℂ := (x₀.1, x₀.2, w + ρ * z)
  have hp₀ : ContDiff ℝ ∞ p₀ := by fun_prop
  have hz1 {z : ℂ} (hz : ‖z‖ ≤ η) : ‖w + ρ * z‖ < 1 := by
    refine (norm_add_le _ _).trans_lt (lt_of_le_of_lt ?_ hη1)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ]
    gcongr
  have hzB {z : ℂ} (hz : ‖z‖ ≤ η) : p₀ z ∈ B := ⟨by simp [p₀], hz1 hz⟩
  -- the discs of the charts of the sequence tend to that of the limit
  have h1 {z : ℂ} (hz : ‖z‖ ≤ η) : Tendsto (fun q : (ℕ × ℝ × ℝ) × ℂ =>
      Φ' q.1.1 (q.1.2.1, q.1.2.2, w + ρ * q.2)) ((atTop ×ˢ 𝓝 x₀) ×ˢ 𝓝 z) (𝓝 (Φ (p₀ z))) := by
    have h2 : Tendsto (fun q : (ℕ × ℝ × ℝ) × ℂ => (q.1.2, q.2)) ((atTop ×ˢ 𝓝 x₀) ×ˢ 𝓝 z)
        (𝓝 (x₀, z)) := (tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd
    have h3 : Continuous fun q : (ℝ × ℝ) × ℂ => (q.1.1, q.1.2, w + ρ * q.2) := by fun_prop
    exact (h.tendsto _ (hz1 hz)).comp
      ((tendsto_fst.comp tendsto_fst).prodMk ((h3.tendsto _).comp h2))
  have h2 : ∀ᶠ q : ℕ × ℝ × ℝ in atTop ×ˢ 𝓝 x₀, ∀ z ∈ closedBall (0 : ℂ) η,
      Φ' q.1 (q.2.1, q.2.2, w + ρ * z) ∈ Φ '' B := by
    refine eventually_forall_of_isCompact (isCompact_closedBall (0 : ℂ) η)
      (P := fun p : (ℕ × ℝ × ℝ) × ℂ => Φ' p.1.1 (p.1.2.1, p.1.2.2, w + ρ * p.2) ∈ Φ '' B)
      fun z hz => ?_
    have hz' := mem_closedBall_zero_iff.1 hz
    refine (h1 hz').eventually_mem ?_
    rw [← h.map_nhds_eq (p := p₀ z) (hz1 hz')]
    exact image_mem_map ((isOpen_chartBox _).mem_nhds (hzB hz'))
  -- the boundaries stay off the curves
  have h3 : ∀ᶠ q : ℕ × ℝ × ℝ in atTop ×ˢ 𝓝 x₀, ∀ y ∈ sphere (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1,
      Φ ((1 - y.2) • Ψ (Φ' q.1 (q.2.1, q.2.2, w + ρ * y.1)) + y.2 • p₀ y.1) ∉ Z q.1 := by
    refine eventually_forall_of_isCompact ((isCompact_sphere _ _).prod isCompact_Icc)
      (P := fun p : (ℕ × ℝ × ℝ) × ℂ × ℝ => Φ ((1 - p.2.2) •
        Ψ (Φ' p.1.1 (p.1.2.1, p.1.2.2, w + ρ * p.2.1)) + p.2.2 • p₀ p.2.1) ∉ Z p.1.1) ?_
    rintro ⟨z, t⟩ ⟨hz, -⟩
    have hz' : ‖z‖ = 1 := by simpa using hz
    have hzη : ‖z‖ ≤ η := hz'.trans_le hη.le
    have h4 : Tendsto
        (fun p : (ℕ × ℝ × ℝ) × ℂ × ℝ => Ψ (Φ' p.1.1 (p.1.2.1, p.1.2.2, w + ρ * p.2.1)))
        ((atTop ×ˢ 𝓝 x₀) ×ˢ 𝓝 (z, t)) (𝓝 (p₀ z)) := by
      have h5 := (h.contMDiffAt_invFunOn (mem_image_of_mem Φ (hzB hzη))).continuousAt.tendsto
      rw [(h.injOn_chartBox x₀.2).leftInvOn_invFunOn (hzB hzη)] at h5
      exact h5.comp ((h1 hzη).comp
        (tendsto_fst.prodMk ((continuous_fst.tendsto (z, t)).comp tendsto_snd)))
    have h5 : Tendsto (fun p : (ℕ × ℝ × ℝ) × ℂ × ℝ => p₀ p.2.1) ((atTop ×ˢ 𝓝 x₀) ×ˢ 𝓝 (z, t))
        (𝓝 (p₀ z)) := ((hp₀.continuous.comp continuous_fst).tendsto (z, t)).comp tendsto_snd
    have h6 : Tendsto (fun p : (ℕ × ℝ × ℝ) × ℂ × ℝ => p.2.2) ((atTop ×ˢ 𝓝 x₀) ×ˢ 𝓝 (z, t)) (𝓝 t) :=
      (continuous_snd.tendsto (z, t)).comp tendsto_snd
    have h7 := ((h6.const_sub 1).smul h4).add (h6.smul h5)
    rw [← add_smul, sub_add_cancel, one_smul] at h7
    exact ((tendsto_fst.comp tendsto_fst).prodMk h7).eventually (h0 z hz')
  -- the motion
  obtain ⟨_, _, hχ⟩ := FloerAnalysis.exists_ball_clamp ℂ
  obtain ⟨χ, hχ, hχ1, hχ2, -⟩ := hχ zero_le_one hη
  filter_upwards [h2, h3] with q h2 h3
  have h4 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ × ℂ) ∞
      fun z => Ψ (Φ' q.1 (q.2.1, q.2.2, w + ρ * χ z)) := fun z =>
    (h.contMDiffAt_invFunOn (h2 (χ z) (mem_closedBall_zero_iff.2 (hχ2 z).le))).comp z
      ((h.forall_isFibredChart q.1).contMDiff.comp
        (by fun_prop : ContDiff ℝ ∞ fun z => (q.2.1, q.2.2, w + ρ * χ z)).contMDiff z)
  let G (p : ℝ × ℂ) : ℝ × ℝ × ℂ :=
    (1 - p.1) • Ψ (Φ' q.1 (q.2.1, q.2.2, w + ρ * χ p.2)) + p.1 • p₀ (χ p.2)
  have hG : ContDiff ℝ ∞ G :=
    ((contDiff_const.sub contDiff_fst).smul (h4.contDiff.comp contDiff_snd)).add
      (contDiff_fst.smul (hp₀.comp (hχ.comp contDiff_snd)))
  have h5 := (hc q.1).eq_of_homotopy (fun p => Φ (G p)) (h.contMDiff.comp hG.contMDiff)
    fun t ht z hz => by
      have h6 := h3 (z, t) ⟨by simpa using hz, ht⟩
      simpa only [G, hχ1 z hz.le] using h6
  refine Eq.trans ((hc q.1).eq_of_eqOn _ _ fun z hz => ?_) (h5.trans
    ((hc q.1).eq_of_eqOn _ _ fun z hz => ?_))
  · have hz' := mem_closedBall_zero_iff.1 hz
    have h6 := h2 z (mem_closedBall_zero_iff.2 (hz'.trans hη.le))
    simp only [G, hχ1 z hz', sub_zero, one_smul, zero_smul, add_zero]
    exact (invFunOn_eq h6).symm
  · simp only [G, p₀, hχ1 z (mem_closedBall_zero_iff.1 hz), sub_self, one_smul, zero_smul, zero_add]

end EmbeddedContact.Ends
