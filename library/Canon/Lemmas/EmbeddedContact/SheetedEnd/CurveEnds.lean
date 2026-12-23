/-
The ends of a curve with multiplicities near one closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Discs
import Canon.Lemmas.EmbeddedContact.SheetedEnd.FromCurve
import Canon.Lemmas.EmbeddedContact.SheetedEnd.HalfCylinderEnd
import Canon.Lemmas.EmbeddedContact.SheetedEnd.HalfCylinders

/-!
# The ends of a curve near one closed orbit

A curve with multiplicities that tends to a nondegenerate closed orbit consists of finitely many
disjoint half-cylinders. Their degrees, with multiplicities, add up to the number of intersections
with a fibre.

## Main results

* `EmbeddedContact.Ends.IsFibredChart.exists_halfCylinders`: the half-cylinders in a fibred chart.
* `EmbeddedContact.IsWeightedCurve.exists_ends`: they are ends at covers of the orbit.
* `EmbeddedContact.TendstoCurve.exists_ends`: the ends of a limit of curves with a bounded number of
  intersections.
-/

open Complex Filter Topology Function Metric Set Manifold3 FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {m : ℝ × M → ℕ} {C : Set M} {σ : ℤˣ}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}

namespace Ends

theorem IsFibredChart.map_add_nat (hΦ : IsFibredChart α X σ C K Φ) (s t : ℝ) (z : ℂ) (k : ℕ) :
    Φ (s, t + k, z) = Φ (s, t, z) := by
  simpa using hΦ.map_add_int (s, t, z) k

/-- A sum over a set as the sum over the points where the function is not zero. -/
theorem finsum_mem_eq_sum {n : ℕ} {z : Fin n → ℂ} (hz : Injective z) {U : Set ℂ} {f : ℂ → ℕ}
    (h : {v | v ∈ U ∧ f v ≠ 0} = range z) : ∑ᶠ v ∈ U, f v = ∑ i, f (z i) := by
  rw [← finsum_mem_inter_support, show U ∩ support f = range z from h, finsum_mem_range hz,
    finsum_eq_sum_of_fintype]

theorem exp_mem_closedBall {s t : ℝ} (hs : 1 ≤ s) :
    Complex.exp (-(2 * Real.pi * (s + t * I))) ∈ closedBall (0 : ℂ) (1 / 2) \ {0} := by
  refine ⟨mem_closedBall_zero_iff.2 ?_, Complex.exp_ne_zero _⟩
  have h1 : Real.log 2 ≤ 2 * Real.pi * s := by
    nlinarith [Real.log_le_sub_one_of_pos two_pos, Real.two_le_pi]
  rw [Complex.norm_exp, one_div, ← Real.exp_log two_pos, ← Real.exp_neg, Real.exp_le_exp]
  simpa using h1

section Sheets

variable (hΦ : IsFibredChart α X σ C K Φ) {s₀ : ℝ} {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ}
  {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ} (h : IsSheeted K s₀ y y') (hn : IsNondegenerateTube n K)
  (hy : ∀ x : ℝ × ℝ, s₀ < x.1 → {z | ‖z‖ < 1 ∧ m (Φ (x.1, x.2, z)) ≠ 0} = range (y x))
  (hl : ∀ (x : ℝ × ℝ) (i : Fin n), s₀ < x.1 → Injective (y x) → ∀ᶠ p in 𝓝 (x.1, x.2, y x i),
    m (Φ p) ≠ 0 → m (Φ p) = m (Φ (x.1, x.2, y x i)))

include hΦ h hn hy hl

/-- **The half-cylinders of a curve near one closed orbit**, in the coordinates of a chart. -/
theorem IsFibredChart.exists_halfCylinders :
    ∃ (l : ℕ) (d k : Fin l → ℕ) (u : Fin l → ℝ × ℝ → ℝ × ℝ × ℂ) (S : ℝ),
      (∀ c, 0 < d c ∧ 0 < k c ∧ IsHalfCylinder (pulledBack (d c) K) S (u c) ∧
        Tendsto (fun z => (u c z).1) (comap Prod.fst atTop) atTop ∧
        ∀ z : ℝ × ℝ, S < z.1 → ‖(u c z).2.2‖ < 1 ∧ m (Φ (stretch (d c) (u c z))) = k c) ∧
      (∀ (c c' : Fin l) (z z' : ℝ × ℝ), S < z.1 → S < z'.1 →
        Φ (stretch (d c) (u c z)) = Φ (stretch (d c') (u c' z')) →
          c = c' ∧ ∃ k' : ℤ, z = z' + (0, (k' : ℝ))) ∧
      (∀ S', ∀ᶠ s in atTop, ∀ t v, ‖v‖ < 1 → m (Φ (s, t, v)) ≠ 0 → ∃ c, ∃ z : ℝ × ℝ, S' < z.1 ∧
        Φ (stretch (d c) (u c z)) = Φ (s, t, v)) ∧
      ∀ᶠ s in atTop, ∑ᶠ z ∈ ball (0 : ℂ) 1, m (Φ (s, 0, z)) = ∑ j, k j * d j := by
  obtain ⟨l, d, u, S, hu, hinj, hcov⟩ := h.exists_halfCylinders hΦ.toIsFibredTube hn
  have h1 (c : Fin l) (z : ℝ × ℝ) (hz : S < z.1) :
      ‖(u c z).2.2‖ < 1 ∧ m (Φ (stretch (d c) (u c z))) ≠ 0 := by
    obtain ⟨h2, -, h3⟩ := (hu c).2.2.2 z hz
    rw [← hy _ h2] at h3
    exact h3
  have hU : IsOpen {z : ℝ × ℝ | S < z.1} := isOpen_lt continuous_const continuous_fst
  have hk (c : Fin l) (z : ℝ × ℝ) (hz : S < z.1) : m (Φ (stretch (d c) (u c z))) =
      m (Φ (stretch (d c) (u c (S + 1, 0)))) := by
    refine (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear S).isPreconnected.constant
      (f := fun z => m (Φ (stretch (d c) (u c z)))) (fun z hz => ?_) hz (lt_add_one S)
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨h2, h3, i, h4⟩ := (hu c).2.2.2 z hz
    have h5 := hl _ i h2 h3
    rw [h4] at h5
    have h6 : ContinuousAt (fun z => stretch (d c) (u c z)) z :=
      (stretch (d c : ℝ)).continuous.continuousAt.comp
        ((hu c).2.1.contDiffOn.continuousOn.continuousAt (hU.mem_nhds hz))
    rw [ContinuousAt, nhds_discrete ℕ, tendsto_pure]
    filter_upwards [h6.eventually h5, hU.mem_nhds hz] with z' h7 hz'
    exact h7 (h1 c z' hz').2
  refine ⟨l, d, fun c => m (Φ (stretch (d c) (u c (S + 1, 0)))), u, S, fun c => ⟨(hu c).1,
    Nat.pos_of_ne_zero (h1 c _ (lt_add_one S)).2, (hu c).2.1, (hu c).2.2.1,
      fun z hz => ⟨(h1 c z hz).1, hk c z hz⟩⟩,
    fun c c' z z' hz hz' e => ?_, fun S' => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hΦ.exists_eq_add (stretch (d c') (u c' z')) (stretch (d c) (u c z))
      (h1 c' z' hz').1 (h1 c z hz).1 e.symm
    exact hinj c c' z z' k hz hz' hk
  · obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (eventually_comap.1 (hcov S'))
    filter_upwards [eventually_ge_atTop s₁, eventually_gt_atTop s₀] with s h2 h3 t v hv hm
    obtain ⟨-, e, he⟩ := hs₁ s h2 (s, t) rfl
    have h4 : v ∈ {z | ‖z‖ < 1 ∧ m (Φ (s, t, z)) ≠ 0} := ⟨hv, hm⟩
    rw [hy (s, t) h3] at h4
    obtain ⟨i, rfl⟩ := h4
    obtain ⟨z, hz, h5⟩ := he (e.symm i)
    refine ⟨(e.symm i).1, z, hz, ?_⟩
    rw [h5, hΦ.map_add_nat, e.apply_symm_apply]
  · obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (eventually_comap.1 (hcov S))
    filter_upwards [eventually_ge_atTop s₁, eventually_gt_atTop s₀] with s h3 h4
    obtain ⟨hi, e, he⟩ := hs₁ s h3 (s, 0) rfl
    rw [finsum_mem_eq_sum hi (by simpa using hy (s, 0) h4),
      ← e.sum_comp fun i => m (Φ (s, 0, y (s, 0) i)), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h8 (k : Fin (d c)) : m (Φ (s, 0, y (s, 0) (e ⟨c, k⟩))) =
        m (Φ (stretch (d c) (u c (S + 1, 0)))) := by
      obtain ⟨z, hz, h8⟩ := he ⟨c, k⟩
      rw [← hk c z hz, h8, hΦ.map_add_nat]
    simp [h8, mul_comm]

/-- **The ends of a curve near one closed orbit**, which is a function with several values. -/
theorem IsFibredChart.exists_ends :
    ∃ (l : ℕ) (ψ : Fin l → ℂ → ℝ × M) (k d : Fin l → ℕ),
      (∀ j, 0 < k j ∧ IsHolomorphicMap X (ball 0 1 \ {0}) (ψ j) ∧
        (planeMap {0} (ψ j)).IsEnd α (0 : ℂ) σ C (d j) ∧ ∀ z ∈ ball (0 : ℂ) 1 \ {0},
          m (ψ j z) = k j ∧ ∃ p : ℝ × ℝ × ℂ, ‖p.2.2‖ < 1 ∧ Φ p = ψ j z) ∧
      InjOn (fun x : Fin l × ℂ => ψ x.1 x.2) {x | x.2 ∈ ball 0 1 \ {0}} ∧
      (∀ᶠ s in atTop, ∀ t v, ‖v‖ < 1 → m (Φ (s, t, v)) ≠ 0 →
        ∃ j, ∃ z ∈ closedBall (0 : ℂ) (1 / 2) \ {0}, ψ j z = Φ (s, t, v)) ∧
      ∀ᶠ s in atTop, ∑ᶠ z ∈ ball (0 : ℂ) 1, m (Φ (s, 0, z)) = ∑ j, k j * d j := by
  obtain ⟨l, d, k, u, S, hu, hinj, hcov, hcount⟩ := hΦ.exists_halfCylinders h hn hy hl
  choose s₂ hs₂ hs₂' ψ hψ hψe hψu using
    fun c => hΦ.exists_isEnd (hu c).1 (hu c).2.2.1 (hu c).2.2.2.1 S
  have hψ' (c : Fin l) (s t : ℝ) (hs : 0 < s) : ψ c (Complex.exp (-(2 * Real.pi * (s + t * I)))) =
      Φ (stretch (d c) (u c (s + s₂ c, t))) := hψu c s t hs
  have hS (c : Fin l) {s : ℝ} (hs : 0 < s) : S < s + s₂ c := by linarith [hs₂' c]
  refine ⟨l, ψ, k, d, fun c => ⟨(hu c).2.1, hψ c, hψe c, fun z hz => ?_⟩, ?_, ?_, hcount⟩
  · obtain ⟨s, t, hs, rfl⟩ := exists_exp_eq hz
    have h1 := (hu c).2.2.2.2 (s + s₂ c, t) (hS c hs)
    rw [hψ' c s t hs]
    exact ⟨h1.2, stretch (d c) (u c (s + s₂ c, t)), h1.1, rfl⟩
  · rintro ⟨c, z⟩ hz ⟨c', z'⟩ hz' h
    obtain ⟨s, t, hs, rfl⟩ := exists_exp_eq hz
    obtain ⟨s', t', hs', rfl⟩ := exists_exp_eq hz'
    simp only [hψ' _ _ _ hs, hψ' _ _ _ hs'] at h
    obtain ⟨rfl, k', h1⟩ := hinj c c' _ _ (hS c hs) (hS c' hs') h
    have h2 : s = s' := by simpa using congrArg Prod.fst h1
    have h3 : t = t' + k' := by simpa using congrArg Prod.snd h1
    refine Prod.ext rfl (Complex.exp_eq_exp_iff_exists_int.2 ⟨-k', ?_⟩)
    subst h2 h3
    push_cast
    ring
  · obtain ⟨S', hS'⟩ := (Set.finite_range s₂).bddAbove
    filter_upwards [hcov (S' + 1)] with s h t v hv hm
    obtain ⟨c, z, hz, h1⟩ := h t v hv hm
    have hz' : 1 ≤ z.1 - s₂ c := by linarith [hS' (mem_range_self c)]
    refine ⟨c, _, exp_mem_closedBall (t := z.2) hz', ?_⟩
    rw [hψ' c _ _ (one_pos.trans_le hz'), sub_add_cancel, h1]

end Sheets

end Ends

open Ends

/-- **The ends of a curve near one closed orbit.** -/
theorem IsWeightedCurve.exists_ends [T2Space M] [CompactSpace M] (hm : IsWeightedCurve X univ m)
    (hΦ : IsFibredChart α X σ C K Φ) (h0 : ∀ ε > 0, ∀ᶠ s : ℝ in atTop, ∀ (t : ℝ) (z : ℂ), ‖z‖ < 1 →
      m (Φ (s, t, z)) ≠ 0 → ‖z‖ < ε) (hn : ∀ n, IsNondegenerateTube n K) :
    ∃ (l : ℕ) (ψ : Fin l → ℂ → ℝ × M) (k d : Fin l → ℕ),
      (∀ j, 0 < k j ∧ IsHolomorphicMap X (ball 0 1 \ {0}) (ψ j) ∧
        (planeMap {0} (ψ j)).IsEnd α (0 : ℂ) σ C (d j) ∧ ∀ z ∈ ball (0 : ℂ) 1 \ {0},
          m (ψ j z) = k j ∧ ∃ p : ℝ × ℝ × ℂ, ‖p.2.2‖ < 1 ∧ Φ p = ψ j z) ∧
      InjOn (fun x : Fin l × ℂ => ψ x.1 x.2) {x | x.2 ∈ ball 0 1 \ {0}} ∧
      (∀ᶠ s in atTop, ∀ t v, ‖v‖ < 1 → m (Φ (s, t, v)) ≠ 0 →
        ∃ j, ∃ z ∈ closedBall (0 : ℂ) (1 / 2) \ {0}, ψ j z = Φ (s, t, v)) ∧
      ∀ᶠ s in atTop, ∑ᶠ z ∈ ball (0 : ℂ) 1, m (Φ (s, 0, z)) = ∑ j, k j * d j := by
  obtain ⟨n, s₀, y, y', h, hy, hl⟩ := hm.exists_isSheeted hΦ h0
  exact hΦ.exists_ends h (hn n) hy hl

/-- **The ends of a limit of curves** near one closed orbit. -/
theorem TendstoCurve.exists_ends [T2Space M] [CompactSpace M] {Z : ℕ → Set (ℝ × M)}
    {c : ℕ → (ℂ → ℝ × M) → ℤ} {a : ℕ → ℝ} (hZ : TendstoCurve α X univ Z c a m)
    (hc : ∀ n, IsDiscCount (Z n) (c n)) (hX : IsTamedStructure α X) (hm : IsWeightedCurve X univ m)
    (hΦ : IsFibredChart α X σ C K Φ) (h0 : ∀ ε > 0, ∀ᶠ s : ℝ in atTop, ∀ (t : ℝ) (z : ℂ), ‖z‖ < 1 →
      m (Φ (s, t, z)) ≠ 0 → ‖z‖ < ε) {N : ℕ} (hN : IsNondegenerateTube N K)
    (h : ∀ᶠ s in atTop, ∀ᶠ n in atTop,
      c n (fun v => raise (a n) (Φ (s, 0, ((1 / 2 : ℝ) : ℂ) * v))) = N) :
    ∃ (l : ℕ) (ψ : Fin l → ℂ → ℝ × M) (k d : Fin l → ℕ),
      (∀ j, 0 < k j ∧ IsHolomorphicMap X (ball 0 1 \ {0}) (ψ j) ∧
        (planeMap {0} (ψ j)).IsEnd α (0 : ℂ) σ C (d j) ∧ ∀ z ∈ ball (0 : ℂ) 1 \ {0},
          m (ψ j z) = k j ∧ ∃ p : ℝ × ℝ × ℂ, ‖p.2.2‖ < 1 ∧ Φ p = ψ j z) ∧
      InjOn (fun x : Fin l × ℂ => ψ x.1 x.2) {x | x.2 ∈ ball 0 1 \ {0}} ∧
      (∀ᶠ s in atTop, ∀ t v, ‖v‖ < 1 → m (Φ (s, t, v)) ≠ 0 →
        ∃ j, ∃ z ∈ closedBall (0 : ℂ) (1 / 2) \ {0}, ψ j z = Φ (s, t, v)) ∧
      ∑ j, k j * d j = N := by
  obtain ⟨n, s₀, y, y', h1, hy, hl⟩ := hm.exists_isSheeted hΦ h0
  obtain ⟨S, hS⟩ := eventually_atTop.1 (h.and (h0 _ one_half_pos))
  have h2 (s₁ : ℝ) : ∃ s, max s₀ s₁ < s ∧ S < s ∧ Injective (y (s, 0)) := by
    have h3 : Tendsto (fun s : ℝ => (s, (0 : ℝ))) (𝓝[≠] (max (max s₀ s₁) S + 1))
        (𝓝[≠] (max (max s₀ s₁) S + 1, 0)) :=
      (by fun_prop : Continuous fun s : ℝ => (s, (0 : ℝ))).continuousWithinAt.tendsto_nhdsWithin
        fun s hs h => hs (congrArg Prod.fst h)
    have h4 := lt_add_one (max (max s₀ s₁) S)
    obtain ⟨s, h5, h6⟩ := ((h3.eventually (h1.eventually_injective _
      (((le_max_left _ _).trans (le_max_left _ _)).trans_lt h4))).and
        (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds h4))).exists
    exact ⟨s, (le_max_left _ _).trans_lt h6, (le_max_right _ _).trans_lt h6, h5⟩
  have h3 {s : ℝ} (hs : s₀ < s) (hs' : S < s) (hi : Injective (y (s, 0))) :
      ∑ i, m (Φ (s, 0, y (s, 0) i)) = N := by
    have h4 (i : Fin n) : ‖y (s, 0) i‖ < 1 / 2 := by
      have h5 := (hy (s, 0) hs).ge (mem_range_self i)
      exact (hS s hs'.le).2 0 _ h5.1 h5.2
    obtain ⟨k, h5, h6⟩ := ((hΦ.eventually_eq_sum hX h1 hy hl hs hi h4 hc hZ).and
      (hS s hs'.le).1).exists
    exact_mod_cast h5.symm.trans h6
  have hnN : n ≤ N := by
    obtain ⟨s, h4, h5, h6⟩ := h2 s₀
    have h7 := (le_max_left _ _).trans_lt h4
    rw [← h3 h7 h5 h6]
    exact le_trans (by simp) (Finset.card_nsmul_le_sum Finset.univ _ 1 fun i _ =>
      Nat.one_le_iff_ne_zero.2 ((hy (s, 0) h7).ge (mem_range_self i)).2)
  obtain ⟨l, ψ, k, d, h4, h5, h6, h7⟩ :=
    hΦ.exists_ends h1 (fun d hd hdn => hN d hd (hdn.trans hnN)) hy hl
  refine ⟨l, ψ, k, d, h4, h5, h6, ?_⟩
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 h7
  obtain ⟨s, h8, h9, h10⟩ := h2 s₁
  have h11 := (le_max_left _ _).trans_lt h8
  rw [← hs₁ s ((le_max_right _ _).trans_lt h8).le, ← h3 h11 h9 h10]
  exact finsum_mem_eq_sum h10 (by simpa using hy (s, 0) h11)

end EmbeddedContact
