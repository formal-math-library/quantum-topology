/-
Discs in a curve near a closed orbit, and their intersections with the fibres of a chart.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.GlobalSheets
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Sign
import Canon.Lemmas.EmbeddedContact.WeightedCurve.DiscSum

/-!
# Fibres of a chart as discs that count

Near a closed orbit a curve with multiplicities is a function with several values. Where the values
are different they lie in holomorphic discs, and these meet the fibre with the sign one. So nearby
curves meet the fibre as often as the multiplicities of its values say.

## Main results

* `EmbeddedContact.Ends.IsFibredChart.exists_disc`
* `EmbeddedContact.Ends.IsFibredChart.eventually_eq_sum`
-/

open Complex Filter Topology Function Metric Set Manifold3 FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {s₀ : ℝ} {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ}
  {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}

/-- Near a value there is only one sheet. -/
theorem IsSheeted.exists_eventually_eq (h : IsSheeted K s₀ y y') {x : ℝ × ℝ} (hx : s₀ < x.1)
    (hi : Injective (y x)) (i : Fin n) : ∃ g : ℝ × ℝ → ℂ,
      ∀ᶠ p in 𝓝 (x, y x i), p.2 ∈ range (y p.1) → p.2 = g p.1 := by
  obtain ⟨f, hf, h1⟩ := h.exists_sheets x hx hi
  obtain ⟨σ, hσ⟩ := h1.self_of_nhds
  refine ⟨f (σ.symm i), ?_⟩
  have h2 : ∀ᶠ p in 𝓝 (x, y x i), ∀ j, j ≠ σ.symm i → p.2 ≠ f j p.1 := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = σ.symm i
    · exact .of_forall fun _ h => absurd hj h
    · have h3 : ContinuousAt (fun p : (ℝ × ℝ) × ℂ => p.2 - f j p.1) (x, y x i) :=
        continuousAt_snd.sub ((hf j).continuousAt.comp' continuousAt_fst)
      have h4 : y x i - f j x ≠ 0 := by
        rw [← (hσ j).1, sub_ne_zero]
        exact fun h => hj (by rw [hi h, σ.symm_apply_apply])
      filter_upwards [h3.eventually_ne h4] with p hp _ using sub_ne_zero.1 hp
  filter_upwards [h2, (continuousAt_fst (p := (x, y x i))).eventually h1] with p hp ⟨σ', h3⟩ ⟨j, hj⟩
  have h4 : p.2 = f (σ'.symm j) p.1 := by rw [← (h3 _).1, σ'.apply_symm_apply, hj]
  rw [h4, by_contra fun h => hp _ h h4]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {m : ℝ × M → ℕ} {C : Set M} {σ : ℤˣ}
  {Φ : ℝ × ℝ × ℂ → ℝ × M}

/-- Near a regular point the curve is any disc in it over the base of the chart. -/
theorem IsFibredChart.eventually_exists_eq (hΦ : IsFibredChart α X σ C K Φ)
    (h : IsSheeted K s₀ y y')
    (hy : ∀ x : ℝ × ℝ, s₀ < x.1 → {z | ‖z‖ < 1 ∧ m (Φ (x.1, x.2, z)) ≠ 0} = range (y x))
    {f : ℂ → ℝ × ℝ × ℂ} (hf : ContinuousAt f 0)
    (hb : map (fun ζ => ((f ζ).1, (f ζ).2.1)) (𝓝 0) = 𝓝 ((f 0).1, (f 0).2.1))
    (hs : s₀ < (f 0).1) (hi : Injective (y ((f 0).1, (f 0).2.1))) (h1 : ‖(f 0).2.2‖ < 1)
    (hr : ∀ᶠ ζ in 𝓝 0, (f ζ).2.2 ∈ range (y ((f ζ).1, (f ζ).2.1))) {U : Set ℂ}
    (hU : U ∈ 𝓝 (0 : ℂ)) : ∀ᶠ q in 𝓝 (Φ (f 0)), m q ≠ 0 → ∃ ζ ∈ U, Φ (f ζ) = q := by
  obtain ⟨i, hi'⟩ := hr.self_of_nhds
  obtain ⟨g, hg⟩ := h.exists_eventually_eq hs hi i
  rw [hi'] at hg
  have h2 : Tendsto (fun p : ℝ × ℝ × ℂ => ((p.1, p.2.1), p.2.2)) (𝓝 (f 0))
      (𝓝 (((f 0).1, (f 0).2.1), (f 0).2.2)) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ × ℂ => ((p.1, p.2.1), p.2.2)).tendsto (f 0)
  have h3 : U ∩ {ζ | (f ζ).2.2 = g ((f ζ).1, (f ζ).2.1)} ∈ 𝓝 (0 : ℂ) := by
    filter_upwards [hU, (h2.comp hf).eventually hg, hr] with ζ h3 h4 h5 using ⟨h3, h4 h5⟩
  have h4 := image_mem_map (m := fun ζ => ((f ζ).1, (f ζ).2.1)) h3
  rw [hb] at h4
  rw [← hΦ.map_nhds_eq h1, eventually_map]
  have h5 : ∀ᶠ p : ℝ × ℝ × ℂ in 𝓝 (f 0), ‖p.2.2‖ < 1 ∧ s₀ < p.1 :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ × ℂ => ‖p.2.2‖).tendsto (f 0)).eventually_lt_const h1
      |>.and (continuous_fst.tendsto (f 0) |>.eventually_const_lt hs)
  filter_upwards [h5, h2.eventually hg, (continuous_fst.tendsto _).comp h2 h4] with p ⟨h5, h6⟩ h7
    ⟨ζ, ⟨h8, h9⟩, h10⟩ h11
  refine ⟨ζ, h8, congrArg Φ ?_⟩
  have h12 : p.2.2 ∈ range (y (p.1, p.2.1)) := by
    rw [← hy _ h6]
    exact ⟨h5, h11⟩
  have h13 : ((f ζ).1, (f ζ).2.1) = (p.1, p.2.1) := h10
  have h14 : (f ζ).2.2 = g ((f ζ).1, (f ζ).2.1) := h9
  exact Prod.ext (Prod.mk.inj h13).1 (Prod.ext (Prod.mk.inj h13).2 (by rw [h14, h13, h7 h12]))

/-- **Values of a curve** lie in holomorphic discs, which meet the fibres with the sign one. -/
theorem IsFibredChart.exists_disc (hΦ : IsFibredChart α X σ C K Φ) (hX : IsTamedStructure α X)
    (h : IsSheeted K s₀ y y')
    (hy : ∀ x : ℝ × ℝ, s₀ < x.1 → {z | ‖z‖ < 1 ∧ m (Φ (x.1, x.2, z)) ≠ 0} = range (y x))
    {x : ℝ × ℝ} (hx : s₀ < x.1) (hi : Injective (y x)) (i : Fin n) {r : ℝ} (hr : r ≠ 0) {v : ℂ}
    (hv : r * v = y x i) : ∃ φ, IsHolomorphicMap X (ball 0 1) φ ∧ φ 0 = Φ (x.1, x.2, y x i) ∧
      intersectionSign α φ (fun v => Φ (x.1, x.2, r * v)) 0 v = 1 ∧
      ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 (Φ (x.1, x.2, y x i)), m q ≠ 0 → ∃ ζ ∈ U, φ ζ = q := by
  have h1 : ∀ᶠ x' in 𝓝 x, s₀ < x'.1 ∧ Injective (y x') := by
    refine (continuous_fst.tendsto x |>.eventually_const_lt hx).and ?_
    filter_upwards [eventually_nhdsWithin_iff.1 (h.eventually_injective x hx)] with x' h1
    by_cases h2 : x' = x
    · exact h2 ▸ hi
    · exact h1 h2
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨f, hf, hfy⟩ := h.exists_sheets_of_convex isOpen_ball (convex_ball x ε) h1
  obtain ⟨τ, hτ⟩ := hfy x (mem_ball_self hε)
  have h2 : f (τ.symm i) x = y x i := by rw [← (hτ _).1, τ.apply_symm_apply]
  obtain ⟨φ, hφ, hφ0, hφb, hφJ⟩ := hΦ.toIsFibredTube.exists_disc isOpen_ball (hf (τ.symm i))
    (fun x' hx' => by
      obtain ⟨τ', hτ'⟩ := hfy x' hx'
      rw [← (hτ' _).1, ← (hτ' _).2]
      exact h.isComplexSlope x' _ (h1 x' hx').1 (h1 x' hx').2) (mem_ball_self hε)
  rw [h2] at hφ0
  have h3 (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) : (φ ζ).2.2 ∈ range (y ((φ ζ).1, (φ ζ).2.1)) := by
    obtain ⟨h4, h5, -⟩ := hφJ ζ hζ
    obtain ⟨τ', hτ'⟩ := hfy _ h4
    exact ⟨τ' (τ.symm i), by rw [h5, (hτ' _).1]⟩
  have h4 (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) : ‖(φ ζ).2.2‖ < 1 := by
    have h5 := h3 ζ hζ
    rw [← hy _ (h1 _ (hφJ ζ hζ).1).1] at h5
    exact h5.1
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine ⟨fun ζ => Φ (φ ζ), hΦ.isHolomorphicMap isOpen_ball hφ h4 fun ζ hζ => (hφJ ζ hζ).2.2.2,
    congrArg Φ hφ0, ?_, fun U hU => ?_⟩
  · have h5 := hΦ.intersectionSign_eq_one hX hr (w := v)
      ((hφ.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds h0)) (h4 0 h0)
      (by rw [hv, hφ0]) (hφJ 0 h0).2.2.2 (hφJ 0 h0).2.2.1
    rwa [hφ0] at h5
  · rw [← hφ0]
    refine hΦ.eventually_exists_eq h hy
      (hφ.continuousOn.continuousAt (isOpen_ball.mem_nhds h0)) ?_ ?_ ?_ (h4 0 h0) ?_ hU
    · rw [hφb, hφ0]
    · rwa [hφ0]
    · rwa [hφ0]
    · filter_upwards [isOpen_ball.mem_nhds h0] with ζ hζ using h3 ζ hζ

/-- **The intersections with a fibre** of curves near a given one are its values, counted with their
multiplicities. -/
theorem IsFibredChart.eventually_eq_sum [T2Space M] [CompactSpace M]
    (hΦ : IsFibredChart α X σ C K Φ) (hX : IsTamedStructure α X) (h : IsSheeted K s₀ y y')
    (hy : ∀ x : ℝ × ℝ, s₀ < x.1 → {z | ‖z‖ < 1 ∧ m (Φ (x.1, x.2, z)) ≠ 0} = range (y x))
    (hl : ∀ (x : ℝ × ℝ) (i : Fin n), s₀ < x.1 → Injective (y x) → ∀ᶠ p in 𝓝 (x.1, x.2, y x i),
      m (Φ p) ≠ 0 → m (Φ p) = m (Φ (x.1, x.2, y x i)))
    {s : ℝ} (hs : s₀ < s) (hi : Injective (y (s, 0))) (h1 : ∀ i, ‖y (s, 0) i‖ < 1 / 2)
    {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ} {a : ℕ → ℝ}
    (hc : ∀ n, IsDiscCount (Z n) (c n)) (hZ : TendstoCurve α X univ Z c a m) :
    ∀ᶠ n in atTop, c n (fun v => raise (a n) (Φ (s, 0, ((1 / 2 : ℝ) : ℂ) * v))) =
      ∑ i, (m (Φ (s, 0, y (s, 0) i)) : ℤ) := by
  let D (v : ℂ) : ℝ × M := Φ (s, 0, ((1 / 2 : ℝ) : ℂ) * v)
  let F : Finset ℂ := Finset.univ.image fun i => 2 * y (s, 0) i
  have hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D :=
    hΦ.contMDiff.comp (by fun_prop : ContDiff ℝ ∞ fun v : ℂ =>
      ((s, 0, ((1 / 2 : ℝ) : ℂ) * v) : ℝ × ℝ × ℂ)).contMDiff
  have h2 (v : ℂ) : ((1 / 2 : ℝ) : ℂ) * (2 * v) = v := by
    push_cast
    ring
  have hφ : ∀ w ∈ F, ∃ φ, IsHolomorphicMap X (ball 0 1) φ ∧ φ 0 = D w ∧
      intersectionSign α φ D 0 w = 1 ∧
      ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 (D w), m q ≠ 0 → m q = m (D w) ∧ ∃ ζ ∈ U, φ ζ = q := by
    intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨φ, h3, h4, h5, h6⟩ :=
      hΦ.exists_disc hX h hy (x := (s, 0)) hs hi i one_half_pos.ne' (h2 _)
    have h7 := hl (s, 0) i hs hi
    rw [← eventually_map (m := Φ) (P := fun q => m q ≠ 0 → m q = m (Φ (s, 0, y (s, 0) i))),
      hΦ.map_nhds_eq ((h1 i).trans one_half_lt_one)] at h7
    have h8 : D (2 * y (s, 0) i) = Φ (s, 0, y (s, 0) i) := by simp only [D, h2]
    rw [h8]
    exact ⟨φ, h3, h4, h5, fun U hU => (h7.and (h6 U hU)).mono fun q h h' => ⟨h.1 h', h.2 h'⟩⟩
  have : Nonempty (ℝ × M) := ⟨Φ 0⟩
  choose! φ hφ1 hφ2 hφ3 hφ4 using hφ
  have h3 := hZ.eventually_eq_sum hc hD (F := F) (φ := φ) ?_ ?_ fun w hw => ⟨hφ1 w hw, hφ2 w hw,
    by rw [hφ3 w hw]; exact one_ne_zero, hφ4 w hw⟩
  · filter_upwards [h3] with n h3
    refine h3.trans ?_
    rw [Finset.sum_congr rfl fun w hw => congrArg (· * _) (hφ3 w hw),
      Finset.sum_image fun i _ j _ h => hi (mul_left_cancel₀ two_ne_zero h)]
    simp only [D, h2, one_mul]
  · intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    rw [norm_mul, Complex.norm_ofNat]
    linarith [h1 i]
  · intro v hv
    have h4 : ‖((1 / 2 : ℝ) : ℂ) * v‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg one_half_pos.le]
      linarith [mem_closedBall_zero_iff.1 hv]
    have h5 : m (D v) ≠ 0 ↔ ((1 / 2 : ℝ) : ℂ) * v ∈ range (y (s, 0)) := by
      rw [← hy (s, 0) hs]
      exact (and_iff_right h4).symm
    rw [h5, Finset.mem_image]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, Finset.mem_univ i, by rw [hi]; push_cast; ring⟩
    · rintro ⟨i, -, rfl⟩
      exact ⟨i, (h2 _).symm⟩

end EmbeddedContact.Ends
