/-
Functions near the coordinates of a linear star are independent.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.Basic
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.Lower
import Canon.Lemmas.Manifold.Largest.Transport

/-!
# Independence near the coordinates of a linear star

Functions that are, up to small errors, the coordinates in a small linear star, and change like
these along the edges between vertices with positive coordinates, have independent largest
functions, and so have the mixtures with the coordinates of the star.  Some of the vertices may have
the same number, so that their coordinates are added.

## Main definition

* `DefectTQFT.Linear.merge`: the sums of the entries with the same number.

## Main results

* `DefectTQFT.Linear.IsStar.subShare_add`: the coordinates of the star as lowered ones.
* `DefectTQFT.Linear.IsStar.exists_isIndependentAt`: independence.
-/

open Set Filter Topology Manifold
open scoped ContDiff

namespace DefectTQFT.Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

/-- The sum of squares bounds the square of the largest entry. -/
theorem norm_sq_le_sum_mul_self (c : Fin N → ℝ) : ‖c‖ ^ 2 ≤ ∑ i, c i * c i := by
  have h0 : 0 ≤ ∑ i, c i * c i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [← Real.le_sqrt (norm_nonneg _) h0, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun i => c i * c i) (fun i _ => mul_self_nonneg _)
    (Finset.mem_univ i)

variable {N' : ℕ}

/-- The sums of the entries with the same number, as a continuous linear map. -/
noncomputable def merge (g : Fin N → Fin N') : (Fin N → ℝ) →L[ℝ] Fin N' → ℝ :=
  LinearMap.toContinuousLinearMap (FunOnFinite.linearMap ℝ ℝ g)

theorem merge_eq_sum (g : Fin N → Fin N') (v : Fin N → ℝ) :
    merge g v = ∑ i, v i • Pi.single (g i) 1 := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [merge, LinearMap.coe_toContinuousLinearMap', map_sum, map_smul,
    FunOnFinite.linearMap_piSingle]

theorem sum_mul_merge (g : Fin N → Fin N') (c : Fin N' → ℝ) (v : Fin N → ℝ) :
    ∑ l, c l * merge g v l = ∑ i, c (g i) * v i := by
  simp only [merge_eq_sum, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp

theorem merge_single (g : Fin N → Fin N') (i : Fin N) :
    merge g (Pi.single i 1) = Pi.single (g i) 1 :=
  FunOnFinite.linearMap_piSingle ℝ ℝ g i 1

theorem merge_id (v : Fin N → ℝ) : merge id v = v := by
  simp [merge]

/-- Large sums of entries have a large entry: a combination of them can be written with one entry
for each number. -/
theorem exists_merge_eq {g : Fin N → Fin N'} {v : Fin N → ℝ} {c : Fin N' → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hv : ∀ l, c l ≠ 0 → N * κ < merge g v l) : ∃ c' : Fin N → ℝ, merge g c' = c ∧
      ‖c'‖ = ‖c‖ ∧ ∑ i, c' i = ∑ l, c l ∧ ∀ i, c' i ≠ 0 → κ < v i := by
  have h1 : ∀ l, c l ≠ 0 → ∃ i, g i = l ∧ κ < v i := fun l hl => by
    by_contra! h
    refine (hv l hl).not_ge ?_
    simp only [merge_eq_sum, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    refine (Finset.sum_le_card_nsmul _ _ κ fun i _ => ?_).trans (by simp)
    by_cases hi : g i = l
    · simpa [hi] using h i hi
    · simpa [Ne.symm hi] using hκ
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc]⟩
  obtain ⟨l₀, hl₀⟩ := Function.ne_iff.1 hc
  have : Nonempty (Fin N) := ⟨(h1 l₀ hl₀).choose⟩
  choose! r hr hκr using h1
  have h2 : ∀ l, c l ≠ 0 → merge r c (r l) = c l := fun l hl => by
    simp only [merge_eq_sum, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single l, if_pos rfl, mul_one]
    · intro l' _ hl'
      by_cases h : c l' = 0
      · rw [h, zero_mul]
      · rw [if_neg fun h0 => hl' ((hr l' h).symm.trans ((congrArg g h0.symm).trans (hr l hl))),
          mul_zero]
    · simp
  have h3 : ∀ i, merge r c i ≠ 0 → ∃ l, c l ≠ 0 ∧ r l = i := fun i hi => by
    simp only [merge_eq_sum, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul] at hi
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    exact ⟨l, fun h => hl (by simp [h]), by_contra fun h => hl (by simp [Ne.symm h])⟩
  refine ⟨merge r c, ?_, le_antisymm ?_ ?_, ?_, fun i hi => ?_⟩
  · rw [merge_eq_sum r, map_sum]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans ((merge_eq_sum id c).symm.trans (merge_id c))
    by_cases hl : c l = 0
    · simp [hl]
    · rw [map_smul, merge_single, hr l hl, id]
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg c)).2 fun i => ?_
    by_cases hi : merge r c i = 0
    · simp [hi]
    · obtain ⟨l, hl, rfl⟩ := h3 i hi
      exact h2 l hl ▸ norm_le_pi_norm c l
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => ?_
    by_cases hl : c l = 0
    · simp [hl]
    · exact h2 l hl ▸ norm_le_pi_norm (merge r c) (r l)
  · simpa using sum_mul_merge r 1 c
  · obtain ⟨l, hl, rfl⟩ := h3 i hi
    exact hκr l hl

/-- A mixture of two families of functions, both of which change along `u` nearly by multiples of
`c`, grows along `u` when it is combined with coefficients `c'` that fit to `c`. -/
theorem growsAt_mix {Φ Λ : E → Fin N → ℝ} {τ : E → ℝ} {z u : E} {c c' : Fin N → ℝ} {d ε : ℝ}
    (hd : 0 < d) (hc : c ≠ 0) (hc' : ∀ i, |c' i| ≤ ‖c‖) (hcc : ‖c‖ ^ 2 ≤ ∑ i, c' i * c i)
    (hε : N * (2 * ε) ≤ 1 / 2)
    (hΦ : ∀ᶠ q : E × ℝ in 𝓝 (z, 0),
      ‖Φ (q.1 + q.2 • u) - Φ q.1 - (q.2 * d) • c‖ ≤ ε * (‖c‖ * (|q.2| * d)))
    (hΛ : ∀ᶠ q : E × ℝ in 𝓝 (z, 0), Λ (q.1 + q.2 • u) = Λ q.1 + (q.2 * d) • c)
    (hτ : ∀ q, τ q ∈ Icc (0 : ℝ) 1)
    (hΦΛ : ∀ᶠ q : E × ℝ in 𝓝 (z, 0),
      |τ (q.1 + q.2 • u) - τ q.1| * ‖Λ q.1 - Φ q.1‖ ≤ ε * (‖c‖ * (|q.2| * d))) :
    GrowsAt 𝓘(ℝ, E) (fun q => ∑ i, c' i * ((1 - τ q) • Φ q + τ q • Λ q) i) z u := by
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  refine ⟨d * ‖c‖ ^ 2 / 2, by positivity, ?_⟩
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm, id_eq]
  have hle : 𝓝 z ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 (z, (0 : ℝ)) := by
    rw [nhds_prod_eq]
    exact prod_mono_right _ nhdsWithin_le_nhds
  have hpos : ∀ᶠ q : E × ℝ in 𝓝 z ×ˢ 𝓝[>] (0 : ℝ), 0 < q.2 :=
    tendsto_snd.eventually self_mem_nhdsWithin
  filter_upwards [hle hΦ, hle hΛ, hle hΦΛ, hpos] with q h1 h2 h3 hq
  rw [abs_of_pos hq] at h1 h3
  set q' := q.1 + q.2 • u
  set H : E → Fin N → ℝ := fun q => (1 - τ q) • Φ q + τ q • Λ q
  have h4 : ‖H q' - H q.1 - (q.2 * d) • c‖ ≤ 2 * ε * (‖c‖ * (q.2 * d)) := by
    have : H q' - H q.1 - (q.2 * d) • c = (1 - τ q') • (Φ q' - Φ q.1 - (q.2 * d) • c) +
        (τ q' - τ q.1) • (Λ q.1 - Φ q.1) := by
      simp only [H, h2]
      module
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 (hτ q').2)]
    have := mul_le_of_le_one_left (norm_nonneg (Φ q' - Φ q.1 - (q.2 * d) • c))
      (sub_le_self 1 (hτ q').1)
    linarith
  have h5 : ∑ i, c' i * H q' i - ∑ i, c' i * H q.1 i =
      (q.2 * d) * (∑ i, c' i * c i) + ∑ i, c' i * (H q' - H q.1 - (q.2 * d) • c) i := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h6 : |∑ i, c' i * (H q' - H q.1 - (q.2 * d) • c) i| ≤
      N * (‖c‖ * (2 * ε * (‖c‖ * (q.2 * d)))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
      (‖c‖ * (2 * ε * (‖c‖ * (q.2 * d)))) fun i _ => ?_).trans (by simp))
    rw [abs_mul]
    exact mul_le_mul (hc' i) ((norm_le_pi_norm _ i).trans h4) (abs_nonneg _) (norm_nonneg _)
  have h8 : 0 < q.2 * d := by positivity
  have h9 := mul_le_mul_of_nonneg_left hcc h8.le
  have h10 : N * (‖c‖ * (2 * ε * (‖c‖ * (q.2 * d)))) ≤ 1 / 2 * (‖c‖ ^ 2 * (q.2 * d)) := by
    calc N * (‖c‖ * (2 * ε * (‖c‖ * (q.2 * d)))) = N * (2 * ε) * (‖c‖ ^ 2 * (q.2 * d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hε (by positivity)
  change _ ≤ ∑ i, c' i * H q' i - ∑ i, c' i * H q.1 i
  rw [h5]
  have := neg_le_of_abs_le h6
  linarith

variable {p : Fin N → E} {a : Fin N → ℝ} {b : E → Fin N → ℝ} {ρ : E → ℝ}

/-- Some weight of the origin is positive. -/
theorem IsStar.exists_pos (h : IsStar p a b ρ) : ∃ i, 0 < a i :=
  (h.exists_eq_zero 0).imp fun _ h => h.1

/-- The largest multiple of the weights of the origin below the coordinates of a small copy. -/
theorem IsStar.share_add (h : IsStar p a b ρ) {d : ℝ} (hd : 0 < d) (z : E) :
    share a (a + d • b z) = 1 - d * ρ z := by
  refine share_eq (fun i _ => ?_) ?_
  · have := mul_nonneg hd.le (h.add_nonneg z i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · obtain ⟨i, hi, h0⟩ := h.exists_eq_zero z
    refine ⟨i, hi, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination d * h0

/-- The coordinates of the linear star are the lowered coordinates of a small copy of it. -/
theorem IsStar.subShare_add (h : IsStar p a b ρ) {d : ℝ} (hd : 0 < d) (z : E) :
    subShare a (1 - d) (a + d • b z) = d • (b z + max 1 (ρ z) • a) := by
  have : min (1 - d * ρ z) (1 - d) = 1 - d * max 1 (ρ z) := by
    rw [mul_max_of_nonneg _ _ hd.le, mul_one, max_comm, min_sub_sub_left]
  rw [subShare, h.share_add hd, this]
  module

/-- The sum of the lowered weights. -/
theorem sum_subShare {v : Fin N → ℝ} {θ : ℝ} (hv : ∑ i, v i = 1) (ha : ∑ i, a i = 1) :
    1 - θ ≤ ∑ i, subShare a θ v i := by
  have : ∑ i, subShare a θ v i = 1 - min (share a v) θ := by
    simp [subShare, Finset.sum_sub_distrib, hv, ← Finset.mul_sum, ha]
  rw [this]
  exact sub_le_sub_left (min_le_right _ _) _

/-- When a mixture of two numbers is larger than their distance both are positive. -/
theorem pos_and_pos_of_mix {t x y κ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : |y - x| ≤ κ)
    (h' : κ < (1 - t) * x + t * y) : 0 < x ∧ 0 < y := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h2 ht.1,
      mul_le_of_le_one_left ((abs_nonneg _).trans h) ht.2]
  · nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht.2),
      mul_le_of_le_one_left ((abs_nonneg _).trans h) (sub_le_self 1 ht.1)]

/-- **Independence near a linear star.**  Functions which are, up to small errors, the coordinates
of a small linear star, and change like these, stay independent when they are replaced by them. So
do their sums with given numbers. -/
theorem IsStar.exists_isIndependentAt (h : IsStar p a b ρ) (g : Fin N → Fin N') {K : ℝ}
    (hK : 0 ≤ K) :
    ∃ δ > (0 : ℝ), ∀ (d : ℝ) (V : E → Fin N → ℝ) (τ : E → ℝ) (z : E), 0 < d → d ≤ 1 →
      ContinuousAt V z → (∀ i, 0 ≤ V z i) → ∑ i, V z i = 1 → (∀ q, τ q ∈ Icc (0 : ℝ) 1) →
      (∀ q q', |τ q - τ q'| ≤ K * ‖q - q'‖) →
      (∀ᶠ q in 𝓝 z, ‖V q - (a + d • b q)‖ ≤ δ * d) →
      (∀ c : Fin N → ℝ, ∑ i, c i = 0 → (∀ i, c i ≠ 0 → 0 < V z i) → ∀ᶠ q : E × ℝ in 𝓝 (z, 0),
        ‖V (q.1 + q.2 • ∑ i, c i • p i) - V q.1 - (q.2 * d) • c‖ ≤ δ * (‖c‖ * (|q.2| * d))) →
      IsIndependentAt 𝓘(ℝ, E) (fun q => merge g ((1 - τ q) • subShare a (1 - d) (V q) +
        τ q • subShare a (1 - d) (a + d • b q))) z := by
  have ha : 0 ≤ a := h.nonneg
  obtain ⟨C, hC⟩ := exists_lipschitzWith_subShare ha h.exists_pos
  obtain ⟨i₀, hi₀⟩ := h.exists_pos
  have hN : 1 ≤ (N : ℝ) := Nat.one_le_cast.2 i₀.pos
  have hN' : 1 ≤ (N' : ℝ) := Nat.one_le_cast.2 (g i₀).pos
  set P : ℝ := ∑ i, ‖p i‖ with hP
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ => norm_nonneg _
  set A : ℝ := C * (1 + K * P) + 1 with hA
  have hC0 : (0 : ℝ) ≤ C := C.2
  have hKP : 0 ≤ K * P := mul_nonneg hK hP0
  have hA0 : 0 < A := by positivity
  have hCA : C ≤ A := by nlinarith
  refine ⟨(4 * (N * N') * A)⁻¹, by positivity, fun d V τ z hd hd1 hV hV0 hV1 hτ hτK hVb hVc => ?_⟩
  set δ := (4 * (N * N') * A)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hAδ : A * δ = (4 * (N * N' : ℝ))⁻¹ := by rw [hδ]; field_simp
  have hCδ : C * δ ≤ (4 * (N * N' : ℝ))⁻¹ := hAδ ▸ mul_le_mul_of_nonneg_right hCA hδ0.le
  intro c hc hc0 hmax
  set θ := 1 - d with hθ
  set μ : E → Fin N → ℝ := fun q => a + d • b q with hμ
  have hμc : Continuous μ := by
    obtain ⟨D, hD⟩ := h.lipschitz
    exact continuous_const.add (hD.continuous.const_smul d)
  have hμ1 : ∑ i, μ z i = 1 := by
    simp [hμ, Finset.sum_add_distrib, h.sum_eq_one, ← Finset.mul_sum, h.sum_eq_zero]
  -- the two functions are close
  have hclose : ∀ᶠ q in 𝓝 z, ‖subShare a θ (μ q) - subShare a θ (V q)‖ ≤ C * δ * d :=
    hVb.mono fun q hq => by
      rw [← dist_eq_norm, mul_assoc]
      refine ((hC θ).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
      rwa [dist_comm, dist_eq_norm]
  have hz := hclose.self_of_nhds
  -- the largest functions have a summand which is positive for both of them
  obtain ⟨c', rfl, hcc, hc0', hpos⟩ := exists_merge_eq (g := g) (c := c) (N := N)
    (v := (1 - τ z) • subShare a θ (V z) + τ z • subShare a θ (μ z))
    (κ := (4 * (N * N' : ℝ))⁻¹ * d) (by positivity) fun l hl => by
      have h1 : d ≤ ∑ j, ((1 - τ z) • subShare a θ (V z) + τ z • subShare a θ (μ z)) j := by
        have h1 := sum_subShare (θ := θ) hV1 h.sum_eq_one
        have h2 := sum_subShare (θ := θ) hμ1 h.sum_eq_one
        rw [hθ, sub_sub_cancel] at h1 h2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        nlinarith [(hτ z).1, (hτ z).2]
      have h2 := sum_mul_merge g 1 ((1 - τ z) • subShare a θ (V z) + τ z • subShare a θ (μ z))
      simp only [Pi.one_apply, one_mul] at h2
      have h3 := h1.trans (h2.symm.trans_le ((Finset.sum_le_card_nsmul _ _ _ fun j _ =>
        hmax l hl j).trans_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])))
      have h4 : N' * (N * ((4 * (N * N' : ℝ))⁻¹ * d)) = d / 4 := by field_simp
      exact lt_of_mul_lt_mul_left (by linarith) (zero_le_one.trans hN')
  replace hpos : ∀ i, c' i ≠ 0 → 0 < subShare a θ (V z) i ∧ 0 < subShare a θ (μ z) i :=
    fun i hi => pos_and_pos_of_mix (hτ z) (((norm_le_pi_norm (subShare a θ (μ z) -
      subShare a θ (V z)) i).trans hz).trans (mul_le_mul_of_nonneg_right hCδ hd.le)) (hpos i hi)
  -- the direction in which they grow
  set u : E := ∑ i, c' i • p i with hu
  have hu' : ‖u‖ ≤ P * ‖c'‖ := by
    rw [hu, hP, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm c' i) (norm_nonneg _)
  have hfst : Tendsto (fun q : E × ℝ => q.1) (𝓝 (z, 0)) (𝓝 z) := continuous_fst.tendsto (z, (0 : ℝ))
  have hsnd : Tendsto (fun q : E × ℝ => q.2 * d) (𝓝 (z, 0)) (𝓝 0) := by
    have : Continuous fun q : E × ℝ => q.2 * d := by fun_prop
    simpa using this.tendsto (z, (0 : ℝ))
  refine ⟨u, ?_⟩
  simp only [sum_mul_merge]
  refine growsAt_mix (c := c') (ε := A * δ) hd (fun h0 => hc (by simp [h0])) (fun i => ?_) ?_ ?_ ?_
    ?_ hτ ?_
  · exact (norm_le_pi_norm (merge g c') (g i)).trans_eq hcc.symm
  · rw [← sum_mul_merge, hcc]
    exact norm_sq_le_sum_mul_self _
  · rw [hAδ]
    have : N * (2 * (4 * (N * N' : ℝ))⁻¹) = (N' : ℝ)⁻¹ / 2 := by field_simp; norm_num
    rw [this]
    linarith [inv_le_one_of_one_le₀ hN']
  · have h1 : ∀ i, c' i ≠ 0 → 0 < V z i := fun i hi => by
      have h2 : 0 ≤ min (share a (V z)) θ := by
        obtain ⟨j, hj, hj'⟩ := exists_eq_share_mul (v := V z) h.exists_pos
        refine le_min (nonneg_of_mul_nonneg_left (hj' ▸ hV0 j) hj) (by rw [hθ]; linarith)
      have h3 := (hpos i hi).1
      simp only [subShare, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h3
      nlinarith [mul_nonneg h2 (ha i)]
    filter_upwards [hVc c' (hc0'.trans hc0) h1, (((hV.tendsto.comp hfst).prodMk_nhds
      hsnd).eventually (eventually_subShare_add ha h.exists_pos fun i hi => (hpos i hi).1))]
      with q h2 h3
    simp only [Function.comp_apply] at h3
    have h4 : subShare a θ (V (q.1 + q.2 • u)) - subShare a θ (V q.1) - (q.2 * d) • c' =
        subShare a θ (V (q.1 + q.2 • u)) - subShare a θ (V q.1 + (q.2 * d) • c') := by
      rw [h3]; abel
    rw [h4, ← dist_eq_norm]
    refine ((hC θ).dist_le_mul _ _).trans ?_
    rw [dist_eq_norm, ← sub_sub]
    calc C * ‖V (q.1 + q.2 • u) - V q.1 - (q.2 * d) • c'‖
        ≤ C * (δ * (‖c'‖ * (|q.2| * d))) := mul_le_mul_of_nonneg_left h2 hC0
      _ = C * δ * (‖c'‖ * (|q.2| * d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA hδ0.le) (by positivity)
  · have h1 : ∀ i, c' i ≠ 0 → 0 < a i ∨ 0 < b z i := fun i hi => by
      refine (ha i).eq_or_lt.symm.imp id fun h0 => ?_
      have h2 := (hpos i hi).2
      simp only [subShare, hμ, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← h0] at h2
      simpa [hd] using h2
    filter_upwards [h.apply_add z c' (hc0'.trans hc0) h1, (((hμc.tendsto z).comp hfst).prodMk_nhds
      hsnd).eventually (eventually_subShare_add ha h.exists_pos fun i hi => (hpos i hi).2)]
      with q h2 h3
    simp only [Function.comp_apply] at h3
    rw [← h3]
    congr 1
    simp only [hμ, hu, h2]
    module
  · filter_upwards [hfst.eventually hclose] with q h1
    have h2 : |τ (q.1 + q.2 • u) - τ q.1| ≤ K * (|q.2| * (P * ‖c'‖)) := by
      refine (hτK _ _).trans (mul_le_mul_of_nonneg_left ?_ hK)
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hu' (abs_nonneg _)
    refine (mul_le_mul h2 h1 (norm_nonneg _) (by positivity)).trans ?_
    calc K * (|q.2| * (P * ‖c'‖)) * (C * δ * d) = C * (K * P) * δ * (‖c'‖ * (|q.2| * d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [hA]; nlinarith)
          hδ0.le) (by positivity)

end DefectTQFT.Linear
