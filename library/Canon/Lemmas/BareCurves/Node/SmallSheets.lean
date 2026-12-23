/-
Lemmas only: the sheets of a curve over small discs.
-/
import Canon.Lemmas.BareCurves.Node.FlatChart
import Canon.Lemmas.BareCurves.Node.LaurentSeries

/-!
# Sheets over small discs

A curve that passes through the centre of a flat chart, in the direction `(1, ε, 0)`, is near it the
graph of power series.  When a small disc is scaled up to the disc of radius two, the series tend to
`ε * a` and zero.

## Main results

* `BareCurves.Series.exists_inner_eq_div`: a power series over a small disc, scaled up.
* `BareCurves.exists_hasSheets`: the sheets of a curve over a small disc, scaled up.
-/

open Filter Manifold Metric Set SkeinCount Topology
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ContDiff

noncomputable section

namespace BareCurves

namespace Series

theorem inner_monomial {z : ℂ} (hz : ‖z‖ ≤ 1) (i : ℕ) : (monomial i).inner z = z ^ i := by
  rw [inner_eq_sum hz, sum_monomial]

theorem inner_smul {z : ℂ} (hz : ‖z‖ ≤ 1) (t : ℝ) (a : Series) :
    (t • a).inner z = t * a.inner z := by
  rw [inner_eq_sum hz, map_smul, Complex.real_smul, inner_eq_sum hz]

theorem inner_add {z : ℂ} (hz : ‖z‖ ≤ 1) (a b : Series) :
    (a + b).inner z = a.inner z + b.inner z := by
  rw [inner_eq_sum hz, map_add, inner_eq_sum hz, inner_eq_sum hz]

/-- The first terms of a power series. -/
theorem inner_eq_add {z : ℂ} (hz : ‖z‖ ≤ 1) (a : Series) :
    a.inner z = a 0 + a 1 * z + z ^ 2 * (shift (shift a)).inner z := by
  have h (a : Series) : a.inner z = z * (shift a).inner z + a 0 := by
    nth_rw 1 [← mulInner_shift_add a]
    rw [inner_add hz, inner_mulInner hz, inner_monomial hz, inner_smul hz, inner_monomial hz]
    ring
  rw [h, h (shift a), shift_apply]
  ring

theorem inner_zero (a : Series) : a.inner 0 = a 0 := by
  rw [inner_eq_add (by simp)]
  simp

theorem norm_shift_shift_le (a : Series) : ‖shift (shift a)‖ ≤ ‖a‖ := by
  have h (a : Series) : ‖shift a‖ ≤ ‖a‖ :=
    (shift.le_of_opNorm_le norm_shift_le a).trans_eq (one_mul _)
  exact (h _).trans (h a)

/-- The derivative of a power series at the centre. -/
theorem hasDerivAt_inner (a : Series) : HasDerivAt a.inner (a 1) 0 := by
  have h1 := ((differentiableOn_inner (shift (shift a))).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have h2 := (((hasDerivAt_id (0 : ℂ)).const_mul (a 1 : ℂ)).const_add (a 0 : ℂ)).add
    ((hasDerivAt_pow 2 (0 : ℂ)).mul h1)
  refine (h2.congr_of_eventuallyEq ?_).congr_deriv (by simp)
  filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with z hz
  exact inner_eq_add (mem_closedBall_zero_iff.1 hz) a

/-- **A power series over a small disc**, scaled up. -/
theorem exists_inner_eq_div {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) {a : Series} (h0 : a 0 = 0) :
    ∃ b : Series, b 0 = 0 ∧ ‖b - a 1 • monomial 1‖ ≤ t * ‖a‖ ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → b.inner z = a.inner (t * z) / t := by
  have h1 (n : ℕ) : ‖t ^ n • monomial n‖ ≤ 1 := by
    rw [norm_smul, norm_monomial, mul_one, norm_pow, Real.norm_of_nonneg ht.le]
    exact pow_le_one₀ ht.le ht'
  set D := sum (fun n => t ^ n • monomial n) 1 h1
  have hD {z : ℂ} (hz : ‖z‖ ≤ 1) (a : Series) : (D a).inner z = a.inner (t * z) := by
    have h2 : ‖t * z‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact mul_le_one₀ ht' (norm_nonneg z) hz
    have h3 : (sum (fun i => z ^ i) 1 (norm_pow_le_one hz)).comp D =
        sum (fun i => (t * z) ^ i) 1 (norm_pow_le_one h2) := ext_monomial fun i => by
      rw [ContinuousLinearMap.comp_apply, sum_monomial, sum_monomial, map_smul, sum_monomial,
        mul_pow, Complex.real_smul, Complex.ofReal_pow]
    rw [inner_eq_sum hz, inner_eq_sum h2]
    exact DFunLike.congr_fun h3 a
  set T := D (shift (shift a))
  have hT : ‖T‖ ≤ ‖a‖ :=
    ((D.le_of_opNorm_le (norm_sum_le zero_le_one h1) _).trans_eq (one_mul _)).trans
      (norm_shift_shift_le a)
  refine ⟨a 1 • monomial 1 + t • mulInner (monomial 2) T, ?_, ?_, fun z hz => ?_⟩
  · rw [← constantTerm_apply, map_add, map_smul, map_smul, constantTerm_apply (mulInner _ _),
      mulInner_apply_zero, ← constantTerm_apply (monomial 2)]
    simp [constantTerm_monomial]
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    gcongr
    exact (norm_mulInner_apply_le _ _).trans (by rwa [norm_monomial, one_mul])
  · have h2 : ‖t * z‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact mul_le_one₀ ht' (norm_nonneg z) hz
    have h3 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    rw [inner_add hz, inner_smul hz, inner_smul hz, inner_mulInner hz, inner_monomial hz,
      inner_monomial hz, hD hz, inner_eq_add h2 a, h0, Complex.ofReal_zero]
    field_simp
    ring

end Series

open Series

/-- A small part of a parametrised surface, scaled up. -/
theorem isOpenEmbedding_comp_mul {S : Type} [TopologicalSpace S] {C : Set ℂ} {R r δ : ℝ}
    {G : ℂ → S} (hδ : 0 < δ) (hδr : δ * R ≤ r) (hC : ∀ a : ℂ, δ * a ∈ C ↔ a ∈ C)
    (hG : IsOpenEmbedding fun a : ↥(C ∩ ball 0 r) => G a) :
    IsOpenEmbedding fun a : ↥(C ∩ ball 0 R) => G (δ * a) := by
  have hn (a : ℂ) : ‖δ * a‖ = δ * ‖a‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have hm (a : ↥(C ∩ ball 0 R)) : δ * (a : ℂ) ∈ C ∩ ball 0 r := by
    refine ⟨(hC a).2 a.2.1, mem_ball_zero_iff.2 ?_⟩
    rw [hn]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 a.2.2) hδ).trans_le hδr
  let m (a : ↥(C ∩ ball 0 R)) : ↥(C ∩ ball 0 r) := ⟨δ * a, hm a⟩
  have hmc : Continuous m := by fun_prop
  refine hG.comp (f := m) ⟨?_, ?_⟩
  · have h1 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
    exact .of_comp hmc continuous_subtype_val
      ((Homeomorph.mulLeft₀ (δ : ℂ) h1).isEmbedding.comp .subtypeVal)
  · have h1 : range m = (↑) ⁻¹' ball (0 : ℂ) (δ * R) := by
      ext b
      rw [mem_preimage, mem_ball_zero_iff]
      refine ⟨?_, fun hb => ?_⟩
      · rintro ⟨a, rfl⟩
        exact (hn a).trans_lt (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 a.2.2) hδ)
      · have h2 : (δ : ℂ) * ((δ : ℂ)⁻¹ * b) = b := mul_inv_cancel_left₀ (by simpa using hδ.ne') _
        refine ⟨⟨(δ : ℂ)⁻¹ * b, (hC _).1 (by rw [h2]; exact b.2.1), mem_ball_zero_iff.2 ?_⟩,
          Subtype.ext h2⟩
        rw [← h2, hn] at hb
        exact lt_of_mul_lt_mul_left hb hδ.le
    rw [h1]
    exact isOpen_ball.preimage continuous_subtype_val

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {f g : S → ℂ}

/-- The derivative of a holomorphic function of a coordinate. -/
theorem partialDeriv_eq_mul {Ω : Set ℂ} {G : ℂ → S} (hG : IsOpenEmbedding fun a : Ω => G a)
    (h0 : (0 : ℂ) ∈ Ω) (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) f (G 0)) {H : ℂ → ℂ} {c : ℂ}
    (hH : HasDerivAt H c 0) (h : ∀ᶠ a in 𝓝[Ω] 0, f (G a) = a ∧ g (G a) = H a) (k : Fin 2) :
    partialDeriv g k (G 0) = c * partialDeriv f k (G 0) := by
  obtain ⟨D, hD⟩ : ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ,
      HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) f (G 0) D := ⟨_, hf.hasMFDerivAt⟩
  rw [← (h.self_of_nhdsWithin h0).1] at hH
  rw [nhdsWithin_eq_map_subtype_coe h0, eventually_map] at h
  have h1 : ∀ᶠ q in 𝓝 (G 0), g q = H (f q) := by
    have h2 := hG.map_nhds_eq ⟨0, h0⟩
    rw [← h2, eventually_map]
    filter_upwards [h] with a ha
    rw [ha.1, ha.2]
  have h2 := ((hH.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp (G 0) hD).congr_of_eventuallyEq
    h1
  rw [partialDeriv, h2.mfderiv, partialDeriv, hD.mfderiv]
  exact mul_comm _ _

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type}
  {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ}
  {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)} {S : Type} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {n : ℕ}

/-- Small sheets, scaled up. -/
theorem eventually_hasSheets {u : S → X} (h : IsFlatChart J' i φ U)
    (hs : ∀ᶠ z in 𝓝 (0 : Fin 3 → ℂ), ∃ x, (t₀, x) ∈ U ∧ φ t₀ x = z)
    {C : Set ℂ} (hC : C = {a | 0 ≤ a.im} ∨ C = univ) {G : Fin n → ℂ → S} {r : Fin n → ℝ}
    (hr : ∀ k, 0 < r k) (hG : ∀ k, IsOpenEmbedding fun a : ↥(C ∩ ball 0 (r k)) => G k a)
    (hGs : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (G k) (C ∩ ball 0 (r k)))
    (hGb : ∀ k, ∀ a ∈ C ∩ ball 0 (r k), G k a ∈ (𝓡∂ 2).boundary S ↔ a ∉ interior C)
    (hG0 : Function.Injective fun k => G k 0)
    (hGU : ∀ k, ∀ a ∈ C ∩ ball 0 (r k), (t₀, u (G k a)) ∈ U ∧ φ t₀ (u (G k a)) 0 = a)
    (hGφ : ∀ k, ∀ᶠ a in 𝓝[C] 0, ‖φ t₀ (u (G k a))‖ ≤ 5 / 4 * ‖a‖)
    (hu : ∀ x y, u x = u y → x = y ∨ ∃ k, y = G k 0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, HasSheets J' i t₀ u (fun t x => (δ : ℂ)⁻¹ • φ t x) U (C ∩ ball 0 2)
      fun k a => G k (δ * a) := by
  have hC0 : (0 : ℂ) ∈ C := by rcases hC with rfl | rfl <;> simp
  have hCδ {δ : ℝ} (hδ : 0 < δ) (a : ℂ) : δ * a ∈ C ↔ a ∈ C := by
    rcases hC with rfl | rfl <;> simp [hδ]
  have hCi {δ : ℝ} (hδ : 0 < δ) (a : ℂ) : δ * a ∈ interior C ↔ a ∈ interior C := by
    rcases hC with rfl | rfl <;> simp [hδ, Complex.interior_setOfPred_le_im]
  have hn {δ : ℝ} (hδ : 0 < δ) (a : ℂ) : ‖δ * a‖ = δ * ‖a‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  have hev {P : ℂ → Prop} (hP : ∀ᶠ a in 𝓝[C] 0, P a) :
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ a ∈ C ∩ ball 0 2, P (δ * a) := by
    obtain ⟨η, hη, hηP⟩ := Metric.mem_nhdsWithin_iff.1 hP
    filter_upwards [Ioo_mem_nhdsGT (half_pos hη)] with δ hδ a ha
    refine hηP ⟨mem_ball_zero_iff.2 ?_, (hCδ hδ.1 a).2 ha.1⟩
    rw [hn hδ.1]
    calc δ * ‖a‖ < δ * 2 := mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 ha.2) hδ.1
      _ < η := by linarith [hδ.2]
  obtain ⟨V, hV, hVd⟩ := (finite_range fun k => G k 0).t2_separation
  have hGc (k : Fin n) : ContinuousWithinAt (G k) C 0 :=
    ((hGs k).continuousOn 0 ⟨hC0, mem_ball_self (hr k)⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 (hr k))))
  obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff_ball.1 hs
  have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k, δ * 2 ≤ r k := eventually_all.2 fun k => by
    filter_upwards [Ioo_mem_nhdsGT (half_pos (hr k))] with δ hδ
    linarith [hδ.2]
  have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k, ∀ a ∈ C ∩ ball 0 2, G k (δ * a) ∈ V (G k 0) :=
    eventually_all.2 fun k => hev ((hGc k).eventually ((hV _).2.mem_nhds (hV _).1))
  filter_upwards [h1, h2, eventually_all.2 fun k => hev (hGφ k), self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (show 0 < η / 3 by positivity)] with δ hδr hδV hδφ hδ hδη
  rw [mem_Ioi] at hδ
  have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  have hm (k : Fin n) {a : ℂ} (ha : a ∈ C ∩ ball 0 2) : δ * a ∈ C ∩ ball 0 (r k) := by
    refine ⟨(hCδ hδ a).2 ha.1, mem_ball_zero_iff.2 ?_⟩
    rw [hn hδ]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 ha.2) hδ).trans_le (hδr k)
  have hGi (k : Fin n) {a b : ℂ} (ha : a ∈ C ∩ ball 0 (r k)) (hb : b ∈ C ∩ ball 0 (r k))
      (hab : G k a = G k b) : a = b :=
    congrArg Subtype.val ((hG k).injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
  have hd {k l : Fin n} (hkl : k ≠ l) : Disjoint (V (G k 0)) (V (G l 0)) :=
    hVd ⟨k, rfl⟩ ⟨l, rfl⟩ (hG0.ne hkl)
  refine ⟨?_, fun z hz => ?_, ?_, fun k => isOpenEmbedding_comp_mul hδ (hδr k) (hCδ hδ) (hG k),
    fun k => ?_, fun k a ha => ?_, fun k l hkl => ?_, fun k a ha => ⟨(hGU k _ (hm k ha)).1, ?_⟩,
      fun k a ha => ?_, fun k a ha ha0 x hx => ?_⟩
  · let L : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ) :=
      ContinuousLinearEquiv.smulLeft (Units.mk0 (δ : ℂ)⁻¹ (inv_ne_zero hδ0))
    have hL (z : Fin 3 → ℂ) : L z = (δ : ℂ)⁻¹ • z := rfl
    have h3 := h.affine (L := L) (fun z => by
      simp [hL, ← Complex.ofReal_inv, hδ.ne']) (c := 0) (by simp)
    simpa only [sub_zero, hL] using h3
  · obtain ⟨x, hx, hx'⟩ := hηs (δ • z) (mem_ball_zero_iff.2 (by
      rw [norm_smul, Real.norm_of_nonneg hδ.le]
      calc δ * ‖z‖ ≤ δ * 3 := by gcongr
        _ < η := by linarith [hδη.2]))
    refine ⟨x, hx, ?_⟩
    rw [hx']
    ext j
    simp [hδ0]
  · rcases hC with rfl | rfl
    · exact .inl (halfDisc_eq 2).symm
    · exact .inr (univ_inter _)
  · exact (hGs k).comp (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn fun a ha => hm k ha
  · rw [hGb k _ (hm k ha), hCi hδ, interior_inter, isOpen_ball.interior_eq, mem_inter_iff,
      and_iff_left ha.2]
  · exact (hd hkl).mono (by rintro _ ⟨a, ha, rfl⟩; exact hδV k a ha)
      (by rintro _ ⟨a, ha, rfl⟩; exact hδV l a ha)
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hδ.le,
      inv_mul_lt_iff₀ hδ]
    refine (hδφ k a ha).trans_lt ?_
    rw [hn hδ]
    have h3 := mem_ball_zero_iff.1 ha.2
    nlinarith
  · rw [Pi.smul_apply, (hGU k _ (hm k ha)).2, smul_eq_mul, inv_mul_cancel_left₀ hδ0]
  · refine (hu _ _ hx).resolve_right fun ⟨l, hl⟩ => ?_
    have h3 : k = l := by
      by_contra hkl
      exact (hd hkl).notMem_of_mem_left (hδV k a ha) (hl ▸ (hV _).1)
    subst h3
    have h4 := hGi k (hm k ha) ⟨hC0, mem_ball_self (hr k)⟩ hl
    exact ha0 ((mul_eq_zero.1 h4).resolve_left hδ0)

omit [TopologicalSpace X] [TopologicalSpace S] [T2Space S] in
/-- The series of small sheets, scaled up. -/
theorem eventually_hasSheetSeries {u : S → X} {C : Set ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {G : Fin n → ℂ → S} {ε : Fin n → ℂ} {x y : Series × Series}
    (hC : ∀ δ : ℝ, 0 < δ → ∀ a : ℂ, δ * a ∈ C ↔ a ∈ C)
    (hxy : ∀ k, ∀ a ∈ C, ‖a‖ ≤ 1 → φ t₀ (u (G k (ρ * a))) =
      (ρ : ℂ) • ![a, x.1.inner a + ε k * y.1.inner a, x.2.inner a + ε k * y.2.inner a])
    (hx1 : x.1 0 = 0) (hx2 : x.2 0 = 0) (hy1 : y.1 0 = 0) (hy2 : y.2 0 = 0) (hy : y.1 1 = 1) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ (x y : Series × Series) (β : Series),
      HasSheetSeries (fun t x => (δ : ℂ)⁻¹ • φ t x) (C ∩ ball 0 2) (fun k a => G k (δ * a)) ε t₀ u
        x y ∧ ‖y.1 - monomial 1‖ ≤ 1 / 8 ∧ y.1 0 = 0 ∧ y.2 = mulInner β y.1 := by
  have h1 : 0 < ρ * (1 / (8 * (‖y.1‖ + 1))) := by positivity
  filter_upwards [Ioo_mem_nhdsGT h1, Ioo_mem_nhdsGT hρ] with δ hδ hδρ
  obtain ⟨t, ht, ht1, rfl⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ δ = ρ * t :=
    ⟨δ / ρ, div_pos hδ.1 hρ, (div_le_one hρ).2 hδρ.2.le, (mul_div_cancel₀ δ hρ.ne').symm⟩
  obtain ⟨x₁, -, -, hx₁⟩ := exists_inner_eq_div ht ht1 hx1
  obtain ⟨x₂, -, -, hx₂⟩ := exists_inner_eq_div ht ht1 hx2
  obtain ⟨y₁, h0, h2, hy₁⟩ := exists_inner_eq_div ht ht1 hy1
  obtain ⟨y₂, h0', -, hy₂⟩ := exists_inner_eq_div ht ht1 hy2
  have h3 : ‖y₁ - monomial 1‖ ≤ 1 / 8 := by
    rw [hy, one_smul] at h2
    refine h2.trans ?_
    have h4 := lt_of_mul_lt_mul_left hδ.2 hρ.le
    have h5 : t * (8 * (‖y.1‖ + 1)) < 1 := (lt_div_iff₀ (by positivity)).1 h4
    nlinarith
  obtain ⟨β, hβ, -⟩ := existsUnique_mulInner_eq h3 h0 h0'
  refine ⟨(x₁, x₂), (y₁, y₂), β, fun k a ha ha1 => ?_, h3, h0, hβ.symm⟩
  have h4 : ‖t * a‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact mul_le_one₀ ht1 (norm_nonneg a) ha1
  have h5 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have h6 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  beta_reduce
  rw [hx₁ a ha1, hx₂ a ha1, hy₁ a ha1, hy₂ a ha1, Complex.ofReal_mul, mul_assoc,
    hxy k _ ((hC t ht a).2 ha.1) h4]
  ext j
  fin_cases j <;> simp <;> field_simp

/-- **Sheets over a small disc**, scaled up. -/
theorem exists_hasSheets {u : S → X} (h : IsFlatChart J' i φ U)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hs : ∀ᶠ z in 𝓝 (0 : Fin 3 → ℂ), ∃ x, (t₀, x) ∈ U ∧ φ t₀ x = z)
    {C : Set ℂ} (hC : C = {a | 0 ≤ a.im} ∨ C = univ) {G : Fin n → ℂ → S} {r : Fin n → ℝ}
    (hr : ∀ k, 0 < r k) (hG : ∀ k, IsOpenEmbedding fun a : ↥(C ∩ ball 0 (r k)) => G k a)
    (hGs : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (G k) (C ∩ ball 0 (r k)))
    (hGb : ∀ k, ∀ a ∈ C ∩ ball 0 (r k), G k a ∈ (𝓡∂ 2).boundary S ↔ a ∉ interior C)
    (hG0 : Function.Injective fun k => G k 0)
    (hGU : ∀ k, ∀ a ∈ C ∩ ball 0 (r k), (t₀, u (G k a)) ∈ U ∧ φ t₀ (u (G k a)) 0 = a)
    (hinj : ∀ x y, u x = u y → x = y ∨ ∃ k, y = G k 0) {ε : Fin n → ℂ} (hε1 : ∀ k, ‖ε k‖ ≤ 1)
    (hε : ∀ α β : ℝ, (∀ k, α + ε k * β = 0) → α = 0 ∧ β = 0) {ρ : ℝ} (hρ : 0 < ρ)
    {x y : Series × Series} (hxy : ∀ k, ∀ a ∈ C, ‖a‖ ≤ 1 → φ t₀ (u (G k (ρ * a))) =
      (ρ : ℂ) • ![a, x.1.inner a + ε k * y.1.inner a, x.2.inner a + ε k * y.2.inner a])
    (h0 : ∀ k, φ t₀ (u (G k 0)) = 0)
    (hd : ∀ k j, partialDeriv (fun q => φ t₀ (u q) j) 1 (G k 0) = (![1, ε k, 0] : Fin 3 → ℂ) j) :
    ∃ (φ' : ℝ → X → Fin 3 → ℂ) (κ : Fin n → ℂ → S),
      HasSheets J' i t₀ u φ' U (C ∩ ball 0 2) κ ∧ ∃ (x y : Series × Series) (β : Series),
        HasSheetSeries φ' (C ∩ ball 0 2) κ ε t₀ u x y ∧ ‖y.1 - monomial 1‖ ≤ 1 / 8 ∧
          y.1 0 = 0 ∧ y.2 = mulInner β y.1 := by
  have hC0 : (0 : ℂ) ∈ C := by rcases hC with rfl | rfl <;> simp
  have hCδ (δ : ℝ) (hδ : 0 < δ) (a : ℂ) : δ * a ∈ C ↔ a ∈ C := by
    rcases hC with rfl | rfl <;> simp [hδ]
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  -- the coordinates as functions of the first coordinate
  have key {x y : Series} {j : Fin 3} {c : Fin n → ℂ} (hj : ∀ k, ∀ a ∈ C, ‖a‖ ≤ 1 →
      φ t₀ (u (G k (ρ * a))) j = ρ * (x.inner a + ε k * y.inner a))
      (hc : ∀ k, partialDeriv (fun q => φ t₀ (u q) j) 1 (G k 0) = c k) :
      x 0 = 0 ∧ y 0 = 0 ∧ (∀ k, x 1 + ε k * y 1 = c k) ∧ ((∀ k, ‖c k‖ ≤ 1) →
        ∀ k, ∀ᶠ a in 𝓝[C] 0, ‖φ t₀ (u (G k a)) j‖ ≤ 5 / 4 * ‖a‖) := by
    let H (k : Fin n) (z : ℂ) : ℂ := ρ * (x.inner (z / ρ) + ε k * y.inner (z / ρ))
    have hH (k : Fin n) : HasDerivAt (H k) (x 1 + ε k * y 1) 0 := by
      have h1 (a : Series) : HasDerivAt (fun z : ℂ => a.inner (z / ρ)) (a 1 / ρ) 0 := by
        have h2 : HasDerivAt (fun z : ℂ => z / ρ) (1 / ρ) 0 := (hasDerivAt_id 0).div_const _
        have h3 : HasDerivAt a.inner (a 1) ((fun z : ℂ => z / ρ) 0) := by
          simpa using a.hasDerivAt_inner
        exact (h3.comp 0 h2).congr_deriv (mul_one_div _ _)
      refine (((h1 x).add ((h1 y).const_mul (ε k))).const_mul (ρ : ℂ)).congr_deriv ?_
      field_simp
    have hHG (k : Fin n) {a : ℂ} (ha : a ∈ C) (ha' : ‖a‖ ≤ ρ) : φ t₀ (u (G k a)) j = H k a := by
      have h1 : ρ * (a / ρ) = a := mul_div_cancel₀ a hρ0
      have h2 := hj k (a / ρ) ((hCδ ρ hρ _).1 (by rwa [h1])) (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
        exact div_le_one_of_le₀ ha' hρ.le)
      rwa [h1] at h2
    have hH0 (k : Fin n) : H k 0 = 0 := by
      rw [← hHG k hC0 (by simpa using hρ.le), h0, Pi.zero_apply]
    have h1 := hε (x 0) (y 0) fun k => by
      have h2 := hH0 k
      simp only [H, zero_div, inner_zero, mul_eq_zero, hρ0, false_or] at h2
      exact h2
    have h2 (k : Fin n) : x 1 + ε k * y 1 = c k := by
      have hp := (hGU k 0 ⟨hC0, mem_ball_self (hr k)⟩)
      have h3 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun q => φ t₀ (u q) 0) (G k 0) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) 0).contMDiff.contMDiffAt.comp
          (n := ∞) _ ((h.contMDiffAt hp.1).comp _ (hu _))).mdifferentiableAt (by simp)
      have h4 := partialDeriv_eq_mul (g := fun q => φ t₀ (u q) j) (hG k)
        ⟨hC0, mem_ball_self (hr k)⟩ h3 (hH k) (by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) hρ)] with a ha ha'
        exact ⟨(hGU k a ha).2, hHG k ha.1 (mem_closedBall_zero_iff.1 ha')⟩) 1
      rw [hc, hd k 0] at h4
      simpa using h4.symm
    refine ⟨h1.1, h1.2, h2, fun hc1 k => ?_⟩
    have h3 := (hasDerivAt_iff_isLittleO.1 (hH k)).def (show (0 : ℝ) < 1 / 4 by norm_num)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h3,
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) hρ)] with a ha ha' ha''
    rw [hHG k ha (mem_closedBall_zero_iff.1 ha'')]
    simp only [hH0, sub_zero, smul_eq_mul, h2] at ha'
    have h4 := norm_sub_norm_le (H k a) (a * c k)
    have h5 : ‖a * c k‖ ≤ ‖a‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg a) (hc1 k)
    linarith
  obtain ⟨hx1, hy1, h1, h2⟩ := key (x := x.1) (y := y.1) (j := 1) (c := ε)
    (fun k a ha ha' => congrFun (hxy k a ha ha') 1) fun k => hd k 1
  obtain ⟨hx2, hy2, -, h3⟩ := key (x := x.2) (y := y.2) (j := 2) (c := 0)
    (fun k a ha ha' => congrFun (hxy k a ha ha') 2) fun k => hd k 2
  have h4 : y.1 1 = 1 := by
    have h5 := (hε (x.1 1) (y.1 1 - 1) fun k => by
      rw [Complex.ofReal_sub, mul_sub, ← add_sub_assoc, h1 k]
      simp).2
    exact sub_eq_zero.1 h5
  obtain ⟨δ, hδ, hδ'⟩ := ((eventually_hasSheets h hs hC hr hG hGs hGb hG0 hGU (fun k => by
    have h5 : ∀ᶠ a in 𝓝[C] 0, a ∈ C ∩ ball 0 (r k) :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 (hr k)))
    filter_upwards [h2 hε1 k, h3 (by simp) k, h5] with a ha1 ha2 ha
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    fin_cases j
    · refine (congrArg norm (hGU k a ha).2).trans_le ?_
      linarith [norm_nonneg a]
    · exact ha1
    · exact ha2) hinj).and
    (eventually_hasSheetSeries hρ hCδ hxy hx1 hx2 hy1 hy2 h4)).exists
  exact ⟨_, _, hδ, hδ'⟩

end BareCurves
