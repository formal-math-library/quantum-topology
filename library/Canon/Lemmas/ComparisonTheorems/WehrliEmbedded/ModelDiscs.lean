/-
The cap, the cup and the saddle in the solid cylinder are contractible.
-/
import Canon.Lemmas.BarNatan.LevelSurface
import Canon.Lemmas.BarNatan.SaddleSurface
import Mathlib.Analysis.Convex.Contractible

/-!
# The cap, the cup and the saddle are contractible

The cap over a circle is the image of a disc.  The cup is the reflected cap.  In the coordinates
`a = x + y` and `b = x - y` the saddle surface with the profile `σ` has the equation
`(1 + σ t) (1 - a ^ 2) = (1 - σ t) (1 - b ^ 2)`.  Both sides can be multiplied by any number between
zero and one, and the height can be changed without a change of the sign of `σ`.  So the saddle
shrinks to its middle point.

## Main results

* `ComparisonTheorems.WehrliEmbedded.contractibleSpace_cap`,
  `ComparisonTheorems.WehrliEmbedded.contractibleSpace_cup`,
  `ComparisonTheorems.WehrliEmbedded.contractibleSpace_saddle`.
-/

open Set Function BarNatan

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

section Cap

open LevelSurface

/-- A parametrisation of the cap by the disc. -/
def capMap (w : ℂ) : ℂ × ℝ :=
  (((√(capProfile ((1 - ‖w‖) / 2)) / ‖w‖ : ℝ) : ℂ) * w, (1 - ‖w‖) / 2)

/-- The profile of the cap ends at height `1 / 2`. -/
theorem capProfile_half : capProfile (1 / 2) = 0 := by
  rw [capProfile_of_ge (by norm_num), sub_self]

/-- The distance from the axis of a point of the cap. -/
theorem norm_fst_capMap (w : ℂ) : ‖(capMap w).1‖ = √(capProfile ((1 - ‖w‖) / 2)) := by
  rcases (norm_nonneg w).eq_or_lt with h | h
  · rw [capMap, ← h, sub_zero, capProfile_half]
    simp
  · rw [capMap, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ h.ne']

/-- The parametrisation of the cap is continuous. -/
theorem continuous_capMap : Continuous capMap := by
  have hc : Continuous fun w : ℂ => √(capProfile ((1 - ‖w‖) / 2)) :=
    Real.continuous_sqrt.comp (contDiff_capProfile.continuous.comp (by fun_prop))
  refine Continuous.prodMk (continuous_iff_continuousAt.2 fun w => ?_) (by fun_prop)
  by_cases hw : w = 0
  · subst hw
    have h0 := hc.tendsto 0
    rw [norm_zero, sub_zero, capProfile_half, Real.sqrt_zero] at h0
    have h1 : Filter.Tendsto (fun w => (capMap w).1) (nhds 0) (nhds 0) :=
      squeeze_zero_norm (fun w => (norm_fst_capMap w).le) h0
    show Filter.Tendsto (fun w => (capMap w).1) (nhds 0) (nhds (capMap 0).1)
    rwa [show (capMap 0).1 = 0 by simp [capMap]]
  · exact (Complex.continuous_ofReal.continuousAt.comp (hc.continuousAt.div
      continuous_norm.continuousAt (norm_ne_zero_iff.2 hw))).mul continuousAt_id

/-- The parametrisation is injective. -/
theorem injective_capMap : InjOn capMap (Metric.closedBall 0 1) := by
  intro v _ w _ h
  have h3 : ‖v‖ = ‖w‖ := by
    have h2 : (1 - ‖v‖) / 2 = (1 - ‖w‖) / 2 := congrArg Prod.snd h
    linarith
  by_cases h0 : w = 0
  · rw [h0, norm_zero, norm_eq_zero] at h3
    rw [h3, h0]
  · have h1 := congrArg Prod.fst h
    have h4 := norm_pos_iff.2 h0
    have h5 : 0 < √(capProfile ((1 - ‖w‖) / 2)) / ‖w‖ :=
      div_pos (Real.sqrt_pos.2 (capProfile_pos (by linarith))) h4
    simp only [capMap, h3] at h1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h5.ne') h1

/-- The image of the closed disc is the cap. -/
theorem image_capMap : capMap '' Metric.closedBall 0 1 = surface capProfile := by
  ext ⟨z, t⟩
  rw [mem_surface]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [mem_closedBall_zero_iff] at hw
    have h0 := norm_nonneg w
    have h1 : 0 ≤ capProfile ((1 - ‖w‖) / 2) := by
      rcases h0.eq_or_lt with h0 | h0
      · rw [← h0, sub_zero, capProfile_half]
      · exact (capProfile_pos (by linarith)).le
    have h2 := capProfile_le ((1 - ‖w‖) / 2)
    have h3 : ‖(capMap w).1‖ ^ 2 = capProfile ((1 - ‖w‖) / 2) := by
      rw [norm_fst_capMap, Real.sq_sqrt h1]
    exact ⟨⟨(sq_le_one_iff₀ (norm_nonneg _)).1 (h3.trans_le (by linarith)), by linarith,
      by linarith⟩, h3⟩
  · rintro ⟨⟨-, h0, h1⟩, h2⟩
    have ht : t ≤ 1 / 2 := by
      by_contra h
      rw [capProfile_of_ge (by linarith)] at h2
      linarith [sq_nonneg ‖z‖]
    rcases ht.eq_or_lt with rfl | ht
    · rw [capProfile_half, sq_eq_zero_iff, norm_eq_zero] at h2
      exact ⟨0, by simp, by simp [capMap, h2]⟩
    · have hz : 0 < ‖z‖ := (norm_nonneg z).lt_of_ne fun h => by
        have := capProfile_pos ht
        rw [← h2, ← h] at this
        norm_num at this
      have hw : ‖(((1 - 2 * t) / ‖z‖ : ℝ) : ℂ) * z‖ = 1 - 2 * t := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) hz.le),
          div_mul_cancel₀ _ hz.ne']
      refine ⟨(((1 - 2 * t) / ‖z‖ : ℝ) : ℂ) * z, mem_closedBall_zero_iff.2 (by rw [hw]; linarith),
        ?_⟩
      have ht' : (1 - (1 - 2 * t)) / 2 = t := by ring
      have hne : 1 - 2 * t ≠ 0 := by linarith
      simp only [capMap, hw, ht', ← h2, Real.sqrt_sq hz.le]
      refine Prod.ext ?_ rfl
      rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_div_cancel₀ hne, div_self hz.ne',
        Complex.ofReal_one, one_mul]

/-- **The cap is contractible.** -/
theorem contractibleSpace_cap : ContractibleSpace (surface capProfile) := by
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  have h := (Continuous.isClosedEmbedding (f := fun w : Metric.closedBall (0 : ℂ) 1 => capMap w)
    (continuous_capMap.comp continuous_subtype_val) (injOn_iff_injective.1 injective_capMap))
  have h1 : range (fun w : Metric.closedBall (0 : ℂ) 1 => capMap w) = surface capProfile := by
    rw [← image_capMap, image_eq_range]
  exact (h.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h1)).symm.contractibleSpace

/-- **The cup is contractible.** -/
theorem contractibleSpace_cup : ContractibleSpace (surface cupProfile) := by
  have h : ∀ {ρ σ : ℝ → ℝ}, (∀ t, ρ (1 - t) = σ t) → ∀ q : surface σ,
      (q.1.1, 1 - q.1.2) ∈ surface ρ := fun h q => by
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := mem_surface.1 q.2
    exact mem_surface.2 ⟨⟨h1, by linarith, by linarith⟩, by rw [h]; exact h4⟩
  have h1 : ∀ t, capProfile (1 - t) = cupProfile t := fun t => rfl
  have h2 : ∀ t, cupProfile (1 - t) = capProfile t := fun t => by
    rw [← h1, sub_sub_cancel]
  have := contractibleSpace_cap
  exact (show surface cupProfile ≃ₜ surface capProfile from
    { toFun := fun q => ⟨_, h h1 q⟩
      invFun := fun q => ⟨_, h h2 q⟩
      left_inv := fun q => Subtype.ext (Prod.ext rfl (sub_sub_cancel _ _))
      right_inv := fun q => Subtype.ext (Prod.ext rfl (sub_sub_cancel _ _))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }).contractibleSpace

end Cap

section Saddle

open SaddleSurface

/-- The equation of a saddle surface in the coordinates `x + y` and `x - y`. -/
theorem mem_saddleSurface_iff {σ : ℝ → ℝ} {q : ℂ × ℝ} (h : σ q.2 ^ 2 < 1) : q ∈ surface σ ↔
    (q.1.re + q.1.im) ^ 2 ≤ 1 ∧ (q.1.re - q.1.im) ^ 2 ≤ 1 ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧
      (1 + σ q.2) * (1 - (q.1.re + q.1.im) ^ 2) = (1 - σ q.2) * (1 - (q.1.re - q.1.im) ^ 2) := by
  obtain ⟨⟨x, y⟩, t⟩ := q
  obtain ⟨h1, h2⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h)
  have hn : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    ring
  rw [mem_surface, ← sq_le_one_iff₀ (norm_nonneg _), hn]
  simp only at h1 h2 ⊢
  constructor
  · rintro ⟨⟨h3, h4⟩, h5⟩
    refine ⟨?_, ?_, h4, by linarith⟩ <;> nlinarith
  · rintro ⟨h3, h4, h5, h6⟩
    exact ⟨⟨by nlinarith, h5⟩, by linarith⟩

/-- The number with the square `c` and the sign of `x`. -/
def signedRoot (x c : ℝ) : ℝ :=
  if 0 ≤ x then √c else -√c

/-- The square of the root with a sign. -/
theorem signedRoot_sq (x : ℝ) {c : ℝ} (hc : 0 ≤ c) : signedRoot x c ^ 2 = c := by
  unfold signedRoot
  split_ifs
  · exact Real.sq_sqrt hc
  · rw [neg_sq, Real.sq_sqrt hc]

/-- The root of `x ^ 2` with the sign of `x` is `x`. -/
theorem signedRoot_self_sq (x : ℝ) : signedRoot x (x ^ 2) = x := by
  rw [signedRoot, Real.sqrt_sq_eq_abs]
  split_ifs with h
  · exact abs_of_nonneg h
  · rw [abs_of_neg (not_le.1 h), neg_neg]

/-- The root is continuous if it is zero where the sign changes. -/
theorem continuous_signedRoot {Z : Type*} [TopologicalSpace Z] {f g : Z → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ z, f z = 0 → g z = 0) :
    Continuous fun z => signedRoot (f z) (g z) :=
  hg.sqrt.if_le hg.sqrt.neg continuous_const hf fun z hz => by
    rw [h z hz.symm, Real.sqrt_zero, neg_zero]

/-- **The saddle is contractible.** -/
theorem contractibleSpace_saddle : ContractibleSpace (surface saddleProfile) := by
  set σ := saddleProfile with hσe
  have hσ : Continuous σ := contDiff_saddleProfile.continuous
  have hs : ∀ t, 0 < 1 + σ t ∧ 0 < 1 - σ t := fun t => by
    have h := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (saddleProfile_sq_lt_one t))
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have h0 : σ (1 / 2) = 0 := by
    rw [hσe, saddleProfile_of_mem (by norm_num) (by norm_num), sub_self]
  have hneg : ∀ {t}, σ t ≤ 0 ↔ t ≤ 1 / 2 := fun {t} =>
    ⟨fun h => not_lt.1 fun h' => (saddleProfile_pos h').1.not_ge h, fun h =>
      h.eq_or_lt.elim (fun h => h ▸ h0.le) fun h => (saddleProfile_neg h).2.le⟩
  have hpos : ∀ {t}, 0 ≤ σ t ↔ 1 / 2 ≤ t := fun {t} =>
    ⟨fun h => not_lt.1 fun h' => (saddleProfile_neg h').2.not_ge h, fun h =>
      h.eq_or_lt.elim (fun h => h ▸ h0.ge) fun h => (saddleProfile_pos h).1.le⟩
  let a : surface σ → ℝ := fun q => q.1.1.re + q.1.1.im
  let b : surface σ → ℝ := fun q => q.1.1.re - q.1.1.im
  have hq : ∀ q : surface σ, a q ^ 2 ≤ 1 ∧ b q ^ 2 ≤ 1 ∧ q.1.2 ∈ Icc (0 : ℝ) 1 ∧
      (1 + σ q.1.2) * (1 - a q ^ 2) = (1 - σ q.1.2) * (1 - b q ^ 2) := fun q =>
    (mem_saddleSurface_iff (saddleProfile_sq_lt_one _)).1 q.2
  -- the new height, the new value of the two sides of the equation and the two new coordinates
  let T : unitInterval × surface σ → ℝ := fun p => (1 - p.1) * p.2.1.2 + p.1 / 2
  let m : unitInterval × surface σ → ℝ := fun p =>
    (1 - p.1) * (1 - min (a p.2 ^ 2) (b p.2 ^ 2)) + p.1
  let c : unitInterval × surface σ → ℝ := fun p => m p * min (1 + σ (T p)) (1 - σ (T p))
  let A : unitInterval × surface σ → ℝ := fun p => 1 - c p / (1 + σ (T p))
  let B : unitInterval × surface σ → ℝ := fun p => 1 - c p / (1 - σ (T p))
  have hT : Continuous T := by fun_prop
  have hσT : Continuous fun p => σ (T p) := hσ.comp hT
  have hc : Continuous c := by fun_prop
  have hA : Continuous A := continuous_const.sub (hc.div (by fun_prop) fun p => (hs _).1.ne')
  have hB : Continuous B := continuous_const.sub (hc.div (by fun_prop) fun p => (hs _).2.ne')
  have hm : ∀ p, 0 ≤ m p ∧ m p ≤ 1 := fun p => by
    have h1 : 0 ≤ min (a p.2 ^ 2) (b p.2 ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
    have h2 : min (a p.2 ^ 2) (b p.2 ^ 2) ≤ 1 := (min_le_left _ _).trans (hq p.2).1
    have h3 := p.1.2.1
    have h4 := p.1.2.2
    exact ⟨add_nonneg (mul_nonneg (by linarith) (by linarith)) h3, by simp only [m]; nlinarith⟩
  have hc0 : ∀ p, 0 ≤ c p ∧ c p ≤ 1 + σ (T p) ∧ c p ≤ 1 - σ (T p) := fun p => by
    have h1 : 0 ≤ min (1 + σ (T p)) (1 - σ (T p)) := (lt_min (hs _).1 (hs _).2).le
    have h2 : c p ≤ min (1 + σ (T p)) (1 - σ (T p)) := mul_le_of_le_one_left h1 (hm p).2
    exact ⟨mul_nonneg (hm p).1 h1, h2.trans (min_le_left _ _), h2.trans (min_le_right _ _)⟩
  have hA0 : ∀ p, 0 ≤ A p ∧ A p ≤ 1 := fun p =>
    ⟨sub_nonneg.2 ((div_le_one (hs _).1).2 (hc0 p).2.1),
      sub_le_self _ (div_nonneg (hc0 p).1 (hs _).1.le)⟩
  have hB0 : ∀ p, 0 ≤ B p ∧ B p ≤ 1 := fun p =>
    ⟨sub_nonneg.2 ((div_le_one (hs _).2).2 (hc0 p).2.2),
      sub_le_self _ (div_nonneg (hc0 p).1 (hs _).2.le)⟩
  have hAB : ∀ p, (1 + σ (T p)) * (1 - A p) = (1 - σ (T p)) * (1 - B p) := fun p => by
    simp only [A, B, sub_sub_cancel]
    rw [mul_div_cancel₀ _ (hs _).1.ne', mul_div_cancel₀ _ (hs _).2.ne']
  -- the smaller one of the two squares changes by the factor alone
  have hmin : ∀ p : unitInterval × surface σ, (σ p.2.1.2 ≤ 0 → A p = 1 - m p) ∧
      (0 ≤ σ p.2.1.2 → B p = 1 - m p) := fun p => by
    have h1 := p.1.2.1
    have h2 := p.1.2.2
    constructor <;> intro h
    · have h3 : σ (T p) ≤ 0 := by
        rw [hneg] at h ⊢
        simp only [T]
        nlinarith
      simp only [A, c]
      rw [min_eq_left (by linarith), mul_div_cancel_right₀ _ (hs _).1.ne']
    · have h3 : 0 ≤ σ (T p) := by
        rw [hpos] at h ⊢
        simp only [T]
        nlinarith
      simp only [B, c]
      rw [min_eq_right (by linarith), mul_div_cancel_right₀ _ (hs _).2.ne']
  let K : unitInterval × surface σ → ℂ × ℝ := fun p =>
    (((signedRoot (a p.2) (A p) + signedRoot (b p.2) (B p)) / 2 : ℝ) +
      ((signedRoot (a p.2) (A p) - signedRoot (b p.2) (B p)) / 2 : ℝ) * Complex.I, T p)
  have hKa : ∀ p, (K p).1.re + (K p).1.im = signedRoot (a p.2) (A p) := fun p => by
    simp [K]
    ring
  have hKb : ∀ p, (K p).1.re - (K p).1.im = signedRoot (b p.2) (B p) := fun p => by
    simp [K]
    ring
  have hKm : ∀ p, K p ∈ surface σ := fun p => by
    have h1 := p.1.2.1
    have h2 := p.1.2.2
    obtain ⟨-, -, h3, -⟩ := hq p.2
    rw [mem_saddleSurface_iff (saddleProfile_sq_lt_one _), hKa, hKb, signedRoot_sq _ (hA0 p).1,
      signedRoot_sq _ (hB0 p).1]
    exact ⟨(hA0 p).2, (hB0 p).2, ⟨by simp only [K, T]; nlinarith [h3.1], by
      simp only [K, T]; nlinarith [h3.2]⟩, hAB p⟩
  have hK : Continuous K := by
    have h1 := continuous_signedRoot (f := fun p => a p.2) (by fun_prop) hA fun p h => by
      have h1 := (hq p.2).2.2.2
      rw [h] at h1
      rw [(hmin p).1 (by nlinarith [sq_nonneg (b p.2), hs p.2.1.2])]
      simp [m, h, sq_nonneg]
    have h2 := continuous_signedRoot (f := fun p => b p.2) (by fun_prop) hB fun p h => by
      have h1 := (hq p.2).2.2.2
      rw [h] at h1
      rw [(hmin p).2 (by nlinarith [sq_nonneg (a p.2), hs p.2.1.2])]
      simp [m, h, sq_nonneg]
    simp only [K]
    fun_prop
  have hK0 : ∀ q, K (0, q) = q := fun q => by
    have hTq : T (0, q) = q.1.2 := by simp [T]
    have h1 : A (0, q) = a q ^ 2 ∧ B (0, q) = b q ^ 2 := by
      have h2 := hAB (0, q)
      have h3 := (hq q).2.2.2
      have h4 := hs q.1.2
      have h5 := (hq q).1
      have h6 := (hq q).2.1
      rw [hTq] at h2
      rcases le_total (σ q.1.2) 0 with h | h
      · have h7 : A (0, q) = a q ^ 2 := by
          rw [(hmin (0, q)).1 h]
          simp [m, show a q ^ 2 ≤ b q ^ 2 by nlinarith]
        exact ⟨h7, by rw [h7] at h2; nlinarith⟩
      · have h7 : B (0, q) = b q ^ 2 := by
          rw [(hmin (0, q)).2 h]
          simp [m, show b q ^ 2 ≤ a q ^ 2 by nlinarith]
        exact ⟨by rw [h7] at h2; nlinarith, h7⟩
    simp only [K, h1.1, h1.2, signedRoot_self_sq, hTq]
    refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp [a, b]
  have hK1 : ∀ q, K (1, q) = (0, 1 / 2) := fun q => by
    have hTq : T (1, q) = 1 / 2 := by simp [T]
    have hcq : c (1, q) = 1 := by simp only [c, hTq, h0]; simp [m]
    have h1 : A (1, q) = 0 := by simp only [A, hTq, h0, hcq]; simp
    have h2 : B (1, q) = 0 := by simp only [B, hTq, h0, hcq]; simp
    simp [K, hTq, h1, h2, signedRoot]
  exact (contractible_iff_id_nullhomotopic _).2 ⟨⟨(0, 1 / 2), (mem_surface_saddleProfile_half 0).2
    (by simp)⟩, ⟨{
      toFun := fun p => ⟨K p, hKm p⟩
      continuous_toFun := hK.subtype_mk _
      map_zero_left := fun q => Subtype.ext (hK0 q)
      map_one_left := fun q => Subtype.ext (hK1 q) }⟩⟩

end Saddle

end ComparisonTheorems.WehrliEmbedded
