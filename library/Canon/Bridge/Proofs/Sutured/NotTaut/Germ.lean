/-
A height with the germ of the boundary height and the sides of a straight sided height.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.Blend
import Canon.Bridge.Proofs.Sutured.NotTaut.CoordinateBands
import Canon.Bridge.Proofs.Sutured.NotTaut.RaisedLevel
import Canon.Bridge.Proofs.Sutured.NotTaut.Straighten
import Canon.Lemmas.Sutured.CornerCoordinates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The germ of the boundary height

A straight sided height is squashed into `(-1, 1)` and mixed with the boundary height by a cutoff
of the depth.  In small depth both have the sign of the coordinate across the annuli, so the
mixture has the sides of the sided height, and its zeros are not critical.

## Main results

* `Sutured.NotTaut.exists_pos_collarHeight`: the sign of the collar height in small depth.
* `Sutured.NotTaut.exists_germHeight`: the mixture.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Sutured.NotTaut

attribute [local instance] boundaryCharts isManifold_boundaryCharts

/-- In small depth the collar height has the sign of the coordinate, and at the coordinate zero it
increases with it. -/
theorem exists_pos_collarHeight : ∃ k > 0, ∀ r : ℝ, 0 ≤ r → r < k →
    (∀ t, 0 < t → 0 < collarHeight (r, t)) ∧ (∀ t, t < 0 → collarHeight (r, t) < 0) ∧
      collarHeight (r, 0) = 0 ∧ r < deriv Profile.rise 0 := by
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)).exists_isMinOn
    ⟨0, by norm_num, by norm_num⟩
    (Profile.contDiff_rise.continuous_deriv (by simp)).continuousOn
  have hm : 0 < deriv Profile.rise t₀ :=
    Profile.deriv_rise_pos (by linarith [ht₀.1]) (by linarith [ht₀.2])
  have hlin : ∀ t ∈ Icc (0 : ℝ) (1 / 2), deriv Profile.rise t₀ * t ≤ Profile.rise t :=
      fun t ht => by
    have h := (convex_Icc (0 : ℝ) (1 / 2)).mul_sub_le_image_sub_of_le_deriv
      Profile.contDiff_rise.continuous.continuousOn
      (Profile.contDiff_rise.differentiable (by simp)).differentiableOn
      (C := deriv Profile.rise t₀) (fun s hs => hmin (interior_subset hs)) 0 (by norm_num) t ht ht.1
    rwa [sub_zero, Profile.rise_zero, sub_zero] at h
  have h0 : deriv Profile.rise t₀ ≤ deriv Profile.rise 0 := hmin (by norm_num)
  refine ⟨deriv Profile.rise t₀ / 2, by linarith, fun r hr0 hr => ?_⟩
  have hpos : ∀ t, 0 < t → 0 < collarHeight (r, t) := fun t ht => by
    rw [collarHeight, sub_pos]
    rcases le_or_gt t (1 / 2) with h | h
    · have hs : Profile.slope t ≤ t := div_le_self ht.le (by
        nlinarith [pow_nonneg (sq_nonneg t) 2])
      calc r * Profile.slope t ≤ r * t := mul_le_mul_of_nonneg_left hs hr0
        _ < deriv Profile.rise t₀ * t := mul_lt_mul_of_pos_right (by linarith) ht
        _ ≤ Profile.rise t := hlin t ⟨ht.le, h⟩
    · calc r * Profile.slope t ≤ r :=
            mul_le_of_le_one_right hr0 (abs_le.1 (Profile.abs_slope_le t)).2
        _ < deriv Profile.rise t₀ * (1 / 2) := by linarith
        _ ≤ Profile.rise (1 / 2) := hlin _ ⟨by norm_num, le_rfl⟩
        _ ≤ Profile.rise t := Profile.monotone_rise h.le
  refine ⟨hpos, fun t ht => ?_, by simp [collarHeight, Profile.rise_zero, Profile.slope],
    by linarith⟩
  have h := hpos (-t) (neg_pos.2 ht)
  have hs : Profile.slope (-t) = -Profile.slope t := by
    rw [Profile.slope, Profile.slope, neg_div, Even.neg_pow (by decide) t]
  rw [collarHeight, rise_neg, hs] at h
  rw [collarHeight]
  linarith

/-- The squashed line. -/
def squash (s : ℝ) : ℝ := 2 / π * Real.arctan s

theorem squash_mem (s : ℝ) : squash s ∈ Ioo (-1 : ℝ) 1 := by
  have hπ := Real.pi_pos
  have h1 := Real.neg_pi_div_two_lt_arctan s
  have h2 := Real.arctan_lt_pi_div_two s
  have h : squash s = Real.arctan s / (π / 2) := by
    rw [squash]
    field_simp
  rw [h, mem_Ioo, lt_div_iff₀ (by positivity), div_lt_one (by positivity)]
  constructor <;> linarith

theorem squash_pos {s : ℝ} (h : 0 < s) : 0 < squash s := by
  have := Real.arctan_strictMono h
  rw [Real.arctan_zero] at this
  exact mul_pos (by positivity) this

theorem squash_neg {s : ℝ} (h : s < 0) : squash s < 0 := by
  have := Real.arctan_strictMono h
  rw [Real.arctan_zero] at this
  exact mul_neg_of_pos_of_neg (by positivity) this

theorem squash_zero : squash 0 = 0 := by rw [squash, Real.arctan_zero, mul_zero]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M}
  {T : (𝓡∂ 3).boundary M → ℝ} {G : M → ℝ}

/-- **The germ height.**  A straight sided height gives a height with values strictly between `-1`
and `1` in the interior, with the same sides and no critical zero, that near the boundary is the
given boundary height. -/
theorem exists_germHeight (hγ : γ.IsBalanced) {f : M → ℝ} {δ : ℝ} (hδ : 0 < δ) (hc : IsCollar c)
    (hT : IsCoordinate γ T)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (hfc : ∀ r y, halfLineCoord r < δ → f (c (r, y)) = collarHeight (halfLineCoord r, T y))
    (hfI : ∀ q ∈ (𝓡∂ 3).interior M, f q ∈ Ioo (-1 : ℝ) 1)
    (hG : IsSidedHeight γ G) (hGs : IsStraight c G fun y => Profile.rise (T y)) :
    ∃ g : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g ∧
      (∀ᶠ q in 𝓝ˢ ((𝓡∂ 3).boundary M), g q = f q) ∧
      (∀ q ∈ (𝓡∂ 3).interior M, g q ∈ Ioo (-1 : ℝ) 1) ∧
      (∀ q, g q = 0 → mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q ≠ 0) ∧
      ∀ q, (g q < 0 ↔ G q < 0) ∧ (0 < g q ↔ 0 < G q) := by
  obtain ⟨δ₁, hδ₁, hGc⟩ := hGs
  obtain ⟨k, hk, hsgn⟩ := exists_pos_collarHeight
  set b := min (min δ δ₁) (min k 1) / 2
  have hm : 0 < min (min δ δ₁) (min k 1) := lt_min (lt_min hδ hδ₁) (lt_min hk one_pos)
  have hb : 0 < b := half_pos hm
  have hab : b / 2 < b := half_lt_self hb
  have hb' : b < min (min δ δ₁) (min k 1) := half_lt_self hm
  obtain ⟨⟨hbδ, hbδ₁⟩, hbk, hb1⟩ : (b < δ ∧ b < δ₁) ∧ b < k ∧ b < 1 := by
    simpa only [lt_min_iff] using hb'
  let θ : M → ℝ := fun q => cutoff (b / 2) b (depth c q)
  let g : M → ℝ := fun q => θ q * f q + (1 - θ q) * squash (G q)
  have hθs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ θ := contDiff_cutoff.contMDiff.comp hc.contMDiff_depth
  have hsqd : ContDiff ℝ ∞ squash := contDiff_const.mul Real.contDiff_arctan
  have hgs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g :=
    (hθs.mul hf).add ((contMDiff_const.sub hθs).mul (hsqd.contMDiff.comp hG.contMDiff))
  -- in small depth
  have hnear : ∀ q, depth c q ≤ b → ∃ (z : EuclideanHalfSpace 1) (y : (𝓡∂ 3).boundary M),
      c (z, y) = q ∧ halfLineCoord z ≤ b ∧ G q = Profile.rise (T y) ∧
        f q = collarHeight (halfLineCoord z, T y) := fun q hq => by
    obtain ⟨⟨z, y⟩, rfl, hz⟩ := hc.exists_eq_of_depth_le (hq.trans hb1.le)
    exact ⟨z, y, rfl, hz.le.trans hq, hGc _ ((hz.le.trans hq).trans_lt hbδ₁),
      hfc z y ((hz.le.trans hq).trans_lt hbδ)⟩
  have hside : ∀ q, (G q < 0 → g q < 0) ∧ (G q = 0 → g q = 0) ∧ (0 < G q → 0 < g q) := fun q => by
    have hθ := cutoff_mem (a := b / 2) (b := b) (depth c q)
    rcases eq_or_lt_of_le hθ.1 with h0 | h0
    · have hg : g q = squash (G q) := by simp [g, θ, ← h0]
      rw [hg]
      exact ⟨squash_neg, fun h => h ▸ squash_zero, squash_pos⟩
    obtain ⟨z, y, rfl, hz, hGy, hfy⟩ := hnear q (le_of_lt (not_le.1 fun h =>
      h0.ne' (cutoff_of_ge hab h)))
    obtain ⟨hp, hn, hzero, -⟩ := hsgn _ (halfLineCoord_nonneg z) (hz.trans_lt hbk)
    have hw : 0 ≤ 1 - θ (c (z, y)) := sub_nonneg.2 hθ.2
    show (G (c (z, y)) < 0 → θ _ * f _ + (1 - θ _) * squash (G _) < 0) ∧
      (G (c (z, y)) = 0 → θ _ * f _ + (1 - θ _) * squash (G _) = 0) ∧
        (0 < G (c (z, y)) → 0 < θ _ * f _ + (1 - θ _) * squash (G _))
    rw [hfy, hGy]
    rcases lt_trichotomy (T y) 0 with ht | ht | ht
    · have hr : Profile.rise (T y) < 0 := not_le.1 fun h => ht.not_ge (rise_nonneg_iff.1 h)
      refine ⟨fun _ => add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h0 (hn _ ht))
        (mul_nonpos_of_nonneg_of_nonpos hw (squash_neg hr).le), fun h => absurd h hr.ne,
        fun h => absurd h hr.not_gt⟩
    · rw [ht, hzero, Profile.rise_zero, squash_zero]
      simp
    · have hr := rise_pos ht
      refine ⟨fun h => absurd h hr.not_gt, fun h => absurd h hr.ne',
        fun _ => add_pos_of_pos_of_nonneg (mul_pos h0 (hp _ ht))
          (mul_nonneg hw (squash_pos hr).le)⟩
  have hzero : ∀ q, g q = 0 → G q = 0 := fun q h => by
    rcases lt_trichotomy (G q) 0 with hq | hq | hq
    · exact absurd h ((hside q).1 hq).ne
    · exact hq
    · exact absurd h ((hside q).2.2 hq).ne'
  refine ⟨g, hgs, ?_, fun q hq => ?_, fun q hq h0 => ?_, fun q => ?_⟩
  · refine eventually_of_mem ((isOpen_lt hc.contMDiff_depth.continuous
      continuous_const).mem_nhdsSet.2 fun q hq => ?_ : {q | depth c q < b / 2} ∈ _) fun q hq => ?_
    · show depth c q < b / 2
      rw [(hc.depth_eq_zero_iff q).2 hq]
      positivity
    · simp [g, θ, cutoff_of_le hab (le_of_lt hq)]
  · have hθ := cutoff_mem (a := b / 2) (b := b) (depth c q)
    exact convex_Ioo (-1 : ℝ) 1 (hfI q hq) (squash_mem (G q)) hθ.1 (sub_nonneg.2 hθ.2)
      (add_sub_cancel _ _)
  · have hG0 := hzero q hq
    rcases lt_or_ge b (depth c q) with hdeep | hshallow
    · have hev : g =ᶠ[𝓝 q] squash ∘ G := by
        filter_upwards [(isOpen_lt continuous_const hc.contMDiff_depth.continuous).mem_nhds hdeep]
          with r hr
        simp [g, θ, cutoff_of_ge hab (le_of_lt hr)]
      obtain ⟨v, -, hv⟩ := hG.regular q hG0
      have hd := (((Real.hasDerivAt_arctan (G q)).const_mul (2 / π)).hasFDerivAt.hasMFDerivAt.comp q
        ((hG.contMDiff q).mdifferentiableAt (by simp)).hasMFDerivAt)
      have h := DFunLike.congr_fun
        ((hd.congr_of_eventuallyEq hev).mfderiv.symm.trans h0) v
      change (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G q v) *
        (2 / π * (1 / (1 + G q ^ 2))) = 0 at h
      exact hv ((mul_eq_zero.1 h).resolve_right (by positivity))
    obtain ⟨z, y, rfl, hz, hGy, -⟩ := hnear q hshallow
    have hTy : T y = 0 := le_antisymm
      (not_lt.1 fun h => (rise_pos h).ne' (hGy.symm.trans hG0))
      (rise_nonneg_iff.1 (le_of_eq (hGy.symm.trans hG0).symm))
    obtain ⟨-, -, -, hr⟩ := hsgn _ (halfLineCoord_nonneg z) (hz.trans_lt hbk)
    set r := halfLineCoord z with hrdef
    set s := cutoff (b / 2) b r
    let ψ : ℝ → ℝ := fun t => s * collarHeight (r, t) + (1 - s) * squash (Profile.rise t)
    have hψ : HasDerivAt ψ (s * (deriv Profile.rise 0 - r) +
        (1 - s) * (2 / π * deriv Profile.rise 0)) 0 := by
      have hr0 := (Profile.hasDerivAt_rise 0).deriv ▸ Profile.hasDerivAt_rise 0
      have hsl : HasDerivAt Profile.slope 1 0 := (Profile.hasDerivAt_slope 0).congr_deriv (by simp)
      have hsq : HasDerivAt squash (2 / π) (Profile.rise 0) := by
        rw [Profile.rise_zero]
        show HasDerivAt (fun u : ℝ => 2 / π * Real.arctan u) (2 / π) 0
        simpa using (Real.hasDerivAt_arctan 0).const_mul (2 / π)
      refine (((hr0.sub (hsl.const_mul r)).const_mul s).add
        ((hsq.comp 0 hr0).const_mul (1 - s))).congr_deriv ?_
      ring
    have hpos : 0 < s * (deriv Profile.rise 0 - r) + (1 - s) * (2 / π * deriv Profile.rise 0) := by
      obtain ⟨hs0, hs1⟩ := cutoff_mem (a := b / 2) (b := b) r
      have hd0 : 0 < deriv Profile.rise 0 := Profile.deriv_rise_pos (by norm_num) (by norm_num)
      rcases eq_or_lt_of_le hs0 with h | h
      · rw [show s = 0 from h.symm, zero_mul, zero_add, sub_zero, one_mul]
        positivity
      · exact add_pos_of_pos_of_nonneg (mul_pos h (by linarith))
          (mul_nonneg (sub_nonneg.2 hs1) (by positivity))
    have hψy : HasDerivAt ψ (s * (deriv Profile.rise 0 - r) +
        (1 - s) * (2 / π * deriv Profile.rise 0)) (T y) := by
      rw [hTy]
      exact hψ
    have hslice : (fun y' => g (c (z, y'))) = ψ ∘ T := funext fun y' => by
      have hdepth : depth c (c (z, y')) = r := hc.depth_apply (hz.trans hb1.le)
      simp only [g, θ, ψ, comp_apply, hdepth, hfc z y' (hz.trans_lt hbδ),
        hGc (z, y') (hz.trans_lt hbδ₁)]
      rfl
    obtain ⟨w, hw⟩ : ∃ w, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) T y w ≠ (0 : ℝ) := by
      by_contra! hall
      exact hT.mfderiv_ne_zero hγ (by rw [hTy]; norm_num) (ContinuousLinearMap.ext hall)
    have h := hc.mfderiv_slice hgs (z, y) w
    have hcomp := mfderiv_comp_apply (g := g) (f := c) (z, y) ((hgs _).mdifferentiableAt (by simp))
      ((hc.isLocalDiffeomorph.contMDiff _).mdifferentiableAt (by simp))
      ((0, w) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))
    rw [h0] at hcomp
    rw [show (fun y' => g (c ((z, y).1, y'))) = ψ ∘ T from hslice,
      (hψy.hasFDerivAt.hasMFDerivAt.comp y
        ((hT.contMDiff y).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv] at h
    have h' := hcomp.symm.trans h
    change (0 : ℝ) = (show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) T y w) * _ at h'
    exact hw ((mul_eq_zero.1 h'.symm).resolve_right hpos.ne')
  · obtain ⟨hn, hz, hp⟩ := hside q
    rcases lt_trichotomy (G q) 0 with h | h | h
    · exact ⟨iff_of_true (hn h) h, iff_of_false (hn h).not_gt h.not_gt⟩
    · exact ⟨iff_of_false (hz h).not_lt h.not_lt, iff_of_false (hz h).not_gt h.not_gt⟩
    · exact ⟨iff_of_false (hp h).not_gt h.not_gt, iff_of_true (hp h) h⟩

end Sutured.NotTaut
