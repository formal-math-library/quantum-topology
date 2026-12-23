/-
How the levels and the handles fill a band.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.BandMap

/-!
# How the levels and handles fill a band

The time of a band runs through all times on each line of levels, once each, and on each cocore
the handle runs through every radius once.

## Main results

* `BordismPresentation.Signature.IsFlowBand.exists_bandTime_eq`, `strictMonoOn_bandTime`.
* `BordismPresentation.Signature.IsFlowBand.strictMonoOn_radial`, `exists_radial_eq`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric
open Canon
open Canon.RokhlinTrace
open Canon.FlowHandle (boxExtend)

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace BordismPresentation.Signature

variable {X : Type} {φ : ℝ → X → X}
  {Y Y' : BordismB.ClosedOrientedManifold 3} {κ : Y.carrier → X} {κ' : Y'.carrier → X}
  {J : Type} {c : J → ℂ × ℂ → X} [Nonempty Y.carrier] [Nonempty Y'.carrier]
  {C M : ℝ} {S : ℝ × Y.carrier → ℝ} {D : J → ℂ × ℂ → ℝ}

open IsFlowBand (cores)

/-- The handle on a cocore is the dilated cocore. -/
theorem bandHandle_cocore (c : ℂ × ℂ → X) (D : ℂ × ℂ → ℝ) (y : ℂ) :
    bandHandle φ c D (0, y) = boxExtend φ c (0, Real.exp (D (0, y)) • y) := by
  simp [bandHandle, squeezedPoint]

/-- The axis of a handle in the model coordinates. -/
theorem handleTube_radial {r : ℝ} (hr : 0 < r) (z : Circle) :
    handleTube ((r : ℂ) * z, 0) = ((z, 0), -r ^ 2) := by
  refine Prod.ext (Prod.ext (circleDir_mul hr z) ?_) ?_
  · simp [handleTube]
  · simp [handleTube, Circle.norm_coe, abs_of_pos hr]

namespace IsBandTime

variable (hS : IsBandTime φ κ κ' c C M S D)
include hS

/-- The time increases along each line of levels. -/
theorem strictMonoOn_bandTime (y : Y.carrier) :
    StrictMonoOn (fun T => S (T, y)) {T | (T, y) ∈ bandDomain φ κ c} := by
  have hconv : Convex ℝ {T : ℝ | (T, y) ∈ bandDomain φ κ c} := by
    by_cases hy : y ∈ cores φ κ c
    · have e : {T : ℝ | (T, y) ∈ bandDomain φ κ c} = Iio 0 := Set.ext fun T =>
        ⟨fun hT : T < 0 ∨ y ∉ cores φ κ c => hT.resolve_right (not_not.2 hy), fun hT => .inl hT⟩
      exact e ▸ convex_Iio 0
    · have e : {T : ℝ | (T, y) ∈ bandDomain φ κ c} = univ :=
        eq_univ_of_forall fun T => .inr hy
      exact e ▸ convex_univ
  refine strictMonoOn_of_deriv_pos hconv (fun T hT => ?_) fun T hT => ?_
  · obtain ⟨d, -, hd⟩ := hS.deriv_pos (T, y) hT
    exact hd.continuousAt.continuousWithinAt
  · obtain ⟨d, hpos, hd⟩ := hS.deriv_pos (T, y) (interior_subset hT :)
    exact hd.deriv ▸ hpos

/-- The time takes every value on each line of levels. -/
theorem exists_bandTime_eq (y : Y.carrier) (s : ℝ) :
    ∃ T, (T, y) ∈ bandDomain φ κ c ∧ S (T, y) = s := by
  have hM := hS.two_le
  set T₀ := min (-M) s
  have h₀ : S (T₀, y) ≤ s := (hS.low T₀ y (min_le_left _ _)).trans_le (min_le_right _ _)
  have hneg : T₀ < 0 := (min_le_left _ _).trans_lt (by linarith)
  have key : ∀ T₁, T₀ ≤ T₁ → (∀ T ∈ Icc T₀ T₁, (T, y) ∈ bandDomain φ κ c) →
      s ≤ S (T₁, y) → ∃ T, (T, y) ∈ bandDomain φ κ c ∧ S (T, y) = s := fun T₁ hle hdom hs => by
    obtain ⟨T, hT, he⟩ := intermediate_value_Icc hle (f := fun T => S (T, y)) (fun T hT => by
      obtain ⟨d, -, hd⟩ := hS.deriv_pos (T, y) (hdom T hT)
      exact hd.continuousAt.continuousWithinAt) ⟨h₀, hs⟩
    exact ⟨T, hdom T hT, he⟩
  by_cases hy : y ∈ cores φ κ c
  · obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hy
    set t := (sideCoord φ κ (c j) (z, 0)).1
    have hlim : Tendsto (fun r : ℝ => ((r : ℂ) * (z : ℂ), (0 : ℂ))) (𝓝 0) (𝓝 (0 : ℂ × ℂ)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h1 : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), D j ((r : ℂ) * (z : ℂ), 0) = 0 :=
      (hlim.eventually (hS.eventually_zero j)).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < min (Real.exp (t - s)) (√(-T₀)) :=
      (gt_mem_nhds (lt_min (Real.exp_pos _) (Real.sqrt_pos.2 (by linarith)))).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨r, ⟨hD, hlt⟩, hr⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    have hr : 0 < r := hr
    have hr2 : r ^ 2 < -T₀ := by
      rw [← Real.sq_sqrt (show (0 : ℝ) ≤ -T₀ by linarith)]
      exact pow_lt_pow_left₀ (hlt.trans_le (min_le_right _ _)) hr.le two_ne_zero
    have he := hS.handle_eq j ((r : ℂ) * (z : ℂ), 0)
      (mul_ne_zero (by simpa using hr.ne') (Circle.coe_ne_zero z))
    have hnorm : ‖(r : ℂ) * (z : ℂ)‖ = r := by simp [Circle.norm_coe, abs_of_pos hr]
    simp only [handleTube_radial hr, hD, add_zero, hnorm] at he
    refine key (-r ^ 2) (by linarith) (fun T hT => .inl (hT.2.trans_lt ?_)) ?_
    · linarith [pow_pos hr 2]
    · rw [he]
      have := (Real.log_lt_log hr (hlt.trans_le (min_le_left _ _))).le
      rw [Real.log_exp] at this
      linarith
  · refine key (max (s - (exitTime φ κ κ' y + C)) M)
      (((min_le_left _ _).trans (by linarith)).trans (le_max_right _ _)) (fun T _ => .inr hy) ?_
    rw [hS.high _ y hy (le_max_right _ _)]
    linarith [le_max_left (s - (exitTime φ κ κ' y + C)) M]

/-- On a cocore the radius increases. -/
theorem strictMonoOn_radial (j : J) (v : Circle) :
    StrictMonoOn (fun r : ℝ => Real.exp (D j (0, r • (v : ℂ))) * r) (Ici 0) := by
  have hc : Continuous fun r : ℝ => D j (0, r • (v : ℂ)) :=
    (hS.contDiff j).continuous.comp (by fun_prop)
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (hc.rexp.mul continuous_id).continuousOn
    fun r hr => ?_
  rw [interior_Ici] at hr
  obtain ⟨d, hd, hpos⟩ := hS.cocore_deriv j v r hr
  have hd' : HasDerivAt (fun r : ℝ => Real.exp (D j (0, r • (v : ℂ))) * r)
      (Real.exp (D j (0, r • (v : ℂ))) * d * r + Real.exp (D j (0, r • (v : ℂ))) * 1) r :=
    hd.exp.mul (hasDerivAt_id' r)
  rw [hd'.deriv]
  nlinarith [Real.exp_pos (D j (0, r • (v : ℂ))),
    mul_pos (Real.exp_pos (D j (0, r • (v : ℂ)))) hpos]

/-- On a cocore every radius is reached. -/
theorem exists_radial_eq (j : J) (v : Circle) {a : ℝ} (ha : 0 ≤ a) :
    ∃ r : ℝ, 0 ≤ r ∧ Real.exp (D j (0, r • (v : ℂ))) * r = a := by
  have hc : Continuous fun r : ℝ => Real.exp (D j (0, r • (v : ℂ))) * r :=
    ((hS.contDiff j).continuous.comp (by fun_prop : Continuous fun r : ℝ =>
      ((0 : ℂ), r • (v : ℂ)))).rexp.mul continuous_id
  set b := (cofootCoord φ κ' (c j) (v, 0)).1
  set u := max M (Real.log (a + 1) - C - b)
  have hu : 0 < u := lt_max_of_lt_left (by linarith [hS.two_le])
  have hr : 0 < √u := Real.sqrt_pos.2 hu
  have hge : a ≤ Real.exp (D j (0, √u • (v : ℂ))) * √u := by
    have e : Real.exp (u + C + b - Real.log √u) * √u = Real.exp (u + C + b) := by
      rw [Real.exp_sub, Real.exp_log hr, div_mul_cancel₀ _ hr.ne']
    rw [hS.cocore_high j v √u hr (by rw [Real.sq_sqrt hu.le]; exact le_max_left _ _),
      Real.sq_sqrt hu.le, e]
    have : Real.log (a + 1) ≤ u + C + b := by linarith [le_max_right M (Real.log (a + 1) - C - b)]
    linarith [(Real.log_le_iff_le_exp (by linarith)).1 this]
  obtain ⟨r, hr', he⟩ := intermediate_value_Icc hr.le hc.continuousOn
    (show a ∈ Icc (Real.exp (D j (0, (0 : ℝ) • (v : ℂ))) * 0) _ from ⟨by simpa using ha, hge⟩)
  exact ⟨r, hr'.1, he⟩

end IsBandTime

end BordismPresentation.Signature

end
