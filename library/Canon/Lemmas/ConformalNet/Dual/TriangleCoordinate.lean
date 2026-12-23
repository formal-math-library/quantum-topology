/-
The coordinate change of the triangle identity.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleBuild
import Canon.Lemmas.ConformalNet.Dual.UnitCollapse

/-!
# The coordinate change of the triangle identity

In the triangle identity on the evaluation the outer boundary of the glued annulus, in the
coordinate of its vacuum circle, is the circle of the composite sector read through the collapse
of the lower point and the diffeomorphism that straightens the annulus. The two readings differ
by one diffeomorphism of the circle.

## Main results

* `ConformalNet.IsPadCollapse.exists_inverse`: the inverse of a collapse.
* `ConformalNet.exists_triangleCoordinate`: the diffeomorphism.
-/

open Set Filter
open scoped ContDiff Topology NNReal

noncomputable section

namespace ConformalNet

/-- The inverse of a collapse, on the whole line. -/
theorem IsPadCollapse.exists_inverse {a b : ℝ≥0} {c : ℝ → ℝ} (hc : IsPadCollapse a b c) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ x, 0 < deriv k x) ∧ (∀ x, k (c x) = x) ∧
      ∀ x, c (k x) = x := by
  have hsurj : Function.Surjective c := fun y => by
    have h₁ : c (min (y - a) (-1 - a)) ≤ y := by
      rw [hc.apply_of_le _ (min_le_right _ _)]
      linarith [min_le_left (y - (a : ℝ)) (-1 - a)]
    have h₂ : y ≤ c (max (y + b) (1 + b)) := by
      rw [hc.apply_of_ge _ (le_max_right _ _)]
      linarith [le_max_left (y + (b : ℝ)) (1 + b)]
    have hle : min (y - (a : ℝ)) (-1 - a) ≤ max (y + (b : ℝ)) (1 + b) :=
      ((min_le_left _ _).trans (by linarith [a.coe_nonneg, b.coe_nonneg])).trans (le_max_left _ _)
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc hle hc.contDiff.continuous.continuousOn ⟨h₁, h₂⟩
    exact ⟨t, ht⟩
  let e : ℝ ≃ₜ ℝ := (hc.strictMono.orderIsoOfSurjective c hsurj).toHomeomorph
  have hr : ∀ t, c (e.symm t) = t := fun t => e.apply_symm_apply t
  have hd : ∀ t, HasDerivAt c (deriv c t) t := fun t =>
    (hc.contDiff.differentiable (by simp) t).hasDerivAt
  have hs : ContDiff ℝ ∞ e.symm :=
    e.contDiff_symm_deriv (fun t => (hc.deriv_pos t).ne') hd hc.contDiff
  refine ⟨e.symm, hs, fun t => ?_, fun t => e.symm_apply_apply t, hr⟩
  have h := (hd (e.symm t)).comp t (hs.differentiable (by simp) t).hasDerivAt
  rw [show c ∘ e.symm = id from funext hr] at h
  have := h.unique (hasDerivAt_id t)
  nlinarith [hc.deriv_pos (e.symm t)]

/-- **The coordinate change of the triangle identity.** `D` straightens the annulus and `c` is a
collapse of the white segment. The upper half is halved and straightened, the arc around the
lower point, read through the two copies of `c`, is stretched by `3`, and the two copies of the lower white part, which `c` collapses,
are halved and straightened; in the coordinate of the outer boundary these are one
diffeomorphism of the circle. -/
theorem exists_triangleCoordinate {D : ℝ → ℝ} (hD : IsCircleDiffeo D)
    (hDa : ∀ t, 7 / 6 ≤ t → t ≤ 17 / 6 → D t = 2 * t - 4) {c : ℝ → ℝ}
    (hc : IsPadCollapse unitGap 0 c) :
    ∃ Ψ : ℝ → ℝ, IsCircleDiffeo Ψ ∧
      (∀ y ∈ Icc (0 : ℝ) (1 / 3), Ψ (2 - c (-y)) = 3 * y + 2) ∧
      (∀ y ∈ Icc (-(1 / 3) : ℝ) 0, Ψ (2 + c y) = 3 * y + 2) ∧
      (∀ v ∈ Icc (-1 : ℝ) 1, Ψ v = 3 * D (v / 2) + 6) ∧
      (∀ y ∈ Icc (-(1 / 3) : ℝ) 1, Ψ (2 - c (-y - 2 / 3)) = 3 * D (y / 2 - 1) + 10) ∧
      ∀ y ∈ Icc (-1 : ℝ) (1 / 3), Ψ (2 + c (y - 2 / 3)) = 3 * D (y / 2 + 1) + 6 := by
  obtain ⟨k, hks, hkd, hkc, hck⟩ := hc.exists_inverse
  obtain ⟨ε, hε, hcε⟩ := hc.eq_self_near
  have hk₀ : ∀ x, |x| < ε → k x = x := fun x hx => by
    conv_lhs => rw [← hcε x hx]
    exact hkc x
  have hc₀ : c 0 = 0 := hcε 0 (by rwa [abs_zero])
  have hk₁ : ∀ x, x ≤ -1 → k x = x - 2 / 3 := fun x hx => by
    have e := hkc (x - 2 / 3)
    rw [hc.apply_of_le _ (by rw [coe_unitGap]; linarith), coe_unitGap, sub_add_cancel] at e
    exact e
  have hk₁' : ∀ x, x < -1 → deriv k x = 1 := fun x hx => by
    have he : k =ᶠ[𝓝 x] fun y => y - 2 / 3 := by
      filter_upwards [eventually_lt_nhds hx] with y hy
      exact hk₁ y hy.le
    rw [he.deriv_eq, deriv_sub_const, deriv_id'']
  let g : ℝ → ℝ := fun v => k (v - 6) / 2 + 16 / 3 + (8 / 3 - k (2 - v) / 2) - (v / 2 + 2)
  have hgd : ∀ v, HasDerivAt g (deriv k (v - 6) / 2 + deriv k (2 - v) / 2 - 1 / 2) v := fun v => by
    have hk : ∀ x, HasDerivAt k (deriv k x) x := fun x =>
      (hks.differentiable (by simp) x).hasDerivAt
    have h₁ := ((hk (v - 6)).comp v ((hasDerivAt_id' v).sub_const 6)).div_const 2
    have h₂ := ((hk (2 - v)).comp v ((hasDerivAt_id' v).const_sub 2)).div_const 2
    have h := ((h₁.add_const (16 / 3)).add (h₂.const_sub (8 / 3))).sub
      (((hasDerivAt_id' v).div_const 2).add_const 2)
    refine h.congr_deriv ?_
    ring
  have hgpos : ∀ v, 0 < deriv k (v - 6) / 2 + deriv k (2 - v) / 2 - 1 / 2 := fun v => by
    rcases lt_or_ge v 5 with h | h
    · rw [hk₁' (v - 6) (by linarith)]
      linarith [hkd (2 - v)]
    · rw [hk₁' (2 - v) (by linarith)]
      linarith [hkd (v - 6)]
  have hg₁ : ∀ v, v ≤ 5 → g v = 8 / 3 - k (2 - v) / 2 := fun v hv => by
    show k (v - 6) / 2 + 16 / 3 + (8 / 3 - k (2 - v) / 2) - (v / 2 + 2) = _
    rw [hk₁ (v - 6) (by linarith)]
    ring
  have hg₂ : ∀ v, 3 ≤ v → g v = k (v - 6) / 2 + 16 / 3 := fun v hv => by
    show k (v - 6) / 2 + 16 / 3 + (8 / 3 - k (2 - v) / 2) - (v / 2 + 2) = _
    rw [hk₁ (2 - v) (by linarith)]
    ring
  let f : ℝ → ℝ := fun v => 3 * (D (g v) - 2) + 4
  have hfs : ContDiff ℝ ∞ f :=
    (contDiff_const.mul ((hD.contDiff.comp ((((hks.comp (contDiff_id.sub contDiff_const)).div_const
      2).add contDiff_const).add (contDiff_const.sub ((hks.comp (contDiff_const.sub
        contDiff_id)).div_const 2)) |>.sub ((contDiff_id.div_const 2).add contDiff_const))).sub
          contDiff_const)).add contDiff_const
  have hfd : ∀ v, 0 < deriv f v := fun v => by
    have h := ((((hD.hasDerivAt (g v)).comp v (hgd v)).sub_const 2).const_mul 3).add_const 4
    rw [show deriv f v = _ from h.deriv]
    exact mul_pos three_pos (mul_pos (hD.deriv_pos _) (hgpos v))
  have hleft : ∀ v, v ≤ 5 → ∀ y, k (2 - v) = -y → y ∈ Icc (-(1 / 3) : ℝ) (1 / 3) →
      f v = 3 * y + 2 := fun v h y hy hy' => by
    show 3 * (D (g v) - 2) + 4 = _
    rw [hg₁ v h, hy, hDa _ (by linarith [hy'.1]) (by linarith [hy'.2])]
    ring
  have hrest : ∀ v, 3 ≤ v → ∀ y, k (v - 6) = y → y ∈ Icc (-(1 / 3) : ℝ) (1 / 3) →
      f v = 3 * y + 6 := fun v h y hy hy' => by
    show 3 * (D (g v) - 2) + 4 = _
    rw [hg₂ v h, hy, show y / 2 + 16 / 3 = y / 2 + 4 / 3 + 4 by ring, hD.map_add_four,
      hDa _ (by linarith [hy'.1]) (by linarith [hy'.2])]
    ring
  obtain ⟨Ψ, hΨ, η, hη, hΨf⟩ := IsCircleDiffeo.exists_periodisation hfs hfd (m := 2)
    (δ := min ε (1 / 3)) (lt_min hε (by norm_num)) fun t ht => by
      have hε' : |t - 2| < ε := ht.trans_le (min_le_left _ _)
      obtain ⟨h₁, h₂⟩ := abs_lt.1 (ht.trans_le (min_le_right ε (1 / 3)))
      rw [hleft t (by linarith) (t - 2) (by rw [hk₀ _ (by rwa [abs_sub_comm]), neg_sub])
          ⟨by linarith, by linarith⟩,
        hrest (t + 4) (by linarith) (t - 2)
          (by rw [hk₀ _ (by rwa [show t + 4 - 6 = t - 2 by ring])]; ring)
          ⟨by linarith, by linarith⟩]
      ring
  have hcl : ∀ y, -(5 / 3) ≤ y → -1 ≤ c y := fun y hy => by
    have := hc.strictMono.monotone (show -1 - (unitGap : ℝ) ≤ y by rw [coe_unitGap]; linarith)
    rw [hc.apply_of_le _ le_rfl] at this
    linarith
  have hcn : ∀ y, y ≤ 0 → c y ≤ 0 := fun y hy => (hc.strictMono.monotone hy).trans_eq hc₀
  refine ⟨Ψ, hΨ, fun y hy => ?_, fun y hy => ?_, fun v hv => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have h₁ := hcn (-y) (by linarith [hy.1])
    have h₂ := hcl (-y) (by linarith [hy.2])
    rw [hΨf _ (by linarith) (by linarith)]
    exact hleft _ (by linarith) y (by rw [sub_sub_cancel, hkc]) ⟨by linarith [hy.1], hy.2⟩
  · have h₁ := hcn y hy.2
    have h₂ := hcl y (by linarith [hy.1])
    have e := hΨ.map_add_four (2 + c y)
    rw [hΨf (2 + c y + 4) (by linarith) (by linarith),
      hrest _ (by linarith) y (by rw [show 2 + c y + 4 - 6 = c y by ring, hkc])
        ⟨hy.1, by linarith [hy.2]⟩] at e
    linarith
  · have e := hΨ.map_add_four v
    rw [hΨf (v + 4) (by linarith [hv.1]) (by linarith [hv.2])] at e
    change 3 * (D (g (v + 4)) - 2) + 4 = _ at e
    rw [hg₁ (v + 4) (by linarith [hv.2]), hk₁ (2 - (v + 4)) (by linarith [hv.1]),
      show 8 / 3 - (2 - (v + 4) - 2 / 3) / 2 = v / 2 + 4 by ring, hD.map_add_four] at e
    linarith
  · have h₁ := hcn (-y - 2 / 3) (by linarith [hy.1])
    have h₂ := hcl (-y - 2 / 3) (by linarith [hy.2])
    rw [hΨf _ (by linarith) (by linarith)]
    show 3 * (D (g _) - 2) + 4 = _
    rw [hg₁ _ (by linarith), sub_sub_cancel, hkc,
      show 8 / 3 - (-y - 2 / 3) / 2 = y / 2 - 1 + 4 by ring, hD.map_add_four]
    ring
  · have h₁ := hcn (y - 2 / 3) (by linarith [hy.2])
    have h₂ := hcl (y - 2 / 3) (by linarith [hy.1])
    have e := hΨ.map_add_four (2 + c (y - 2 / 3))
    rw [hΨf (2 + c (y - 2 / 3) + 4) (by linarith) (by linarith)] at e
    change 3 * (D (g _) - 2) + 4 = _ at e
    rw [hg₂ _ (by linarith), show 2 + c (y - 2 / 3) + 4 - 6 = c (y - 2 / 3) by ring, hkc,
      show (y - 2 / 3) / 2 + 16 / 3 = y / 2 + 1 + 4 by ring, hD.map_add_four] at e
    linarith

end ConformalNet
