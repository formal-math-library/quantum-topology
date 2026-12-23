/-
A key-chain link with one more key as a connected sum with the Hopf link.
-/
import Canon.Knot.SeifertLink
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.CliffordCurves
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Key-chain links are connected sums of Hopf links

A round sphere `x₂ = c` cuts the 3-sphere into two balls, and each of them meets the great circle
`z₁ = 0` in an unknotted arc.  For a suitable `c` the first `n` keys lie on one side of it and the
last key lies on the other side.  So the key-chain link with `n + 1` keys arises from the one with
`n` keys and from a Hopf link: an arc is cut out of each of the two, and the rests are joined.

## Main results

* `Checks.KeyChainSum.ambientIsotopic_ring_union_key`: the great circle `z₁ = 0` and one circle
  `z₂ = c` form a Hopf link.
* `Checks.KeyChainSum.exists_keyChainLink_succ_eq_union`: the connected sum.
-/

open Knot Metric

namespace Checks.KeyChainSum

/-- The number by which the conformal map of parameter `a` divides the coordinates. -/
noncomputable def scale (a : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ :=
  Real.cosh a + Real.sinh a * x.1 2

/-- The scale is positive. -/
theorem scale_pos (a : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : 0 < scale a x := by
  have h := sum_sq_apply_sphere x
  have h1 := Real.sinh_lt_cosh a
  have h2 := Real.sinh_lt_cosh (-a)
  rw [Real.sinh_neg, Real.cosh_neg] at h2
  have hx : x.1 2 ≤ 1 ∧ -1 ≤ x.1 2 := by
    constructor <;> nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1), sq_nonneg (x.1 3)]
  have h3 := mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 h1.le)
  have h4 := mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 h2.le)
  unfold scale
  rcases le_total (x.1 2) 0 with h0 | h0 <;> nlinarith

/-- The conformal map of the 3-sphere that moves the points along the meridians from
`(0, 0, -1, 0)` to `(0, 0, 1, 0)`. -/
noncomputable def boostFun (a : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  sphereMk (x.1 0 / scale a x) (x.1 1 / scale a x)
    ((Real.cosh a * x.1 2 + Real.sinh a) / scale a x) (x.1 3 / scale a x) (by
      have h := sum_sq_apply_sphere x
      have hc := Real.cosh_sq a
      have h0 := (scale_pos a x).ne'
      field_simp
      unfold scale
      linear_combination h + (x.1 2 ^ 2 - 1) * hc)

/-- The scales of a map and of the opposite one are inverse to each other. -/
theorem scale_neg_boostFun (a : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    scale (-a) (boostFun a x) = (scale a x)⁻¹ := by
  have hc := Real.cosh_sq a
  have h0 := (scale_pos a x).ne'
  have e : scale (-a) (boostFun a x) =
      Real.cosh a - Real.sinh a * ((Real.cosh a * x.1 2 + Real.sinh a) / scale a x) := by
    simp [scale, boostFun]
    ring
  rw [e]
  field_simp
  unfold scale
  linear_combination hc

/-- The maps of opposite parameters are inverse to each other. -/
theorem boostFun_neg_boostFun (a : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    boostFun (-a) (boostFun a x) = x := by
  have hc := Real.cosh_sq a
  have h0 := (scale_pos a x).ne'
  have hs := scale_neg_boostFun a x
  apply sphere_ext_apply
  · change x.1 0 / scale a x / scale (-a) (boostFun a x) = x.1 0
    rw [hs]
    field_simp
  · change x.1 1 / scale a x / scale (-a) (boostFun a x) = x.1 1
    rw [hs]
    field_simp
  · change (Real.cosh (-a) * ((Real.cosh a * x.1 2 + Real.sinh a) / scale a x) + Real.sinh (-a)) /
      scale (-a) (boostFun a x) = x.1 2
    rw [hs, Real.cosh_neg, Real.sinh_neg]
    field_simp
    unfold scale
    linear_combination x.1 2 * hc
  · change x.1 3 / scale a x / scale (-a) (boostFun a x) = x.1 3
    rw [hs]
    field_simp

/-- The maps depend continuously on the parameter and on the point. -/
theorem continuous_boostFun :
    Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => boostFun p.1 p.2 := by
  have hx (i : Fin 4) : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      p.2.1 i := (continuous_apply_sphere i).comp continuous_snd
  have hc : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => Real.cosh p.1 :=
    Real.continuous_cosh.comp continuous_fst
  have hs : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => Real.sinh p.1 :=
    Real.continuous_sinh.comp continuous_fst
  have hN : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => scale p.1 p.2 :=
    hc.add (hs.mul (hx 2))
  have h0 (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : scale p.1 p.2 ≠ 0 :=
    (scale_pos p.1 p.2).ne'
  exact continuous_sphereMk ((hx 0).div hN h0) ((hx 1).div hN h0)
    (((hc.mul (hx 2)).add hs).div hN h0) ((hx 3).div hN h0) _

/-- The conformal map of parameter `a` as a homeomorphism. -/
noncomputable def boost (a : ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun := boostFun a
  invFun := boostFun (-a)
  left_inv := boostFun_neg_boostFun a
  right_inv x := by simpa using boostFun_neg_boostFun (-a) x
  continuous_toFun := continuous_boostFun.comp (Continuous.prodMk_right a)
  continuous_invFun := continuous_boostFun.comp (Continuous.prodMk_right (-a))

/-- Each set is ambient isotopic to its image under a conformal map. -/
theorem ambientIsotopic_boost_image (a : ℝ) (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    AmbientIsotopic K (boost a '' K) := by
  have h := AmbientIsotopic.of_family (fun t : unitInterval => boost (t * a)) (by
    have h1 : Continuous fun p : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        ((p.1 : ℝ) * a, p.2) :=
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk continuous_snd
    exact continuous_boostFun.comp h1) (by
      ext x : 1
      apply sphere_ext_apply <;> simp [boost, boostFun, scale]) K
  simpa using h

/-- The great circle `z₁ = 0` and the circle `z₂ = c` form a Hopf link. -/
theorem ambientIsotopic_ring_union_key {c : ℝ} (hc : |c| < 1) :
    AmbientIsotopic ({x | x.1 0 = 0 ∧ x.1 1 = 0} ∪ {x | x.1 2 = c ∧ x.1 3 = 0})
      (keyChainLink 1) := by
  have hc1 : 0 < 1 - c ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one c).2 hc
    linarith
  have hr : 0 < √(1 - c ^ 2) := Real.sqrt_pos.2 hc1
  have hr2 : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt hc1.le
  set a := Real.arsinh (-c / √(1 - c ^ 2)) with ha
  have hs : Real.sinh a = -c / √(1 - c ^ 2) := Real.sinh_arsinh _
  have hC : Real.cosh a = 1 / √(1 - c ^ 2) := by
    have h1 := Real.cosh_sq a
    have h2 : (1 / √(1 - c ^ 2)) ^ 2 = Real.sinh a ^ 2 + 1 := by
      rw [hs, div_pow, div_pow, hr2]
      field_simp
      ring
    rw [← h2] at h1
    exact (sq_eq_sq₀ (Real.cosh_pos a).le (by positivity)).1 h1
  have h2 (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      (boost a x).1 2 = 0 ↔ x.1 2 = c := by
    change (Real.cosh a * x.1 2 + Real.sinh a) / scale a x = 0 ↔ _
    rw [div_eq_zero_iff, or_iff_left (scale_pos a x).ne', hC, hs, ← sub_eq_zero (b := c)]
    have e : 1 / √(1 - c ^ 2) * x.1 2 + -c / √(1 - c ^ 2) = (x.1 2 - c) / √(1 - c ^ 2) := by ring
    rw [e, div_eq_zero_iff, or_iff_left hr.ne']
  have hi (y : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : y / scale a x = 0 ↔ y = 0 := by
    rw [div_eq_zero_iff, or_iff_left (scale_pos a x).ne']
  have himg : boost a '' ({x | x.1 0 = 0 ∧ x.1 1 = 0} ∪ {x | x.1 2 = c ∧ x.1 3 = 0}) =
      keyChainLink 1 := by
    refine ((boost a).toEquiv.eq_preimage_iff_image_eq _ _).1 (Set.ext fun x => ?_)
    have h0 : (boost a x).1 0 = 0 ↔ x.1 0 = 0 := hi _ x
    have h1 : (boost a x).1 1 = 0 ↔ x.1 1 = 0 := hi _ x
    have h3 : (boost a x).1 3 = 0 ↔ x.1 3 = 0 := hi _ x
    simp [keyChainLink, h0, h1, h2, h3]
  rw [← himg]
  exact ambientIsotopic_boost_image a _

/-- The key-chain link with `n + 1` keys is a connected sum of the one with `n` keys and a Hopf
link `H`.  Some round sphere `x₂ = c` cuts the 3-sphere into two balls; on the one side the
key-chain link with `n` keys is just an arc of the great circle `z₁ = 0`, on the other side `H` is
just the other arc of this circle, and the two parts that remain without these arcs form the
key-chain link with `n + 1` keys. -/
theorem exists_keyChainLink_succ_eq_union (n : ℕ) :
    ∃ c : ℝ, |c| < 1 ∧ ∃ H : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      AmbientIsotopic H (keyChainLink 1) ∧
      keyChainLink n ∩ {x | c ≤ x.1 2} = {x | x.1 0 = 0 ∧ x.1 1 = 0} ∩ {x | c ≤ x.1 2} ∧
      H ∩ {x | x.1 2 ≤ c} = {x | x.1 0 = 0 ∧ x.1 1 = 0} ∩ {x | x.1 2 ≤ c} ∧
      keyChainLink (n + 1) = keyChainLink n ∩ {x | x.1 2 ≤ c} ∪ H ∩ {x | c ≤ x.1 2} := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hd : (0 : ℝ) < 4 * n + 3 := by linarith
  have hlast : (4 * n - 1 : ℝ) / (4 * n + 3) < n / (n + 1) := by
    rw [div_lt_div_iff₀ hd (by linarith)]
    nlinarith
  have hfirst (j : ℕ) (hj : j < n) : (j : ℝ) / (j + 1) < (4 * n - 1) / (4 * n + 3) := by
    have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    rw [div_lt_div_iff₀ (by positivity) hd]
    nlinarith
  refine ⟨(4 * n - 1) / (4 * n + 3), ?_,
    {x | x.1 0 = 0 ∧ x.1 1 = 0} ∪ {x | x.1 2 = (n : ℝ) / (n + 1) ∧ x.1 3 = 0},
    ambientIsotopic_ring_union_key ?_, ?_, ?_, ?_⟩
  · rw [abs_lt, lt_div_iff₀ hd, div_lt_one hd]
    constructor <;> linarith
  · rw [abs_of_nonneg (by positivity), div_lt_one (by linarith)]
    linarith
  · ext x
    refine and_congr_left fun hx => or_iff_left ?_
    rintro ⟨j, hj, h, -⟩
    exact (hfirst j hj).not_ge (h ▸ hx)
  · ext x
    refine and_congr_left fun hx => or_iff_left ?_
    rintro ⟨h, -⟩
    exact hlast.not_ge (h ▸ hx)
  · ext x
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact (le_total (x.1 2) _).imp (fun hx => ⟨.inl h, hx⟩) fun hx => ⟨.inl h, hx⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact .inl ⟨.inr ⟨j, hj, h⟩, h.1.trans_le (hfirst j hj).le⟩
        · exact .inr ⟨.inr h, hlast.le.trans_eq h.1.symm⟩
    · rintro (⟨h | ⟨j, hj, h⟩, -⟩ | ⟨h | h, -⟩)
      · exact .inl h
      · exact .inr ⟨j, hj.trans n.lt_succ_self, h⟩
      · exact .inl h
      · exact .inr ⟨n, n.lt_succ_self, h⟩

end Checks.KeyChainSum
