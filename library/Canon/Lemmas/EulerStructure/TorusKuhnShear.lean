/-
A field of the triangulated three-torus whose Euler structure is not that of the parallel field.
-/
import Canon.Lemmas.EulerStructure.TorusKuhnCorrespondence

/-!
# A sheared field on the triangulated three-torus

The field `(1 - 2 χ, χ sin 2 π x₁, χ sin 2 π x₂)` of the torus `ℝ³ / ℤ³`, for a cut-off `χ`
supported near the circle `x₁ = x₂ = 0`, has no zeros.  The points at which the singular field of
the triangulation by cubes and simplices is a non-positive multiple of it lie in the image of the
cube of `TorusKuhn.cubeCentre` under the shear of the first coordinate by `7 / 24 χ`.

## Main results

* `TorusKuhn.singularCoeff_pos`, `TorusKuhn.singularCoeff_neg`: the sign of the singular field
  next to the grid planes.
* `TorusKuhn.exists_eulerChain_shear`: an Euler chain through the barycentres inside the sheared
  cube, and a field without zeros that is the singular field outside it.
* `TorusKuhn.exists_barycentre_circle_edge`: one edge alone has its barycentre on the arc of the
  circle `x₁ = x₂ = 0` that the shear moves out of the cube.
-/

open scoped Manifold
open Set Metric Topology Topology.CWComplex AlgebraicTopology AbstractSimplicialComplex
  Manifold.FlatTorus

namespace TorusKuhn

variable {d : ℕ}

/-- The weight of the upper level of a coordinate and the position in that coordinate modulo
one: for a point with the coordinate `x / 3` they differ by an integer. -/
theorem exists_weight_sub_eq {y : (complex d).stdRealization} {b : Fin d → Fin 3}
    (hb : IsCubePoint b y.1) {j : Fin d} {x : ℝ}
    (hx : (homeomorph d y) j = ((x / 3 : ℝ) : UnitAddCircle)) :
    ∃ k : ℤ, weight y.1 j (b j + 1) - x = k := by
  have h := congrFun (toTorus_eq y hb) j
  have h' : (((x / 3 - ((b j : ℕ) + weight y.1 j (b j + 1)) / 3 : ℝ)) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero, ← hx]
    exact h
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h'
  rw [zsmul_eq_mul, mul_one] at hm
  exact ⟨-3 * m - (b j : ℕ), by push_cast; linarith⟩

/-- **Just above a grid plane the singular field points away from it.** -/
theorem singularCoeff_pos {q : Manifold.FlatTorus d} {j : Fin d} {n : ℤ} {f : ℝ}
    (hq : q j = ((((n : ℝ) + f) / 3 : ℝ) : UnitAddCircle)) (h0 : 0 < f) (h1 : f < 1 / 2 ^ d) :
    0 < singularCoeff q j := by
  classical
  obtain ⟨y, rfl⟩ := (homeomorph d).surjective q
  obtain ⟨b, hb⟩ := exists_isCubePoint y.2
  have hy := (complex d).realization_subset_stdSimplex y.2
  have hσ := hb.one_div_two_pow_le_sum_sq hy
  obtain ⟨k, hk⟩ := exists_weight_sub_eq hb hq
  set W := weight y.1 j (b j + 1) with hW
  have hW0 := (weight_mem_stdSimplex hy j).1 (b j + 1)
  have hW1 : W ≤ 1 := by
    rw [← (weight_mem_stdSimplex hy j).2]
    exact Finset.single_le_sum (fun i _ => (weight_mem_stdSimplex hy j).1 i) (Finset.mem_univ _)
  have h2 : (1 : ℝ) / 2 ^ d ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  have hWf : W = f := by
    have l1 : ((-1 : ℤ) : ℝ) < ((k + n : ℤ) : ℝ) := by push_cast; linarith
    have l2 : ((k + n : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have l3 : k + n = 0 := by
      have := Int.cast_lt.1 l1
      have := Int.cast_lt.1 l2
      omega
    have l4 := congrArg (fun i : ℤ => (i : ℝ)) l3
    push_cast at l4
    linarith
  have hw := hb.mono (w' := singular y.1) singular_apply_of_eq_zero
  rw [singularCoeff_eq_cubeLinear y hb, cubeLinear_apply, hw.weight_add_one]
  refine div_pos ?_ (by norm_num)
  rw [hb.weight_add_one] at hW
  have hle : ∀ S, j ∈ S → y.1 (cubeVertex b S) ≤ W := fun S hS => by
    rw [hW]
    have := Finset.single_le_sum (f := fun T => if j ∈ T then y.1 (cubeVertex b T) else 0)
      (fun T _ => by split_ifs <;> [exact hy.1 _; exact le_rfl]) (Finset.mem_univ S)
    rwa [if_pos hS] at this
  refine Finset.sum_pos' (fun S _ => ?_) ?_
  · split_ifs with hS
    · exact mul_nonneg (hy.1 _) (by linarith [hle S hS])
    · exact le_rfl
  · obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (hW ▸ hWf ▸ h0.ne' : ∑ S, (if j ∈ S then y.1 (cubeVertex b S) else 0) ≠ 0)
    by_cases hj : j ∈ S
    · rw [if_pos hj] at hS
      refine ⟨S, Finset.mem_univ S, ?_⟩
      rw [if_pos hj]
      exact mul_pos ((hy.1 _).lt_of_ne' hS) (by linarith [hle S hj])
    · exact absurd (if_neg hj) hS

/-- **Just below a grid plane the singular field points away from it.** -/
theorem singularCoeff_neg {q : Manifold.FlatTorus d} {j : Fin d} {n : ℤ} {f : ℝ}
    (hq : q j = ((((n : ℝ) + f) / 3 : ℝ) : UnitAddCircle)) (h0 : f < 0) (h1 : -(1 / 2 ^ d) < f) :
    singularCoeff q j < 0 := by
  classical
  obtain ⟨y, rfl⟩ := (homeomorph d).surjective q
  obtain ⟨b, hb⟩ := exists_isCubePoint y.2
  have hy := (complex d).realization_subset_stdSimplex y.2
  have hσ := hb.one_div_two_pow_le_sum_sq hy
  obtain ⟨k, hk⟩ := exists_weight_sub_eq hb hq
  set W := weight y.1 j (b j + 1) with hW
  have hW0 := (weight_mem_stdSimplex hy j).1 (b j + 1)
  have hW1 : W ≤ 1 := by
    rw [← (weight_mem_stdSimplex hy j).2]
    exact Finset.single_le_sum (fun i _ => (weight_mem_stdSimplex hy j).1 i) (Finset.mem_univ _)
  have h2 : (1 : ℝ) / 2 ^ d ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  have hWf : W = 1 + f := by
    have l1 : ((0 : ℤ) : ℝ) < ((k + n : ℤ) : ℝ) := by push_cast; linarith
    have l2 : ((k + n : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
    have l3 : k + n = 1 := by
      have := Int.cast_lt.1 l1
      have := Int.cast_lt.1 l2
      omega
    have l4 := congrArg (fun i : ℤ => (i : ℝ)) l3
    push_cast at l4
    linarith
  have hw := hb.mono (w' := singular y.1) singular_apply_of_eq_zero
  rw [singularCoeff_eq_cubeLinear y hb, cubeLinear_apply, hw.weight_add_one]
  refine div_neg_of_neg_of_pos ?_ (by norm_num)
  rw [hb.weight_add_one] at hW
  -- the weights outside of the level, and the complementary sum of the singular vector
  have htot : ∑ S, y.1 (cubeVertex b S) = 1 := by rw [← hb.sum_eq fun _ hk => hk, hy.2]
  have hsplit : ∀ w : Fin (3 ^ d) → ℝ, (∑ S, if j ∈ S then w (cubeVertex b S) else 0) +
      (∑ S, if j ∈ S then 0 else w (cubeVertex b S)) = ∑ S, w (cubeVertex b S) := fun w => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
  have hout : ∑ S, (if j ∈ S then 0 else y.1 (cubeVertex b S)) = -f := by
    linarith [hsplit y.1]
  have hle : ∀ S, j ∉ S → y.1 (cubeVertex b S) ≤ -f := fun S hS => by
    rw [← hout]
    have := Finset.single_le_sum (f := fun T => if j ∈ T then 0 else y.1 (cubeVertex b T))
      (fun T _ => by split_ifs <;> [exact le_rfl; exact hy.1 _]) (Finset.mem_univ S)
    rwa [if_neg hS] at this
  have hzero : ∑ S, singular y.1 (cubeVertex b S) = 0 := by
    rw [← hw.sum_eq fun _ hk => hk, sum_singular hy.2]
  have hpos : 0 < ∑ S, if j ∈ S then 0 else singular y.1 (cubeVertex b S) := by
    refine Finset.sum_pos' (fun S _ => ?_) ?_
    · split_ifs with hS
      · exact le_rfl
      · exact mul_nonneg (hy.1 _) (by linarith [hle S hS])
    · obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (hout ▸ (neg_pos.2 h0).ne' : ∑ S, (if j ∈ S then 0 else y.1 (cubeVertex b S)) ≠ 0)
      by_cases hj : j ∈ S
      · exact absurd (if_pos hj) hS
      · rw [if_neg hj] at hS
        refine ⟨S, Finset.mem_univ S, ?_⟩
        rw [if_neg hj]
        exact mul_pos ((hy.1 _).lt_of_ne' hS) (by linarith [hle S hj])
  linarith [hsplit (singular y.1)]

/-- The cut-off near the circle `x₁ = x₂ = 0` of the three-torus. -/
noncomputable def shearCutoff (q : Manifold.FlatTorus 3) : ℝ :=
  max 0 (1 - 1200 * (‖(q 1 : UnitAddCircle)‖ + ‖(q 2 : UnitAddCircle)‖))

/-- The field whose zeros are removed in the sheared cube. -/
noncomputable def shearField (q : Manifold.FlatTorus 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 - 2 * shearCutoff q, shearCutoff q * (AddCircle.toCircle (q 1) : ℂ).im,
    shearCutoff q * (AddCircle.toCircle (q 2) : ℂ).im]

/-- The cut-off is continuous. -/
theorem continuous_shearCutoff : Continuous shearCutoff :=
  continuous_const.max (continuous_const.sub (continuous_const.mul
    ((continuous_norm.comp (continuous_apply (A := fun _ : Fin 3 => UnitAddCircle) 1)).add
      (continuous_norm.comp (continuous_apply (A := fun _ : Fin 3 => UnitAddCircle) 2)))))

/-- The cut-off lies between `0` and `1`. -/
theorem shearCutoff_mem_Icc (q : Manifold.FlatTorus 3) : shearCutoff q ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  linarith [norm_nonneg (q 1 : UnitAddCircle), norm_nonneg (q 2 : UnitAddCircle)]

/-- The cut-off depends only on the two last coordinates. -/
theorem shearCutoff_congr {q q' : Manifold.FlatTorus 3} (h1 : q 1 = q' 1) (h2 : q 2 = q' 2) :
    shearCutoff q = shearCutoff q' := by rw [shearCutoff, shearCutoff, h1, h2]

/-- Where the cut-off is positive, the last coordinates have small representatives, with the
norms of the coordinates as absolute values. -/
theorem exists_coord_eq {q : Manifold.FlatTorus 3} (hq : 0 < shearCutoff q) {j : Fin 3}
    (hj : j ≠ 0) : ∃ x : ℝ, q j = (x : UnitAddCircle) ∧ |x| = ‖(q j : UnitAddCircle)‖ ∧
      |x| < 1 / 1200 := by
  have h : (0 : ℝ) < 1 - 1200 * (‖(q 1 : UnitAddCircle)‖ + ‖(q 2 : UnitAddCircle)‖) :=
    (lt_max_iff.1 hq).resolve_left (lt_irrefl 0)
  have hsmall : ‖(q j : UnitAddCircle)‖ < 1 / 1200 := by
    have := norm_nonneg (q 1 : UnitAddCircle)
    have := norm_nonneg (q 2 : UnitAddCircle)
    fin_cases j
    · exact absurd rfl hj
    · show ‖(q 1 : UnitAddCircle)‖ < _
      linarith
    · show ‖(q 2 : UnitAddCircle)‖ < _
      linarith
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (q j : UnitAddCircle)
  have hnorm : |t - round t| = ‖(q j : UnitAddCircle)‖ := by
    rw [← ht, UnitAddCircle.norm_eq]
  refine ⟨t - round t, ?_, hnorm, hnorm ▸ hsmall⟩
  rw [AddCircle.coe_sub, ← ht, show ((round t : ℝ) : UnitAddCircle) = 0 from
    (AddCircle.coe_eq_zero_iff 1).2 ⟨round t, by simp⟩, sub_zero]

/-- The imaginary part of the point of the unit circle of a coordinate is the sine of the angle. -/
theorem im_toCircle (x : ℝ) :
    (AddCircle.toCircle (x : UnitAddCircle) : ℂ).im = Real.sin (2 * Real.pi * x) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  ring_nf

/-- The field has no zeros. -/
theorem shearField_ne_zero (q : Manifold.FlatTorus 3) : shearField q ≠ 0 := by
  intro h
  have hcoord : ∀ j, shearField q j = 0 := fun j => by rw [h]; rfl
  have e0 : 1 - 2 * shearCutoff q = 0 := hcoord 0
  have hχ : shearCutoff q = 1 / 2 := by linarith
  have hpos : 0 < shearCutoff q := by rw [hχ]; norm_num
  have key : ∀ {j : Fin 3}, j ≠ 0 → shearCutoff q * (AddCircle.toCircle (q j) : ℂ).im = 0 →
      ‖(q j : UnitAddCircle)‖ = 0 := fun {j} hj he => by
    obtain ⟨x, hx, habs, hlt⟩ := exists_coord_eq hpos hj
    rw [hx, im_toCircle] at he
    have hs := (mul_eq_zero.1 he).resolve_left hpos.ne'
    rw [abs_lt] at hlt
    have hx0 : 2 * Real.pi * x = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])).1 hs
    rw [← habs, (mul_eq_zero.1 hx0).resolve_left (by positivity), abs_zero]
  have e1 := key one_ne_zero (hcoord 1)
  have e2 := key (show (2 : Fin 3) ≠ 0 by decide) (hcoord 2)
  rw [shearCutoff, e1, e2] at hχ
  norm_num at hχ

/-- The field is continuous. -/
theorem continuous_shearField : Continuous shearField := by
  have hs : ∀ j : Fin 3, Continuous fun q : Manifold.FlatTorus 3 =>
      shearCutoff q * (AddCircle.toCircle (q j) : ℂ).im := fun j =>
    continuous_shearCutoff.mul (Complex.continuous_im.comp (continuous_subtype_val.comp
      (AddCircle.continuous_toCircle.comp
        (continuous_apply (A := fun _ : Fin 3 => UnitAddCircle) j))))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j
  · exact continuous_const.sub (continuous_const.mul continuous_shearCutoff)
  · exact hs 1
  · exact hs 2

/-- The translation of the first coordinate by a multiple of the cut-off. -/
noncomputable def shearMap (a : ℝ) (q : Manifold.FlatTorus 3) : Manifold.FlatTorus 3 :=
  fun j => if j = 0 then q j + ((a * shearCutoff q : ℝ) : UnitAddCircle) else q j

/-- The translations of the first coordinate. -/
theorem shearMap_apply_zero (a : ℝ) (q : Manifold.FlatTorus 3) :
    shearMap a q 0 = q 0 + ((a * shearCutoff q : ℝ) : UnitAddCircle) := if_pos rfl

/-- The translations do not change the last coordinates. -/
theorem shearMap_apply_of_ne (a : ℝ) (q : Manifold.FlatTorus 3) {j : Fin 3} (hj : j ≠ 0) :
    shearMap a q j = q j := if_neg hj

/-- The translations do not change the cut-off. -/
theorem shearCutoff_shearMap (a : ℝ) (q : Manifold.FlatTorus 3) :
    shearCutoff (shearMap a q) = shearCutoff q :=
  shearCutoff_congr (shearMap_apply_of_ne a q one_ne_zero)
    (shearMap_apply_of_ne a q (by decide))

/-- The shear of the torus that moves the circle `x₁ = x₂ = 0` along itself by `7 / 24`. -/
noncomputable def shear : Manifold.FlatTorus 3 ≃ₜ Manifold.FlatTorus 3 :=
  have hinv : ∀ a q, shearMap (-a) (shearMap a q) = q := fun a q => by
    funext j
    by_cases hj : j = 0
    · subst hj
      rw [shearMap_apply_zero, shearMap_apply_zero, shearCutoff_shearMap, add_assoc,
        ← AddCircle.coe_add, show a * shearCutoff q + -a * shearCutoff q = 0 by ring,
        AddCircle.coe_zero, add_zero]
    · rw [shearMap_apply_of_ne _ _ hj, shearMap_apply_of_ne _ _ hj]
  have hcont : ∀ a, Continuous (shearMap a) := fun a =>
    continuous_pi fun j => by
      by_cases hj : j = 0
      · subst hj
        simp only [shearMap_apply_zero]
        exact (continuous_apply (A := fun _ : Fin 3 => UnitAddCircle) 0).add
          (continuous_quotient_mk'.comp (continuous_const.mul continuous_shearCutoff))
      · simp only [shearMap_apply_of_ne _ _ hj]
        exact continuous_apply (A := fun _ : Fin 3 => UnitAddCircle) j
  { toFun := shearMap (7 / 24)
    invFun := shearMap (-(7 / 24))
    left_inv := hinv _
    right_inv := fun q => by simpa using hinv (-(7 / 24)) q
    continuous_toFun := hcont _
    continuous_invFun := hcont _ }

/-- **The singular field is opposite to the field only in the sheared cube.** -/
theorem mem_shear_of_singularCoeff_eq {q : Manifold.FlatTorus 3} {κ : ℝ} (hκ : 0 ≤ κ)
    (h : singularCoeff q = -(κ • shearField q)) :
    q ∈ (shear ∘ cubeChart cubeCentre) '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [image_comp, Homeomorph.image_eq_preimage_symm, mem_preimage]
  obtain ⟨x, hx, hxb⟩ := exists_proj_eq_of_abs_le cubeCentre (shear.symm q)
  rw [← hx]
  refine proj_mem_cubeChart_image_ball fun i => ?_
  by_contra hi
  push Not at hi
  -- the coordinate `i` of `x` is just above a grid plane
  have hc : cubeCentre i = 25 / 48 := rfl
  have h3 := abs_le.1 (hxb i)
  rw [hc] at h3 hi
  obtain ⟨k, hk0, hk1⟩ : ∃ k : ℤ, 0 < 3 * (x i - k) ∧ 3 * (x i - k) < 1 / 8 := by
    rcases le_abs.1 hi with h4 | h4
    · exact ⟨1, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨0, by push_cast; linarith, by push_cast; linarith⟩
  have hcoord : ∀ j, singularCoeff q j = -(κ * shearField q j) := fun j => by rw [h]; rfl
  have hχ0 := (shearCutoff_mem_Icc q).1
  -- where the cut-off is positive the point is on the circle
  have haxis : 0 < shearCutoff q → ∀ {j : Fin 3}, j ≠ 0 → q j = (0 : UnitAddCircle) := by
    intro hpos j hj
    obtain ⟨t, ht, -, hlt⟩ := exists_coord_eq hpos hj
    have hs : singularCoeff q j = -(κ * (shearCutoff q * Real.sin (2 * Real.pi * t))) := by
      rw [hcoord, ← im_toCircle, ← ht]
      fin_cases j
      · exact absurd rfl hj
      · rfl
      · rfl
    rw [abs_lt] at hlt
    have ht3 : q j = (((((0 : ℤ) : ℝ) + 3 * t) / 3 : ℝ) : UnitAddCircle) := by
      rw [ht]
      congr 1
      push_cast
      ring
    rcases lt_trichotomy t 0 with hneg | rfl | htpos
    · have h5 := singularCoeff_neg ht3 (by linarith) (by norm_num; linarith)
      have h6 : Real.sin (2 * Real.pi * t) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      rw [hs] at h5
      nlinarith [mul_nonneg hκ (mul_nonneg hχ0 (neg_nonneg.2 h6.le))]
    · rw [ht, AddCircle.coe_zero]
    · have h5 := singularCoeff_pos ht3 (by linarith) (by norm_num; linarith)
      have h6 : 0 < Real.sin (2 * Real.pi * t) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
      rw [hs] at h5
      nlinarith [mul_nonneg hκ (mul_nonneg hχ0 h6.le)]
  have hsymm : ∀ j, shearMap (-(7 / 24)) q j = (x j : UnitAddCircle) := fun j =>
    (congrFun hx j).symm
  by_cases hi0 : i = 0
  · subst hi0
    have h0 : q 0 = ((x 0 + 7 / 24 * shearCutoff q : ℝ) : UnitAddCircle) := by
      have := hsymm 0
      rw [shearMap_apply_zero] at this
      rw [AddCircle.coe_add, ← this, add_assoc, ← AddCircle.coe_add,
        show -(7 / 24) * shearCutoff q + 7 / 24 * shearCutoff q = 0 by ring, AddCircle.coe_zero,
        add_zero]
    rcases hχ0.lt_or_eq with hpos | hzero
    · have hone : shearCutoff q = 1 := by
        simp [shearCutoff, haxis hpos one_ne_zero, haxis hpos (show (2 : Fin 3) ≠ 0 by decide)]
      have hq0 : q 0 = (((((3 * k + 1 : ℤ) : ℝ) + (3 * (x 0 - k) - 1 / 8)) / 3 : ℝ) :
          UnitAddCircle) := by
        rw [h0, hone]
        congr 1
        push_cast
        ring
      have h5 := singularCoeff_neg hq0 (by linarith) (by norm_num; linarith)
      rw [hcoord, show shearField q 0 = 1 - 2 * shearCutoff q from rfl, hone] at h5
      nlinarith
    · have hq0 : q 0 = (((((3 * k : ℤ) : ℝ) + 3 * (x 0 - k)) / 3 : ℝ) : UnitAddCircle) := by
        rw [h0, ← hzero]
        congr 1
        push_cast
        ring
      have h5 := singularCoeff_pos hq0 hk0 (by norm_num; linarith)
      rw [hcoord, show shearField q 0 = 1 - 2 * shearCutoff q from rfl, ← hzero] at h5
      nlinarith
  · have hqi : q i = (((((3 * k : ℤ) : ℝ) + 3 * (x i - k)) / 3 : ℝ) : UnitAddCircle) := by
      have := hsymm i
      rw [shearMap_apply_of_ne _ _ hi0] at this
      rw [this]
      congr 1
      push_cast
      ring
    have h5 := singularCoeff_pos hqi hk0 (by norm_num; linarith)
    rcases hχ0.lt_or_eq with hpos | hzero
    · have hz := haxis hpos hi0
      rw [hqi] at hz
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 hz
      rw [zsmul_eq_mul, mul_one] at hm
      push_cast at hm
      have l1 : (k : ℝ) < (m : ℤ) := by linarith
      have l2 : ((m : ℤ) : ℝ) < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_lt.1 l1
      have := Int.cast_lt.1 l2
      omega
    · have hv : shearField q i = 0 := by
        fin_cases i
        · exact absurd rfl hi0
        · show shearCutoff q * _ = 0
          rw [← hzero, zero_mul]
        · show shearCutoff q * _ = 0
          rw [← hzero, zero_mul]
      rw [hcoord, hv, mul_zero, neg_zero] at h5
      exact lt_irrefl 0 h5

attribute [local instance] torusKuhnCW finite_torusKuhnCW

/-- **An Euler chain in the sheared cube**: there are an Euler chain through the barycentres
inside the sheared cube and coefficients without zeros which outside the sheared cube are those
of the singular field. -/
theorem exists_eulerChain_shear :
    ∃ (ξ : EulerChain (Manifold.FlatTorus 3))
      (c : Manifold.FlatTorus 3 → EuclideanSpace ℝ (Fin 3)),
      (∀ k, ξ.point k = (triangulation 3).barycentre k.2.down.1 k.2.down.2.1) ∧
      (∀ k, ξ.point k ∈ (shear ∘ cubeChart cubeCentre) '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (∃ ζ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of
            ↥((shear ∘ cubeChart cubeCentre) '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1))).X 1,
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
            (⟨Subtype.val, continuous_subtype_val⟩ :
              C(↥((shear ∘ cubeChart cubeCentre) '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1),
                Manifold.FlatTorus 3)))).f 1).hom ζ = ξ.chain) ∧
      Continuous c ∧ (∀ q, c q ≠ 0) ∧
      ∀ q, q ∉ (shear ∘ cubeChart cubeCentre) '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        c q = singularCoeff q := by
  set B : Set (Manifold.FlatTorus 3) :=
    (shear ∘ cubeChart cubeCentre) '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 with hB
  let Z : Set (Manifold.FlatTorus 3) :=
    {q | ‖shearField q‖ • singularCoeff q + ‖singularCoeff q‖ • shearField q = 0}
  have hZc : IsClosed Z := isClosed_eq
    (((continuous_norm.comp continuous_shearField).smul continuous_singularCoeff).add
      ((continuous_norm.comp continuous_singularCoeff).smul continuous_shearField)) continuous_const
  have hvn : ∀ q, 0 < ‖shearField q‖ := fun q => norm_pos_iff.2 (shearField_ne_zero q)
  have hZB : Z ⊆ B := fun q hq => by
    refine mem_shear_of_singularCoeff_eq
      (κ := ‖singularCoeff q‖ / ‖shearField q‖) (by positivity) ?_
    have h1 : ‖shearField q‖ • singularCoeff q = -(‖singularCoeff q‖ • shearField q) :=
      eq_neg_of_add_eq_zero_left hq
    calc singularCoeff q = ‖shearField q‖⁻¹ • (‖shearField q‖ • singularCoeff q) := by
          rw [smul_smul, inv_mul_cancel₀ (hvn q).ne', one_smul]
      _ = _ := by rw [h1, smul_neg, smul_smul, inv_mul_eq_div]
  have hφ : IsOpenEmbedding (shear ∘ cubeChart cubeCentre) :=
    shear.isOpenEmbedding.comp (isOpenEmbedding_cubeChart cubeCentre)
  have hBo : IsOpen B := hφ.isOpenMap _ isOpen_ball
  obtain ⟨μ, hμ0, hμ1, hμ⟩ := exists_continuous_zero_one_of_isClosed hBo.isClosed_compl hZc
    (disjoint_left.2 fun q h1 h2 => h1 (hZB h2))
  obtain ⟨L, hL⟩ := (isCompact_univ (X := Manifold.FlatTorus 3)).exists_bound_of_continuousOn
    continuous_singularCoeff.continuousOn
  obtain ⟨q₀, -, hmin⟩ := (isCompact_univ (X := Manifold.FlatTorus 3)).exists_isMinOn
    univ_nonempty (continuous_norm.comp continuous_shearField).continuousOn
  set K : ℝ := (|L| + 1) / ‖shearField q₀‖ with hK
  have hKpos : 0 < K := div_pos (by positivity) (hvn q₀)
  let c : Manifold.FlatTorus 3 → EuclideanSpace ℝ (Fin 3) :=
    fun q => singularCoeff q + (K * μ q) • shearField q
  have hc : Continuous c :=
    continuous_singularCoeff.add ((continuous_const.mul μ.continuous).smul continuous_shearField)
  have hc0 : ∀ q, c q ≠ 0 := fun q hq => by
    have hKμ : 0 ≤ K * μ q := mul_nonneg hKpos.le (hμ q).1
    have hs : singularCoeff q = -((K * μ q) • shearField q) := eq_neg_of_add_eq_zero_left hq
    have hn : ‖singularCoeff q‖ = K * μ q * ‖shearField q‖ := by
      rw [hs, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hKμ]
    have hqZ : q ∈ Z := by
      show _ • singularCoeff q + _ • shearField q = 0
      rw [hn, hs, smul_neg, smul_smul, mul_comm (K * μ q), neg_add_cancel]
    have h1 : μ q = 1 := hμ1 hqZ
    have h2 : ‖singularCoeff q‖ ≤ |L| := (hL q (mem_univ q)).trans (le_abs_self L)
    have h4 : |L| + 1 ≤ K * ‖shearField q‖ := by
      rw [hK, div_mul_eq_mul_div, le_div_iff₀ (hvn q₀)]
      exact mul_le_mul_of_nonneg_left (hmin (mem_univ q)) (by positivity)
    rw [h1, mul_one] at hn
    linarith
  have hout : ∀ q, q ∉ B → c q = singularCoeff q := fun q hq => by
    have h1 : μ q = 0 := hμ0 hq
    simp [c, h1]
  have hbary : ∀ s (hs : s ∈ (triangulation 3).faces), (triangulation 3).barycentre s hs ∈ B := by
    intro s hs
    by_contra hq
    exact hc0 _ ((hout _ hq).trans (singularCoeff_barycentre s hs))
  have hP : PathConnectedSpace ↥B :=
    isPathConnected_iff_pathConnectedSpace.1
      (((convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).isPathConnected
        (nonempty_ball.2 one_pos)).image hφ.continuous)
  obtain ⟨ξ, hξ, hζ⟩ := (triangulation 3).exists_eulerChain_barycentre
    signedCellSum_one_torusKuhnCW _ hbary
  exact ⟨ξ, c, hξ, fun k => hξ k ▸ hbary _ _, hζ, hc, hc0, hout⟩

set_option maxRecDepth 100000 in
/-- A simplex containing the lowest vertex whose sets of coordinates avoid the two last
coordinates is a vertex or an edge of the first direction. -/
theorem basedChain_eq_of_forall_notMem :
    ∀ C : BasedChain 3, (∀ S ∈ C.1, (1 : Fin 3) ∉ S ∧ (2 : Fin 3) ∉ S) →
      C.1 = {∅} ∨ C.1 = {∅, {0}} := by
  decide +kernel

/-- The edge of the first direction at the origin. -/
def circleEdge : Finset (Fin (3 ^ 3)) :=
  ({∅, {0}} : Finset (Finset (Fin 3))).image (cubeVertex fun _ => 0)

/-- It is an edge of the triangulation. -/
theorem circleEdge_mem : circleEdge ∈ (complex 3).faces ∧ circleEdge.card = 2 := by
  refine ⟨⟨⟨_, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩, fun _ => 0, fun k hk => ?_,
    fun S T hS hT => ?_⟩, ?_⟩
  · obtain ⟨S, -, rfl⟩ := Finset.mem_image.1 hk
    exact ⟨S, rfl⟩
  · obtain ⟨S', hS', eS⟩ := Finset.mem_image.1 hS
    obtain ⟨T', hT', eT⟩ := Finset.mem_image.1 hT
    rw [← cubeVertex_injective _ eS, ← cubeVertex_injective _ eT]
    have key : ∀ S ∈ ({∅, {0}} : Finset (Finset (Fin 3))), ∀ T ∈ ({∅, {0}} :
        Finset (Finset (Fin 3))), S ⊆ T ∨ T ⊆ S := by decide +kernel
    exact key S' hS' T' hT'
  · rw [circleEdge, Finset.card_image_of_injective _ (cubeVertex_injective _)]
    rfl

/-- **The barycentres near the circle**: at the barycentre of an edge of the circle at the
origin the first coordinate is `1 / 6` and the cut-off is `1`; at the barycentre of every other
simplex the cut-off vanishes or the first coordinate has a representative between `1 / 3` and
`1`. -/
theorem exists_barycentre_circle_edge :
    (∀ hs : circleEdge ∈ (triangulation 3).faces,
      (triangulation 3).barycentre circleEdge hs 0 = ((1 / 6 : ℝ) : UnitAddCircle) ∧
      shearCutoff ((triangulation 3).barycentre circleEdge hs) = 1) ∧
      ∀ s (hs : s ∈ (triangulation 3).faces), s ≠ circleEdge →
        shearCutoff ((triangulation 3).barycentre s hs) ≠ 0 →
          ∃ x ∈ Icc (1 / 3 : ℝ) 1,
            (triangulation 3).barycentre s hs 0 = (x : UnitAddCircle) := by
  classical
  -- the coordinates of the barycentre of the simplex of `b` and `C`
  have key : ∀ (b : Fin 3 → Fin 3) (C : BasedChain 3)
      (hs : C.1.image (cubeVertex b) ∈ (complex 3).faces) (j : Fin 3),
      (triangulation 3).barycentre _ hs j =
        ((((b j : ℕ) + ((C.1.filter (j ∈ ·)).card : ℝ) / C.1.card) / 3 : ℝ) : UnitAddCircle) := by
    intro b C hs j
    let y : (complex 3).stdRealization := (triangulation 3).barycentreCoord _ hs
    have hyv : ∀ k : Fin (3 ^ 3), (y.1 : Fin (3 ^ 3) → ℝ) k =
        if k ∈ C.1.image (cubeVertex b) then ((C.1.card : ℝ))⁻¹ else 0 := fun k => by
      rw [← Finset.card_image_of_injective C.1 (cubeVertex_injective b)]
      simp only [y, TriangulationB.barycentreCoord]
      split_ifs <;> first
        | rfl
        | (rename_i h h'; first | exact absurd h h' | exact absurd h' h)
    have hb : IsCubePoint b y.1 := by
      refine ⟨fun k hk => ?_, fun S T hS hT => ?_⟩
      · rw [hyv] at hk
        obtain ⟨S, -, rfl⟩ := Finset.mem_image.1 (of_not_not fun h => hk (if_neg h))
        exact ⟨S, rfl⟩
      · rw [hyv] at hS hT
        exact C.2.2 S ((Finset.mem_image.1 (of_not_not fun h => hS (if_neg h))).elim
          fun S' h => cubeVertex_injective b h.2 ▸ h.1) T
          ((Finset.mem_image.1 (of_not_not fun h => hT (if_neg h))).elim
            fun T' h => cubeVertex_injective b h.2 ▸ h.1)
    show toTorus y j = _
    rw [toTorus_eq y hb]
    show (cubeAffine b y.1 j : UnitAddCircle) = _
    rw [cubeAffine_apply, hb.weight_add_one]
    have hsum : ∀ S : Finset (Fin 3), (if j ∈ S then y.1 (cubeVertex b S) else 0) =
        if S ∈ C.1.filter (j ∈ ·) then ((C.1.card : ℝ))⁻¹ else 0 := fun S => by
      rw [hyv]
      simp only [Finset.mem_filter, Finset.mem_image, (cubeVertex_injective b).eq_iff,
        exists_eq_right]
      split_ifs <;> tauto
    simp only [hsum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv]
  refine ⟨fun hs => ?_, fun s hs hne hcut => ?_⟩
  · let C₁ : BasedChain 3 := ⟨{∅, {0}}, by decide +kernel⟩
    have hk := key (fun _ => 0) C₁ hs
    have h0 : (C₁.1.filter ((0 : Fin 3) ∈ ·)).card = 1 := by decide +kernel
    have h1 : (C₁.1.filter ((1 : Fin 3) ∈ ·)).card = 0 := by decide +kernel
    have h2 : (C₁.1.filter ((2 : Fin 3) ∈ ·)).card = 0 := by decide +kernel
    have hm : C₁.1.card = 2 := by decide +kernel
    refine ⟨(hk 0).trans ?_, ?_⟩
    · rw [h0, hm]
      norm_num
    · have e1 : (triangulation 3).barycentre circleEdge hs 1 = (0 : UnitAddCircle) :=
        (hk 1).trans (by rw [h1]; simp)
      have e2 : (triangulation 3).barycentre circleEdge hs 2 = (0 : UnitAddCircle) :=
        (hk 2).trans (by rw [h2]; simp)
      simp [shearCutoff, e1, e2]
  · obtain ⟨⟨b, C⟩, hbC⟩ := (bijective_image_cubeVertex 3).2 ⟨s, hs⟩
    obtain rfl : C.1.image (cubeVertex b) = s := congrArg Subtype.val hbC
    have hpos := ((shearCutoff_mem_Icc ((triangulation 3).barycentre _ hs)).1).lt_of_ne' hcut
    have hm : 0 < C.1.card := Finset.card_pos.2 ⟨∅, C.2.1⟩
    have hm8 : C.1.card ≤ 8 := C.1.card_le_univ.trans (by simp)
    have hzero : ∀ j : Fin 3, j ≠ 0 → b j = 0 ∧ (C.1.filter (j ∈ ·)).card = 0 := by
      intro j hj
      have hc : (C.1.filter (j ∈ ·)).card < C.1.card := Finset.card_lt_card
        (Finset.filter_ssubset.2 ⟨∅, C.2.1, Finset.notMem_empty j⟩)
      obtain ⟨t, ht, -, hlt⟩ := exists_coord_eq hpos hj
      rw [key b C hs j] at ht
      have h' : ((((b j : ℕ) + ((C.1.filter (j ∈ ·)).card : ℝ) / C.1.card) / 3 - t : ℝ) :
          UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, ht, sub_self]
      obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h'
      rw [zsmul_eq_mul, mul_one] at hz
      set N : ℤ := (b j : ℕ) * C.1.card + (C.1.filter (j ∈ ·)).card - z * (3 * C.1.card) with hN
      have hN' : (N : ℝ) = t * (3 * C.1.card) := by
        rw [hN]
        push_cast
        rw [hz]
        field_simp
        ring
      have hcard : (C.1.card : ℝ) ≤ 8 := by exact_mod_cast hm8
      have hcard0 : (0 : ℝ) ≤ (C.1.card : ℝ) := Nat.cast_nonneg _
      have hNabs : |(N : ℝ)| < 1 := by
        rw [hN', abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * C.1.card)]
        nlinarith [abs_nonneg t]
      have hN0 : N = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hNabs)
      have hb3 := (b j).isLt
      have hlt3 : ((b j : ℕ) : ℤ) * C.1.card + (C.1.filter (j ∈ ·)).card < 3 * C.1.card := by
        nlinarith [show ((b j : ℕ) : ℤ) ≤ 2 by omega,
          (by exact_mod_cast hc : ((C.1.filter (j ∈ ·)).card : ℤ) < C.1.card)]
      have hz0 : z = 0 := by
        rw [hN] at hN0
        by_contra hz0
        rcases lt_or_gt_of_ne hz0 with h | h
        · nlinarith
        · nlinarith
      rw [hN, hz0, zero_mul, sub_zero] at hN0
      have hsum : ((b j : ℕ) : ℤ) * C.1.card = 0 ∧ ((C.1.filter (j ∈ ·)).card : ℤ) = 0 :=
        (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 hN0
      refine ⟨Fin.ext ?_, by exact_mod_cast hsum.2⟩
      show (b j : ℕ) = 0
      have := hsum.1
      rcases mul_eq_zero.1 this with h | h <;> omega
    obtain ⟨hb1, hc1⟩ := hzero 1 one_ne_zero
    obtain ⟨hb2, hc2⟩ := hzero 2 (by decide)
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc1 hc2
    rw [key b C hs 0]
    rcases basedChain_eq_of_forall_notMem C (fun S hS => ⟨hc1 hS, hc2 hS⟩) with hC | hC
    · have h0 : (C.1.filter ((0 : Fin 3) ∈ ·)).card = 0 := by rw [hC]; decide
      rw [h0, Nat.cast_zero, zero_div, add_zero]
      by_cases hb0 : b 0 = 0
      · exact ⟨1, by norm_num, by simp [hb0, AddCircle.coe_period]⟩
      · refine ⟨_, ⟨?_, ?_⟩, rfl⟩
        · have : (1 : ℝ) ≤ (b 0 : ℕ) := by
            exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => hb0 (Fin.ext h)
          linarith
        · have : ((b 0 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show (b 0 : ℕ) ≤ 2 by omega)
          linarith
    · have h0 : (C.1.filter ((0 : Fin 3) ∈ ·)).card = 1 := by rw [hC]; decide
      have hcard : C.1.card = 2 := by rw [hC]; decide
      rw [h0, hcard]
      have hb0 : b 0 ≠ 0 := fun hb0 => by
        refine hne ?_
        have : b = fun _ => 0 := funext fun j => by fin_cases j <;> assumption
        rw [this, hC]
        rfl
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩
      · have : (1 : ℝ) ≤ (b 0 : ℕ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => hb0 (Fin.ext h)
        push_cast
        linarith
      · have : ((b 0 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show (b 0 : ℕ) ≤ 2 by omega)
        push_cast
        linarith

end TorusKuhn
