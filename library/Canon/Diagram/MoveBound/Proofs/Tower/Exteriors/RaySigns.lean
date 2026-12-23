/-
The sense in which the rays of a tube turn.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.TubeRays
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.Sections

/-!
# The sense in which the rays of a tube turn

The space at an edge has the coordinates along the edge and across it.  Across the edge the ray in
the direction of a point of the circle is a positive multiple of that point moved by a small amount
that varies slowly, so when the point moves a little forwards the ray turns forwards about the edge.
In the lower quarter of an edge nothing is moved, and every half turn goes forwards about each
vector that crosses the plane at the vertex forwards.

## Main results

* `LowDimensionalTopology.Tower.Tube.inner_cross_rayDir_pos_of_le`: half turns near a vertex.
* `LowDimensionalTopology.Tower.Tube.exists_inner_cross_rayDir_pos`: short arcs along the edges.

This file contains auxiliary lemmas only.
-/

open Set Reidemeister
open Knot (cross)
open scoped Real RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology.Tower.Tube

variable {k n : ℕ} {v : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3)}
  {ν : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ}
  {o : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3)}
  {π₂ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℝ}

/-- The triple product is the determinant of the coordinates times that of the basis. -/
theorem inner_cross_combination (d x y : EuclideanSpace ℝ (Fin 3)) (c p q c₁ p₁ q₁ c₂ p₂ q₂ : ℝ) :
    ⟪c • d + p • x + q • (x + y), cross (c₁ • d + p₁ • x + q₁ • (x + y))
        (c₂ • d + p₂ • x + q₂ • (x + y))⟫ =
      (c * (p₁ * q₂ - q₁ * p₂) - p * (c₁ * q₂ - q₁ * c₂) + q * (c₁ * p₂ - p₁ * c₂)) *
        ⟪d, cross x y⟫ := by
  simp [cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three]
  ring

/-- A vector is read off its position along and across an edge. -/
theorem exists_eq_add_of_across (hfr : IsTubeFrame (cyclicNext (Fin k) n) v ν o)
    (a : Fin k × ZMod n) (hπ : π₂ (v (cyclicNext (Fin k) n a) - v a) = 0)
    (hπo : ∀ i, π₂ (o a i) = refTriangle i) (z : EuclideanSpace ℝ (Fin 3)) :
    ∃ c : ℝ, z = c • (v (cyclicNext (Fin k) n a) - v a) + (π₂ z).1 • o a 0 +
      (π₂ z).2 • (o a 0 + o a 1) := by
  set d₀ := v (cyclicNext (Fin k) n a) - v a with hd₀
  have hy : ∀ y : ℝ × ℝ, π₂ (y.1 • o a 0 + y.2 • (o a 0 + o a 1)) = y := fun y => by
    simp [map_add, map_smul, hπo, refTriangle]
  have hk : Module.finrank ℝ (LinearMap.ker π₂) = 1 := by
    have h := π₂.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 fun y => ⟨_, hy y⟩, finrank_top] at h
    simp at h
    omega
  have hne : (⟨d₀, hπ⟩ : LinearMap.ker π₂) ≠ 0 := fun h => by
    have h0 : d₀ = 0 := congrArg Subtype.val h
    exact (hfr.out a).ne' (by rw [← hd₀, h0, map_zero])
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hk hne
    ⟨z - ((π₂ z).1 • o a 0 + (π₂ z).2 • (o a 0 + o a 1)), by
      rw [LinearMap.mem_ker, map_sub, hy, sub_self]⟩
  refine ⟨c, ?_⟩
  have hc' : c • d₀ = z - ((π₂ z).1 • o a 0 + (π₂ z).2 • (o a 0 + o a 1)) :=
    congrArg Subtype.val hc
  rw [hc', add_assoc, sub_add_cancel]

/-- Across an edge a ray is its point of the plane moved by the upper shares. -/
theorem map_rayOffset_across {o₀ o₁ : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hπo : ∀ i, π₂ (o₀ i) = refTriangle i) (T : ℝ) (y : ℝ × ℝ) :
    π₂ (rayOffset o₀ o₁ T y) = y + ∑ i, upperShare (T * planeGauge y, planeWeights y) i •
      (π₂ (o₁ i) - refTriangle i) := by
  have h : ∑ i, planeWeights y i • refTriangle i = y := by
    conv_rhs => rw [← planeWeights_eq_point y]
    simp [Fin.sum_univ_three, refTriangle]
    constructor <;> ring
  conv_rhs =>
    arg 1
    rw [← h]
  rw [← Finset.sum_add_distrib]
  rw [rayOffset, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_smul, map_smul, hπo]
  module

/-- The ray of a direction is a positive multiple of that of its point on the unit circle. -/
theorem rayDir_eq_smul (a : Fin k × ZMod n) (t : ℝ) (u : Circle) :
    rayDir o a t u = (planeGauge (planeCoord u))⁻¹ •
      rayOffset (o a) (o (cyclicNext (Fin k) n a)) (unitRamp (2 * t - 1 / 2)) (planeCoord u) :=
  rayOffset_smul _ _ _ (inv_nonneg.2 (planeGauge_nonneg _)) _

/-- The sine is the area of two points of the circle. -/
theorem planeCoord_mul_exp (u : Circle) (β : ℝ) :
    (planeCoord u).1 * (planeCoord (u * Circle.exp β : Circle)).2 -
      (planeCoord u).2 * (planeCoord (u * Circle.exp β : Circle)).1 = Real.sin β := by
  have h : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe u
  simp only [planeCoord, Circle.coe_mul, Circle.coe_exp, Complex.mul_re, Complex.mul_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination Real.sin β * h

/-- The sign of two rays is that of their area across the edge. -/
theorem inner_cross_rayDir_pos (hfr : IsTubeFrame (cyclicNext (Fin k) n) v ν o)
    (hpos : ∀ a, 0 < ⟪v (cyclicNext (Fin k) n a) - v a, cross (o a 0) (o a 1)⟫)
    {a : Fin k × ZMod n} (hπ : π₂ (v (cyclicNext (Fin k) n a) - v a) = 0)
    (hπo : ∀ i, π₂ (o a i) = refTriangle i) {t : ℝ} {u u' : Circle} {P P' : ℝ × ℝ}
    (hP : π₂ (rayOffset (o a) (o (cyclicNext (Fin k) n a)) (unitRamp (2 * t - 1 / 2))
      (planeCoord u)) = P)
    (hP' : π₂ (rayOffset (o a) (o (cyclicNext (Fin k) n a)) (unitRamp (2 * t - 1 / 2))
      (planeCoord u')) = P') (hdet : 0 < P.1 * P'.2 - P.2 * P'.1) :
    0 < ⟪v (cyclicNext (Fin k) n a) - v a, cross (rayDir o a t u) (rayDir o a t u')⟫ := by
  obtain ⟨c₁, h₁⟩ := exists_eq_add_of_across hfr a hπ hπo
    (rayOffset (o a) (o (cyclicNext (Fin k) n a)) (unitRamp (2 * t - 1 / 2)) (planeCoord u))
  obtain ⟨c₂, h₂⟩ := exists_eq_add_of_across hfr a hπ hπo
    (rayOffset (o a) (o (cyclicNext (Fin k) n a)) (unitRamp (2 * t - 1 / 2)) (planeCoord u'))
  rw [hP] at h₁
  rw [hP'] at h₂
  set g := (planeGauge (planeCoord u))⁻¹
  set g' := (planeGauge (planeCoord u'))⁻¹
  have hg : 0 < g := inv_pos.2 (planeGauge_planeCoord_pos (Circle.coe_ne_zero u))
  have hg' : 0 < g' := inv_pos.2 (planeGauge_planeCoord_pos (Circle.coe_ne_zero u'))
  have e := inner_cross_combination (v (cyclicNext (Fin k) n a) - v a) (o a 0) (o a 1)
    1 0 0 (g * c₁) (g * P.1) (g * P.2) (g' * c₂) (g' * P'.1) (g' * P'.2)
  simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero] at e
  rw [rayDir_eq_smul, rayDir_eq_smul, h₁, h₂]
  simp only [smul_add, smul_smul] at e ⊢
  rw [e]
  refine mul_pos ?_ (hpos a)
  nlinarith [mul_pos (mul_pos hg hg') hdet]

/-- **Near a vertex every half turn of the rays goes forwards** about each vector that crosses the
plane there forwards. -/
theorem inner_cross_rayDir_pos_of_le (hfr : IsTubeFrame (cyclicNext (Fin k) n) v ν o)
    (hpos : ∀ a, 0 < ⟪v (cyclicNext (Fin k) n a) - v a, cross (o a 0) (o a 1)⟫)
    (a : Fin k × ZMod n) {t : ℝ} (ht : t ≤ 1 / 4) {d : EuclideanSpace ℝ (Fin 3)} (hd : 0 < ν a d)
    (u : Circle) {β : ℝ} (hβ : β ∈ Ioo 0 π) :
    0 < ⟪d, cross (rayDir o a t u) (rayDir o a t (u * Circle.exp β))⟫ := by
  obtain ⟨α, π₂, -, hπ, hπo'⟩ := hfr.across a
  have hπo := fun i => (hπo' i).1
  have hT : unitRamp (2 * t - 1 / 2) = 0 := by
    rw [unitRamp, max_eq_left ((min_le_right _ _).trans (by linarith))]
  have hflat : ∀ w : Circle,
      ν a (rayOffset (o a) (o (cyclicNext (Fin k) n a)) 0 (planeCoord w)) = 0 := fun w => by
    simp [rayOffset_zero, hfr.flat]
  have hπw : ∀ w : Circle,
      π₂ (rayOffset (o a) (o (cyclicNext (Fin k) n a)) 0 (planeCoord w)) = planeCoord w := by
    intro w
    rw [rayOffset_zero, map_sum]
    conv_rhs => rw [← planeWeights_eq_point (planeCoord w)]
    simp [Fin.sum_univ_three, hπo, refTriangle]
    constructor <;> ring
  have hedge := inner_cross_rayDir_pos hfr hpos hπ hπo (t := t) (u := u)
    (u' := u * Circle.exp β) (by rw [hT, hπw]) (by rw [hT, hπw])
    (by rw [planeCoord_mul_exp]; exact Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2)
  -- both rays lie in the plane at the vertex
  have hplane : ∀ w : Circle, ∃ p q : ℝ, rayDir o a t w = p • o a 0 + q • (o a 0 + o a 1) := by
    intro w
    obtain ⟨c, hc⟩ := exists_eq_add_of_across hfr a hπ hπo (rayDir o a t w)
    have hνd : ν a (rayDir o a t w) = 0 := by
      rw [rayDir_eq_smul, hT, map_smul, hflat, smul_zero]
    have h := congrArg (ν a) hc
    rw [hνd, map_add, map_add, map_smul, map_smul, map_smul, map_add, hfr.flat, hfr.flat] at h
    have : c = 0 := by
      simp only [smul_eq_mul, add_zero, mul_zero] at h
      exact (mul_eq_zero.1 h.symm).resolve_right (hfr.out a).ne'
    exact ⟨_, _, by rw [hc, this, zero_smul, zero_add]⟩
  obtain ⟨p₁, q₁, h₁⟩ := hplane u
  obtain ⟨p₂, q₂, h₂⟩ := hplane (u * Circle.exp β)
  obtain ⟨c, hc⟩ := exists_eq_add_of_across hfr a hπ hπo d
  have hc0 : 0 < c := by
    have h := congrArg (ν a) hc
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_add, hfr.flat, hfr.flat] at h
    simp only [smul_eq_mul, add_zero, mul_zero] at h
    exact pos_of_mul_pos_left (h ▸ hd) (hfr.out a).le
  have e := inner_cross_combination (v (cyclicNext (Fin k) n a) - v a) (o a 0) (o a 1)
  have e₁ := e 1 0 0 0 p₁ q₁ 0 p₂ q₂
  have e₂ := e c (π₂ d).1 (π₂ d).2 0 p₁ q₁ 0 p₂ q₂
  simp only [one_smul, zero_smul, zero_add, add_zero, zero_mul, mul_zero, sub_self, sub_zero,
    one_mul] at e₁ e₂
  rw [h₁, h₂, e₁] at hedge
  rw [hc, h₁, h₂, e₂, mul_assoc]
  exact mul_pos hc0 hedge

/-- **Short arcs of the rays go forwards** about the edge, all along it. -/
theorem exists_inner_cross_rayDir_pos (hfr : IsTubeFrame (cyclicNext (Fin k) n) v ν o)
    (hpos : ∀ a, 0 < ⟪v (cyclicNext (Fin k) n a) - v a, cross (o a 0) (o a 1)⟫) :
    ∃ δ > 0, ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, ∀ β ∈ Ioo (0 : ℝ) δ,
      0 < ⟪v (cyclicNext (Fin k) n a) - v a,
        cross (rayDir o a t u) (rayDir o a t (u * Circle.exp β))⟫ := by
  refine ⟨1, one_pos, fun a t _ u β hβ => ?_⟩
  obtain ⟨α, π₂, -, hπ, hπo⟩ := hfr.across a
  set T := unitRamp (2 * t - 1 / 2)
  have hT : |T| ≤ 1 := abs_le.2
    ⟨by linarith [show (0 : ℝ) ≤ T from le_max_left _ _], max_le zero_le_one (min_le_left _ _)⟩
  set u' := u * Circle.exp β
  set p := planeCoord (u : ℂ)
  set p' := planeCoord (u' : ℂ)
  have hn : ‖p‖ ≤ 1 := max_le ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe u))
    ((Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe u))
  have hD : ‖p' - p‖ ≤ β := by
    have h : ‖(u' : ℂ) - u‖ ≤ β := by
      rw [Circle.coe_mul, Circle.coe_exp, ← mul_sub_one, norm_mul, Circle.norm_coe, one_mul,
        mul_comm]
      simpa [abs_of_pos hβ.1] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := β)
    exact max_le ((Complex.abs_re_le_norm ((u' : ℂ) - u)).trans h)
      ((Complex.abs_im_le_norm ((u' : ℂ) - u)).trans h)
  set e := fun i => π₂ (o (cyclicNext (Fin k) n a) i) - refTriangle i
  set s := fun y => upperShare (T * planeGauge y, planeWeights y)
  set m := fun y => ∑ i, s y i • e i
  have he : ∀ i, |(e i).1| ≤ 1 / 500 ∧ |(e i).2| ≤ 1 / 500 := fun i =>
    ⟨(norm_fst_le _).trans (hπo i).2, (norm_snd_le _).trans (hπo i).2⟩
  have hs : ∀ i, |s p i| ≤ 2 := fun i => by
    rw [abs_of_nonneg (show 0 ≤ s p i from le_min (planeWeights_nonneg p i) (le_max_left _ _))]
    refine (min_le_left _ _).trans ?_
    have h0 : planeWeights (0 : ℝ × ℝ) i = 0 := by fin_cases i <;> simp [planeWeights]
    have h := (abs_le.1 (abs_planeWeights_sub_le p 0 i)).2
    rw [h0, sub_zero, sub_zero] at h
    linarith
  have hds : ∀ i, |s p' i - s p i| ≤ 12 * β := fun i => by
    refine (abs_upperShare_sub_le _ _ i).trans ?_
    have hg : |T * planeGauge p' - T * planeGauge p| ≤ 6 * β := by
      rw [← mul_sub, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hT).trans
        ((abs_planeGauge_sub_le p' p).trans (by linarith))
    linarith [abs_planeWeights_sub_le p' p 0, abs_planeWeights_sub_le p' p 1,
      abs_planeWeights_sub_le p' p 2]
  -- the moved points stay close to the points and move slowly
  have hm : ∀ (f : Fin 3 → ℝ) (x : Fin 3 → ℝ) (K : ℝ), (∀ i, |f i| ≤ K) →
      (∀ i, |x i| ≤ 1 / 500) → |∑ i, f i * x i| ≤ 3 * K / 500 := fun f x K hf hx => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => (abs_mul (f i) (x i)).trans_le
        (mul_le_mul (hf i) (hx i) (abs_nonneg _) ((abs_nonneg _).trans (hf i)))).trans_eq ?_)
    simp
    ring
  have hm₁ : |(m p).1| ≤ 6 / 500 := by
    simpa [m, Prod.fst_sum, two_mul] using
      (hm (s p) (fun i => (e i).1) 2 hs fun i => (he i).1).trans (by norm_num)
  have hm₂ : |(m p).2| ≤ 6 / 500 := by
    simpa [m, Prod.snd_sum, two_mul] using
      (hm (s p) (fun i => (e i).2) 2 hs fun i => (he i).2).trans (by norm_num)
  have hd₁ : |(m p').1 - (m p).1| ≤ 36 * β / 500 := by
    simp only [m, Prod.fst_sum, Prod.smul_fst, smul_eq_mul, ← Finset.sum_sub_distrib, ← sub_mul]
    exact (hm _ (fun i => (e i).1) _ hds fun i => (he i).1).trans_eq (by ring)
  have hd₂ : |(m p').2 - (m p).2| ≤ 36 * β / 500 := by
    simp only [m, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, ← Finset.sum_sub_distrib, ← sub_mul]
    exact (hm _ (fun i => (e i).2) _ hds fun i => (he i).2).trans_eq (by ring)
  refine inner_cross_rayDir_pos hfr hpos hπ (fun i => (hπo i).1) (P := p + m p) (P' := p' + m p')
    (map_rayOffset_across (fun i => (hπo i).1) _ _) (map_rayOffset_across (fun i => (hπo i).1) _ _)
    ?_
  have hsin : β / 2 < Real.sin β := by
    linarith [Real.sin_gt_sub_cube hβ.1, hβ.1,
      pow_le_of_le_one hβ.1.le hβ.2.le three_ne_zero]
  have hdet : p.1 * p'.2 - p.2 * p'.1 = Real.sin β := planeCoord_mul_exp u β
  have hb : ∀ {x y A B : ℝ}, |x| ≤ A → |y| ≤ B → |x * y| ≤ A * B := fun {x y A B} hx hy => by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have hp₁ : |p.1 + (m p).1| ≤ 1 + 6 / 500 :=
    (abs_add_le _ _).trans (add_le_add ((norm_fst_le p).trans hn) hm₁)
  have hp₂ : |p.2 + (m p).2| ≤ 1 + 6 / 500 :=
    (abs_add_le _ _).trans (add_le_add ((norm_snd_le p).trans hn) hm₂)
  have b₁ := abs_le.1 (hb hm₁ (show |p'.2 - p.2| ≤ β from (norm_snd_le (p' - p)).trans hD))
  have b₂ := abs_le.1 (hb hm₂ (show |p'.1 - p.1| ≤ β from (norm_fst_le (p' - p)).trans hD))
  have b₃ := abs_le.1 (hb hp₁ hd₂)
  have b₄ := abs_le.1 (hb hp₂ hd₁)
  simp only [Prod.fst_add, Prod.snd_add]
  have key : (p.1 + (m p).1) * (p'.2 + (m p').2) - (p.2 + (m p).2) * (p'.1 + (m p').1) =
      (p.1 * p'.2 - p.2 * p'.1) + (m p).1 * (p'.2 - p.2) - (m p).2 * (p'.1 - p.1) +
        (p.1 + (m p).1) * ((m p').2 - (m p).2) - (p.2 + (m p).2) * ((m p').1 - (m p).1) := by
    ring
  linarith [hβ.1]

end LowDimensionalTopology.Tower.Tube
