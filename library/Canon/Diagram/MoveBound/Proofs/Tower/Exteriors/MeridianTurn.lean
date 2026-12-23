/-
A small circle round an edge links its polygon once.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.PolygonLinking
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.Sections

/-!
# The meridian of an edge

A small circle turning about the middle of an edge links all small roundings of the polygon once,
positively: near the middle the integrand of the Gauss integral is that of a line and a circle
about it, and the rest of the polygon is far away.

## Main results

* `LowDimensionalTopology.Tower.eventually_linksTimes_meridian`.

This file contains auxiliary lemmas only.
-/

open Set Filter Reidemeister
open Knot (cross)
open scoped Topology RealInnerProductSpace ContDiff

noncomputable section

namespace LowDimensionalTopology.Tower

open Tube

variable {k m : ℕ} {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} {i : Fin k}
  {d b : EuclideanSpace ℝ (Fin 3)}

/-- The Gauss integrand in Euclidean terms. -/
theorem gaussIntegrand_coords3 (x y z : EuclideanSpace ℝ (Fin 3)) :
    GaussLinking.gaussIntegrand (Knot.coords3 x) (Knot.coords3 y) (Knot.coords3 z) =
      ⟪cross x y, z⟫ / ‖z‖ ^ 3 := by
  rw [GaussLinking.gaussIntegrand, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  congr 1
  · simp [GaussLinking.det3, Knot.coords3_apply, cross,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    ring
  · congr 2
    simp [GaussLinking.dot3, Knot.coords3_apply]
    ring

/-- The velocity of a turning vector. -/
theorem hasDerivAt_turn (hd : ‖d‖ = 1) (hdb : ⟪d, b⟫ = 0) (φ : ℝ) :
    HasDerivAt (Tube.turn d b) (cross d (Tube.turn d b φ)) φ := by
  refine (((Real.hasDerivAt_cos φ).smul_const b).add
    ((Real.hasDerivAt_sin φ).smul_const (cross d b))).congr_deriv ?_
  rw [cross_turn hd hdb]
  module

/-- The integrand of a line and a circle about it. -/
theorem gaussIntegrand_line_circle (hd : ‖d‖ = 1) (hb : ‖b‖ = 1) (hdb : ⟪d, b⟫ = 0)
    (l w ε φ : ℝ) :
    GaussLinking.gaussIntegrand (Knot.coords3 (l • d))
        (Knot.coords3 (ε • cross d (Tube.turn d b φ)))
        (Knot.coords3 (w • d - ε • Tube.turn d b φ)) =
      l * ε ^ 2 / Real.sqrt (w ^ 2 + ε ^ 2) ^ 3 := by
  obtain ⟨hn, ho⟩ := turn_orthonormal hd hb hdb φ
  have hl : cross (l • d) (ε • cross d (Tube.turn d b φ)) = -(l * ε) • Tube.turn d b φ := by
    rw [cross_smul, show cross (l • d) (cross d (Tube.turn d b φ)) =
      l • cross d (cross d (Tube.turn d b φ)) by simp [Knot.cross_eq_crossProduct],
      cross_cross hd ho]
    module
  have hz : ‖w • d - ε • Tube.turn d b φ‖ = Real.sqrt (w ^ 2 + ε ^ 2) := by
    refine (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt ?_)
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, ho, norm_smul, norm_smul,
      hd, hn, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
    ring
  rw [gaussIntegrand_coords3, hl, hz]
  congr 1
  simp only [inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm d (Tube.turn d b φ), ho, real_inner_self_eq_norm_sq, hn]
  ring

/-- The line part of the integral with a small circle. -/
theorem integral_line_part {a L ε : ℝ} (ha : a ≠ 0) (hL : 0 < L) (hε : 0 < ε) :
    ∫ u in (1 / 4 / a)..(3 / 4 / a),
        a * L * ε ^ 2 / Real.sqrt (((u * a - 1 / 2) * L) ^ 2 + ε ^ 2) ^ 3 =
      L / 2 / Real.sqrt (L ^ 2 / 16 + ε ^ 2) := by
  set A := a ^ 2 * L ^ 2 with hA
  set B := -(a * L ^ 2 / 2) with hB
  set C := L ^ 2 / 4 + ε ^ 2 with hC
  have hΔ : A * C - B ^ 2 = a ^ 2 * L ^ 2 * ε ^ 2 := by simp only [A, B, C]; ring
  have hq : ∀ u, A * u ^ 2 + 2 * B * u + C = ((u * a - 1 / 2) * L) ^ 2 + ε ^ 2 := fun u => by
    simp only [A, B, C]; ring
  have hpos : ∀ u, 0 < A * u ^ 2 + 2 * B * u + C := fun u => by rw [hq]; positivity
  have hΔ0 : A * C - B ^ 2 ≠ 0 := by rw [hΔ]; positivity
  have hD := fun u => (hasDerivAt_primitive_inv_cube hΔ0 (hpos u)).const_mul
    (a * L * ε ^ 2)
  simp only [hq, hΔ, mul_one_div] at hD
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hD u)
    (Continuous.intervalIntegrable (continuous_const.div (by fun_prop)
      fun u => (pow_pos (Real.sqrt_pos.2 (by positivity)) 3).ne') _ _)]
  rw [show 3 / 4 / a * a = 3 / 4 by field_simp, show 1 / 4 / a * a = 1 / 4 by field_simp,
    show ((3 / 4 - 1 / 2) * L : ℝ) ^ 2 = L ^ 2 / 16 by ring,
    show ((1 / 4 - 1 / 2) * L : ℝ) ^ 2 = L ^ 2 / 16 by ring]
  have : 0 < Real.sqrt (L ^ 2 / 16 + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
  simp only [A, B]
  field_simp
  ring

/-- The circle of radius `ε` about the middle of the first edge of a component. -/
def meridian (v b : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (i : Fin k) (ε φ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  polyCurve v i (1 / 2) + ε • Tube.turn
    (‖edgeVec (cyclicNext (Fin k) m) v (i, 0)‖⁻¹ • edgeVec (cyclicNext (Fin k) m) v (i, 0))
    (b (i, 0)) φ

/-- On the first edge the polygon is a segment through its middle. -/
theorem polyCurve_sub_half (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (i : Fin k) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    polyCurve v i x - polyCurve v i (1 / 2) =
      (x - 1 / 2) • edgeVec (cyclicNext (Fin k) m) v (i, 0) := by
  have e : ∀ y ∈ Icc (0 : ℝ) 1, polyCurve v i y =
      v (i, 0) + y • edgeVec (cyclicNext (Fin k) m) v (i, 0) := fun y hy => by
    have := polyCurve_intCast_add v i 0 hy
    simpa [edgePoint_eq_add, edgeVec] using this
  rw [e x hx, e (1 / 2) ⟨by norm_num, by norm_num⟩]
  module

/-- The rest of the polygon stays away from the middle of an edge. -/
theorem exists_pos_le_norm_sub_half [NeZero m] (hv : IsEmbedded (cyclicNext (Fin k) m) v) :
    ∃ ρ > 0, ∀ x ∈ Icc (3 / 4 : ℝ) (m + 1 / 4),
      ρ ≤ ‖polyCurve v i x - polyCurve v i (1 / 2)‖ := by
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (NeZero.pos m)
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by linarith : (3 / 4 : ℝ) ≤ m + 1 / 4))
    ((continuous_polyCurve v i).sub continuous_const).norm.continuousOn
    (f := fun x => ‖polyCurve v i x - polyCurve v i (1 / 2)‖)
  refine ⟨_, norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_), fun x hx => hmin hx⟩
  rw [polyCurve_eq_edgePoint, polyCurve_eq_edgePoint v i (1 / 2)] at h
  obtain ⟨e₁, e₂⟩ := hv _ _ _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ h
  have hhalf : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.2 ⟨by norm_num, by norm_num⟩
  rw [Int.fract, Int.fract, hhalf] at e₂
  simp only [Prod.mk.injEq, true_and, hhalf] at e₁
  obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).1 e₁
  have hzR : -(⌊x₀⌋ : ℝ) = m * z := by
    have : ((0 - ⌊x₀⌋ : ℤ) : ℝ) = ((m * z : ℤ) : ℝ) := by exact_mod_cast hz
    push_cast at this
    linarith
  push_cast at e₂
  have hz1 : z ≤ -1 := by
    by_contra hc
    have : (0 : ℝ) ≤ z := by exact_mod_cast (show (0 : ℤ) ≤ z by omega)
    nlinarith [hx₀.1]
  have : (z : ℝ) ≤ -1 := by exact_mod_cast hz1
  nlinarith [hx₀.2]

/-- The meridian circle has velocity across the edge. -/
theorem hasDerivAt_meridian {b : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u = ‖edgeVec (cyclicNext (Fin k) m) v (i, 0)‖⁻¹ • edgeVec (cyclicNext (Fin k) m) v (i, 0))
    (hun : ‖u‖ = 1) (hub : ⟪u, b (i, 0)⟫ = 0) (ε φ : ℝ) :
    HasDerivAt (fun y => Knot.coords3 (meridian v b i ε y))
      (Knot.coords3 (ε • cross u (Tube.turn u (b (i, 0)) φ))) φ := by
  subst hu
  exact Knot.coords3.hasFDerivAt.comp_hasDerivAt φ
    (((hasDerivAt_turn hun hub φ).const_smul ε).const_add _)

/-- Near the middle the Gauss integral with a small circle is that of a line. -/
theorem integral_meridian_near [NeZero m] {b : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    (he0 : edgeVec (cyclicNext (Fin k) m) v (i, 0) ≠ 0) (hb : ‖b (i, 0)‖ = 1)
    (hdb : ⟪edgeVec (cyclicNext (Fin k) m) v (i, 0), b (i, 0)⟫ = 0)
    {θ' ε : ℝ} (hθ' : 0 < θ') (hθ'4 : θ' ≤ 1 / 4) (hε : 0 < ε) :
    let a := (m : ℝ) / (2 * Real.pi)
    let L := ‖edgeVec (cyclicNext (Fin k) m) v (i, 0)‖
    (∫ s in (1 / 4 / a)..(3 / 4 / a), ∫ φ in (0 : ℝ)..(2 * Real.pi),
      GaussLinking.gaussIntegrand (deriv (roundedCoords θ' v i) s)
        (deriv (fun φ => Knot.coords3 (meridian v b i ε φ)) φ)
        (roundedCoords θ' v i s - Knot.coords3 (meridian v b i ε φ))) =
      2 * Real.pi * (L / 2 / Real.sqrt (L ^ 2 / 16 + ε ^ 2)) := by
  intro a L
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have ha : a = (m : ℝ) / (2 * Real.pi) := rfl
  have ha0 : 0 < a := by positivity
  set e := edgeVec (cyclicNext (Fin k) m) v (i, 0)
  have hL : 0 < L := norm_pos_iff.2 he0
  set u := L⁻¹ • e with hu
  have hun : ‖u‖ = 1 := norm_inv_smul he0
  have hub : ⟪u, b (i, 0)⟫ = 0 := by rw [hu, real_inner_smul_left, hdb, mul_zero]
  set G := fun φ => Knot.coords3 (meridian v b i ε φ)
  rw [← integral_line_part ha0.ne' hL hε, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le (by gcongr; norm_num), mem_Icc, div_le_iff₀ ha0, le_div_iff₀ ha0] at hs
  have hfl : ⌊s * a⌋ = 0 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
  have habs : θ' ≤ |s * a - round (s * a)| := by
    rw [abs_sub_round_eq_min, Int.fract, hfl]
    push_cast
    exact le_min (by linarith) (by linarith)
  have hd : deriv (roundedCoords θ' v i) s = Knot.coords3 ((a * L) • u) := by
    rw [(hasDerivAt_roundedCoords (hasDerivAt_roundedCurve_of_le hθ' hθ'4 v i habs)).deriv, hfl,
      mul_smul, hu, smul_inv_smul₀ hL.ne', ha]
    simp [e, edgeVec, cyclicNext]
  have hval : ∀ φ, roundedCoords θ' v i s - G φ =
      Knot.coords3 (((s * a - 1 / 2) * L) • u - ε • Tube.turn u (b (i, 0)) φ) := fun φ => by
    simp only [roundedCoords, G, ← ha, meridian, ← map_sub]
    congr 1
    rw [roundedCurve_eq_polyCurve hθ' v i habs, ← sub_sub,
      polyCurve_sub_half v i ⟨by linarith, by linarith⟩, mul_smul, hu, smul_inv_smul₀ hL.ne']
  simp only [hd, hval, (hasDerivAt_meridian hu hun hub ε _).deriv, G,
    gaussIntegrand_line_circle hun hb hub]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-- Away from the middle the Gauss integral with a small circle is small. -/
theorem abs_integral_meridian_far [NeZero m] {b : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    (he0 : edgeVec (cyclicNext (Fin k) m) v (i, 0) ≠ 0) (hb : ‖b (i, 0)‖ = 1)
    (hdb : ⟪edgeVec (cyclicNext (Fin k) m) v (i, 0), b (i, 0)⟫ = 0)
    {θ' ε ρ L₁ : ℝ} (hθ' : 0 < θ') (hθ'4 : θ' ≤ 1 / 4) (hρ : 0 < ρ) (hε : 0 < ε) (hερ : ε ≤ ρ / 4)
    (hL₁ : ∀ a, ‖v (cyclicNext (Fin k) m a) - v a‖ ≤ L₁)
    (hfar : ∀ x ∈ Icc (3 / 4 : ℝ) (m + 1 / 4),
      ρ ≤ ‖polyCurve v i x - polyCurve v i (1 / 2)‖)
    (hnear : ∀ x, ‖roundedCurve θ' v i x - polyCurve v i x‖ ≤ ρ / 4)
    (hεC : 6 * ((m : ℝ) / (2 * Real.pi) * L₁) * ε / (ρ / 4) ^ 2 * (2 * Real.pi) * (2 * Real.pi) <
        Real.pi) :
    let a := (m : ℝ) / (2 * Real.pi)
    |∫ s in (3 / 4 / a)..(1 / 4 / a + 2 * Real.pi), ∫ φ in (0 : ℝ)..(2 * Real.pi),
      GaussLinking.gaussIntegrand (deriv (roundedCoords θ' v i) s)
        (deriv (fun φ => Knot.coords3 (meridian v b i ε φ)) φ)
        (roundedCoords θ' v i s - Knot.coords3 (meridian v b i ε φ))| < Real.pi := by
  intro a
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (NeZero.pos m)
  have ha : a = (m : ℝ) / (2 * Real.pi) := rfl
  have ha0 : 0 < a := by positivity
  have hL₁0 : 0 ≤ L₁ := (norm_nonneg _).trans (hL₁ (i, 0))
  set e := edgeVec (cyclicNext (Fin k) m) v (i, 0)
  set u := ‖e‖⁻¹ • e with hu
  have hun : ‖u‖ = 1 := norm_inv_smul he0
  have hub : ⟪u, b (i, 0)⟫ = 0 := by rw [hu, real_inner_smul_left, hdb, mul_zero]
  have hT : ∀ φ, ‖Tube.turn u (b (i, 0)) φ‖ = 1 := fun φ => (turn_orthonormal hun hb hub φ).1
  set G := fun φ => Knot.coords3 (meridian v b i ε φ)
  set f := fun s φ => GaussLinking.gaussIntegrand (deriv (roundedCoords θ' v i) s) (deriv G φ)
    (roundedCoords θ' v i s - G φ)
  set C := 6 * (a * L₁) * ε / (ρ / 4) ^ 2
  have hle : 3 / 4 / a ≤ 1 / 4 / a + 2 * Real.pi := by
    rw [div_le_iff₀ ha0, add_mul, div_mul_cancel₀ _ ha0.ne', ha,
      show 2 * Real.pi * ((m : ℝ) / (2 * Real.pi)) = m by field_simp]
    linarith
  have hbound : ∀ s ∈ Icc (3 / 4 / a) (1 / 4 / a + 2 * Real.pi), ∀ φ, |f s φ| ≤ C := by
    intro s hs φ
    refine abs_gaussIntegrand_le
      (norm_deriv_roundedCoords_le hθ' hθ'4 hL₁ s) ?_ (by positivity) ?_
    · rw [(hasDerivAt_meridian hu hun hub ε φ).deriv]
      refine (norm_coords3_le _).trans ?_
      have hc : ‖cross u (Tube.turn u (b (i, 0)) φ)‖ ≤ 1 := by
        obtain ⟨h1, h2⟩ := turn_orthonormal hun hb hub φ
        rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
          ← real_inner_self_eq_norm_sq, inner_cross_cross, h2, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, hun, h1]
        norm_num
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      exact mul_le_of_le_one_right hε.le hc
    · rw [mem_Icc, div_le_iff₀ ha0] at hs
      have hs2 : s * a ≤ m + 1 / 4 := by
        have := mul_le_mul_of_nonneg_right hs.2 ha0.le
        rw [add_mul, div_mul_cancel₀ _ ha0.ne', ha,
          show 2 * Real.pi * ((m : ℝ) / (2 * Real.pi)) = m by field_simp, ← ha] at this
        linarith
      have h1 := hfar (s * a) ⟨hs.1, hs2⟩
      have h2 := hnear (s * a)
      have h3 := norm_le_two_mul_norm_coords3
        (roundedCurve θ' v i (s * a) - meridian v b i ε φ)
      rw [map_sub] at h3
      have h4 : ‖meridian v b i ε φ - polyCurve v i (1 / 2)‖ = ε := by
        simp only [meridian, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        exact mul_eq_left₀ hε.ne' |>.2 (hT φ)
      have h5 := norm_sub_le_norm_sub_add_norm_sub (polyCurve v i (s * a))
        (roundedCurve θ' v i (s * a)) (polyCurve v i (1 / 2))
      have h6 := norm_sub_le_norm_sub_add_norm_sub (roundedCurve θ' v i (s * a))
        (meridian v b i ε φ) (polyCurve v i (1 / 2))
      rw [norm_sub_rev (polyCurve v i (s * a)) (roundedCurve θ' v i (s * a))] at h5
      simp only [roundedCoords, G, ← ha]
      linarith
  have h1 : ∀ s ∈ Set.uIoc (3 / 4 / a) (1 / 4 / a + 2 * Real.pi),
      ‖∫ φ in (0 : ℝ)..(2 * Real.pi), f s φ‖ ≤ C * (2 * Real.pi) := fun s hs => by
    rw [uIoc_of_le hle] at hs
    have := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun φ => f s φ)
      (a := (0 : ℝ)) (b := 2 * Real.pi)
      (C := C) fun φ _ => (Real.norm_eq_abs _).trans_le (hbound s (Ioc_subset_Icc_self hs) φ)
    rwa [sub_zero, abs_of_pos Real.two_pi_pos] at this
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
  rw [Real.norm_eq_abs] at h2
  refine lt_of_le_of_lt (h2.trans (mul_le_mul_of_nonneg_left (c := 2 * Real.pi) ?_
    (by positivity))) hεC
  rw [abs_of_nonneg (by linarith)]
  have : 1 / 4 / a ≤ 3 / 4 / a := by gcongr; norm_num
  linarith

/-- Twice a quotient near one half lies between one and two. -/
theorem line_part_bounds {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) (hεL : ε < L / 4) :
    2 * Real.pi < 2 * Real.pi * (L / 2 / Real.sqrt (L ^ 2 / 16 + ε ^ 2)) ∧
      2 * Real.pi * (L / 2 / Real.sqrt (L ^ 2 / 16 + ε ^ 2)) ≤ 2 * Real.pi * 2 := by
  have hs : 0 < Real.sqrt (L ^ 2 / 16 + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
  constructor
  · refine lt_mul_of_one_lt_right Real.two_pi_pos ((one_lt_div hs).2 ?_)
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ hs]
    have : L / 4 ≤ Real.sqrt (L ^ 2 / 16 + ε ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith

/-- **The meridian of an edge links once.** -/
theorem eventually_linksTimes_meridian [NeZero m] {b : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    (hv : IsEmbedded (cyclicNext (Fin k) m) v)
    (hb : ‖b (i, 0)‖ = 1) (hdb : ⟪edgeVec (cyclicNext (Fin k) m) v (i, 0), b (i, 0)⟫ = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), LinksTimes v i (meridian v b i ε) 1 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hpi := Real.pi_pos
  set e := edgeVec (cyclicNext (Fin k) m) v (i, 0)
  have he0 : e ≠ 0 := fun h => hv.ne_next (i, 0) (sub_eq_zero.1 h).symm
  set L := ‖e‖
  have hL : 0 < L := norm_pos_iff.2 he0
  set u := L⁻¹ • e with hu
  have hun : ‖u‖ = 1 := norm_inv_smul he0
  have hub : ⟪u, b (i, 0)⟫ = 0 := by rw [hu, real_inner_smul_left, hdb, mul_zero]
  obtain ⟨ρ, hρ, hfar⟩ := exists_pos_le_norm_sub_half (i := i) hv
  obtain ⟨L₁, -, hL₁⟩ := exists_pos_forall_ge_of_finite fun a : Fin k × ZMod m =>
    ‖v (cyclicNext (Fin k) m a) - v a‖
  obtain ⟨δ₀, hδ₀, hnear⟩ := exists_isNearPolygon_roundedCurve v (show 0 < ρ / 4 by positivity)
  obtain ⟨ε₀, hε₀, hmiss⟩ := exists_pos_forall_offset_notMem hv (i := i)
    (S := (fun φ : ℝ => ((1 / 2 : ℝ), Tube.turn u (b (i, 0)) φ)) '' Icc 0 (2 * Real.pi))
    (isCompact_Icc.image (by unfold Tube.turn; fun_prop)) (by
      rintro _ ⟨φ, -, rfl⟩
      obtain ⟨h1, h2⟩ := turn_orthonormal hun hb hub φ
      refine ⟨fun h => by
        rw [show Tube.turn u (b (i, 0)) φ = 0 from h, norm_zero] at h1
        exact zero_ne_one h1, fun j hj => ?_⟩
      have hj0 : j = 0 := by
        have h3 : (j : ℝ) < 1 := by linarith [hj.1]
        have h4 : (-1 : ℝ) < j := by linarith [hj.2]
        have : j < 1 := by exact_mod_cast h3
        have : -1 < j := by exact_mod_cast h4
        omega
      rw [hu, real_inner_smul_left, mul_eq_zero, inv_eq_zero] at h2
      simpa [hj0] using h2.resolve_left hL.ne')
  have herr : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      6 * ((m : ℝ) / (2 * Real.pi) * L₁) * ε / (ρ / 4) ^ 2 * (2 * Real.pi) * (2 * Real.pi) <
        Real.pi ∧ ε < L / 4 ∧ ε ≤ ρ / 4 ∧ ε ≤ ε₀ := by
    have h : Continuous fun ε : ℝ =>
        6 * ((m : ℝ) / (2 * Real.pi) * L₁) * ε / (ρ / 4) ^ 2 * (2 * Real.pi) * (2 * Real.pi) := by
      fun_prop
    exact nhdsWithin_le_nhds (((h.tendsto 0).eventually_lt_const (by simpa using hpi)).and
      ((eventually_lt_nhds (by positivity : (0 : ℝ) < L / 4)).and
        ((eventually_le_nhds (by positivity : (0 : ℝ) < ρ / 4)).and (eventually_le_nhds hε₀))))
  filter_upwards [herr, self_mem_nhdsWithin] with ε ⟨hεC, hεL, hερ, hεε₀⟩ hε
  replace hε : 0 < ε := hε
  have hγp : Function.Periodic (meridian v b i ε) (2 * Real.pi) := fun φ => by
    simp [meridian, Tube.turn]
  have hγC : ContDiff ℝ ∞ (meridian v b i ε) := by unfold meridian Tube.turn; fun_prop
  obtain ⟨θ₁, hθ₁, hmiss'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (eventually_roundedCurve_notMem (v := v) (i := i)
      (C := meridian v b i ε '' Icc 0 (2 * Real.pi)) (isCompact_Icc.image hγC.continuous)
      (Set.disjoint_left.2 (by
        rintro _ ⟨φ, hφ, rfl⟩
        have h := hmiss ε ⟨hε, hεε₀⟩ ((1 / 2 : ℝ), Tube.turn u (b (i, 0)) φ) ⟨φ, hφ, rfl⟩
        show polyCurve v i (1 / 2) + ε • Tube.turn u (b (i, 0)) φ ∉ range (polyCurve v i)
        exact h)))
  replace hθ₁ : 0 < θ₁ := hθ₁
  set θ' := min (min θ₁ (δ₀ / 2)) (1 / 4) with hθdef
  have hθ' : 0 < θ' := lt_min (lt_min hθ₁ (half_pos hδ₀)) (by norm_num)
  have hθ'4 : θ' ≤ 1 / 4 := min_le_right _ _
  have hθδ : θ' < δ₀ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₀)
  have hne : ∀ δ ∈ Ioc (0 : ℝ) θ', ∀ x φ, roundedCurve δ v i x ≠ meridian v b i ε φ :=
    fun δ hδ x φ h => by
    obtain ⟨y, hy, hye⟩ := hγp.exists_mem_Ico₀ Real.two_pi_pos φ
    exact hmiss' ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩ x
      (h ▸ ⟨y, ⟨hy.1, hy.2.le⟩, hye.symm⟩)
  have hKC : ContDiff ℝ 1 fun s => roundedCurve θ' v i (s * (m / (2 * Real.pi))) :=
    ((contDiff_roundedCurve hθ' hθ'4 v i).comp (contDiff_id.mul contDiff_const)).of_le (by simp)
  have hKp : Function.Periodic (fun s => roundedCurve θ' v i (s * (m / (2 * Real.pi))))
      (2 * Real.pi) := fun s => by
    simp only [add_mul, show 2 * Real.pi * ((m : ℝ) / (2 * Real.pi)) = m by field_simp,
      periodic_roundedCurve θ' v i _]
  obtain ⟨z, hz⟩ := Knot.exists_int_linkingIntegral hKC (hγC.of_le (by simp)) hKp hγp
    fun s φ => hne θ' ⟨hθ', le_rfl⟩ _ φ
  refine linksTimes_of_linkingIntegral_eq hθ' hθ'4 hγC hγp hne ?_
  suffices z = 1 by rwa [this] at hz
  set a := (m : ℝ) / (2 * Real.pi) with ha
  set G := fun φ => Knot.coords3 (meridian v b i ε φ)
  set f := fun s φ => GaussLinking.gaussIntegrand (deriv (roundedCoords θ' v i) s) (deriv G φ)
    (roundedCoords θ' v i s - G φ) with hf
  have hfc : Continuous fun p : ℝ × ℝ => f p.1 p.2 :=
    GaussLinking.continuous_gaussIntegrand_of_contDiff (Knot.coords3.contDiff.comp hKC)
      (Knot.coords3.contDiff.comp (hγC.of_le (by simp)))
      fun s φ h => hne θ' ⟨hθ', le_rfl⟩ _ φ (Knot.coords3_injective h)
  have hFc : Continuous fun s => ∫ φ in (0 : ℝ)..(2 * Real.pi), f s φ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hfc 0 _
  have hsq := GaussLinking.gaussLinking_eq_integral_square (T := 2 * Real.pi)
    (c₁ := roundedCoords θ' v i) (c₂ := G)
    (fun s => congrArg Knot.coords3 (hKp s)) (fun φ => congrArg Knot.coords3 (hγp φ))
    (1 / 4 / a) 0
  rw [zero_add, ← intervalIntegral.integral_add_adjacent_intervals (b := 3 / 4 / a)
    (hFc.intervalIntegrable _ _) (hFc.intervalIntegrable _ _)] at hsq
  have hmain : (∫ s in (1 / 4 / a)..(3 / 4 / a), ∫ φ in (0 : ℝ)..(2 * Real.pi), f s φ) =
      2 * Real.pi * (L / 2 / Real.sqrt (L ^ 2 / 16 + ε ^ 2)) :=
    integral_meridian_near (θ' := θ') he0 hb hdb hθ' hθ'4 hε
  have hrest : |∫ s in (3 / 4 / a)..(1 / 4 / a + 2 * Real.pi),
      ∫ φ in (0 : ℝ)..(2 * Real.pi), f s φ| < Real.pi :=
    abs_integral_meridian_far (θ' := θ') he0 hb hdb hθ' hθ'4 hρ hε hερ hL₁ hfar
    ((hnear θ' ⟨hθ', hθδ⟩ v fun c => by simpa using hδ₀).norm_sub_le i) hεC
  have hlow := line_part_bounds hL hε hεL
  have hint : 4 * Real.pi * (z : ℝ) = GaussLinking.gaussLinking (2 * Real.pi)
      (roundedCoords θ' v i) G := hz.symm
  rw [hsq, hmain] at hint
  obtain ⟨r1, r2⟩ := abs_lt.1 hrest
  have hz0 : (0 : ℝ) < z :=
    pos_of_mul_pos_right (a := 4 * Real.pi) (by linarith [hlow.1]) (by positivity)
  have hz2 : (z : ℝ) < 2 := by
    refine lt_of_mul_lt_mul_left (a := 4 * Real.pi) ?_ (by positivity)
    linarith [hlow.2]
  have : 0 < z := by exact_mod_cast hz0
  have : z < 2 := by exact_mod_cast hz2
  omega

end LowDimensionalTopology.Tower
