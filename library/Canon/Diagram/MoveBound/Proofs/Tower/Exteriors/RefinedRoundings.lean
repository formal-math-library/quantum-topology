/-
Roundings of evenly refined polygons.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.AmbientHomeomorph
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.RefinedFrames
import Canon.Lemmas.LowDimensionalTopology.Moves.RoundedFamily

/-!
# Roundings of evenly refined polygons

When every edge is cut into `r` equal parts, the new vertices are straight and the old ones see
equal fractions of their edges, so rounding at scale `e` is rounding the old polygon at scale
`e / r`, run through `r` times as slowly.  So polygons with isotopic roundings have isotopic
roundings after any even refinements, at scales in the ratio of the refinements.

## Main results

* `LowDimensionalTopology.Tower.Tube.roundedCurve_uniform`: the change of scale and speed.
* `LowDimensionalTopology.Tower.Tube.frequently_refined_isotopic`: isotopic refined roundings.

This file contains auxiliary lemmas only.
-/

open Set Filter Reidemeister
open scoped Topology Manifold

noncomputable section

namespace LowDimensionalTopology.Tower.Tube

variable {k m : ℕ}

/-- **The rounded refined polygon** is the polygon rounded at a smaller scale, slowed down. -/
theorem roundedCurve_uniform [NeZero m] {r : ℕ} [NeZero r] {e : ℝ} (he : 0 < e) (he2 : e ≤ 1 / 2)
    (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (i : Fin k) (x : ℝ) :
    roundedCurve e (poly (m' := m * r) v fun _ => uniformPlaces r) i x =
      roundedCurve (e / r) v i (x / r) := by
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  set K := round x with hK
  set y := x - K with hy
  have hyb : |y| ≤ 1 / 2 := abs_sub_round x
  set N := round (x / r) with hN
  have hscale : r * |x / r - N| = |x - (r * N : ℤ)| := by
    rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr, mul_sub, mul_div_cancel₀ _ hr.ne']
    push_cast
    rfl
  rcases le_or_gt e |y| with hfar | hnear
  · -- off the vertices both are the polygon
    rw [roundedCurve_eq_polyCurve he _ i hfar, polyCurve_uniform,
      roundedCurve_eq_polyCurve (div_pos he hr) v i]
    rw [div_le_iff₀ hr, mul_comm, hscale]
    exact hfar.trans (round_le x _)
  have hP : ∀ j : ℤ, poly (m' := m * r) v (fun _ => uniformPlaces r) (i, (j : ZMod (m * r))) =
      polyCurve v i (j / r) := fun j => poly_intCast (fun _ => isPlaces_uniform) i j
  by_cases hdvd : ∃ n : ℤ, K = r * n
  · -- an old vertex
    obtain ⟨n, hn⟩ := hdvd
    have hx : x / r = n + y / r := by
      rw [hy, hn]
      push_cast
      field_simp
      ring
    have hyr : |y / r| < 1 / 2 := by
      rw [abs_div, abs_of_pos hr, div_lt_iff₀ hr]
      nlinarith [show (1 : ℝ) ≤ r from Nat.one_le_cast.2 (NeZero.pos r)]
    have hNn : N = n := by
      rw [hN, round_eq, Int.floor_eq_iff, hx]
      exact ⟨by linarith [(abs_lt.1 hyr).1], by linarith [(abs_lt.1 hyr).2]⟩
    have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.2 (NeZero.pos r)
    have hinv : (r : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
    have hinv0 : 0 ≤ (r : ℝ)⁻¹ := inv_nonneg.2 hr.le
    have h0 : ((K : ℤ) : ℝ) / r = n := by rw [hn]; push_cast; field_simp
    have hp : ((K + 1 : ℤ) : ℝ) / r = n + (r : ℝ)⁻¹ := by
      push_cast
      rw [add_div, h0, one_div]
    have hm : ((K - 1 : ℤ) : ℝ) / r = n - (r : ℝ)⁻¹ := by
      push_cast
      rw [sub_div, h0, one_div]
    have hramp : cornerRamp (e / r) (y / r) = (r : ℝ)⁻¹ * cornerRamp e y := by
      rw [cornerRamp_eq_mul (div_pos he hr), cornerRamp_eq_mul he y,
        show y / r / (e / r) = y / e by field_simp]
      ring
    rw [roundedCurve, roundedCurve, ← hK, ← hN, hNn, hP, hP, hP, h0, hp, hm,
      polyCurve_eq_add_stepVec v i (n := n) (x := (n : ℝ) + (r : ℝ)⁻¹) ⟨by linarith, by linarith⟩,
      polyCurve_eq_add_stepVec v i (n := n) (x := (n : ℝ)) ⟨le_rfl, by linarith⟩,
      polyCurve_eq_add_stepVec v i (n := n - 1) (x := (n : ℝ) - (r : ℝ)⁻¹)
        ⟨by push_cast; linarith, by push_cast; linarith⟩,
      show x - ((K : ℤ) : ℝ) = y from rfl, show x / r - n = y / r by rw [hx]; ring]
    simp only [cornerArc, hramp]
    simp only [stepVec, sub_add_cancel, div_eq_mul_inv]
    push_cast
    module
  · -- a new vertex is straight
    set n := K / (r : ℤ)
    have hrz : (0 : ℤ) < r := by exact_mod_cast NeZero.pos r
    have hlo : (r : ℤ) * n + 1 ≤ K := by
      have h1 : K % r + r * n = K := Int.emod_add_mul_ediv K r
      have h2 := Int.emod_nonneg K hrz.ne'
      have h3 : K % r ≠ 0 := fun h => hdvd ⟨n, by omega⟩
      omega
    have hhi : K + 1 ≤ (r : ℤ) * (n + 1) := by
      have h1 : K % r + r * n = K := Int.emod_add_mul_ediv K r
      have h2 := Int.emod_lt_of_pos K hrz
      rw [mul_add, mul_one]
      omega
    have hfar : e / r ≤ |x / r - N| := by
      rw [div_le_iff₀ hr, mul_comm, hscale]
      have h1 : (1 : ℝ) ≤ |((K : ℤ) : ℝ) - (r * N : ℤ)| := by
        rw [← Int.cast_sub, ← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 fun h => hdvd ⟨N, h⟩)
      have h2 := abs_sub_le ((K : ℤ) : ℝ) x (r * N : ℤ)
      have h3 : |((K : ℤ) : ℝ) - x| = |y| := abs_sub_comm _ _
      linarith
    rw [roundedCurve_eq_polyCurve (div_pos he hr) v i hfar]
    have hlo' : (r : ℝ) * n + 1 ≤ K := by exact_mod_cast hlo
    have hhi' : (K : ℝ) + 1 ≤ r * (n + 1) := by exact_mod_cast hhi
    obtain ⟨hy₁, hy₂⟩ := abs_le.1 hyb
    have hmem : ∀ t ∈ Icc ((K : ℝ) - 1) (K + 1), t / r ∈ Icc (n : ℝ) (n + 1) := fun t ht =>
      ⟨(le_div_iff₀ hr).2 (by linarith [ht.1]), (div_le_iff₀ hr).2 (by linarith [ht.2])⟩
    rw [roundedCurve, ← hK, hP, hP, hP,
      polyCurve_eq_add_stepVec v i (hmem _ ⟨by linarith, by linarith⟩),
      polyCurve_eq_add_stepVec v i (hmem _ ⟨by push_cast; linarith, by push_cast; linarith⟩),
      polyCurve_eq_add_stepVec v i (hmem _ ⟨by push_cast; linarith, by push_cast; linarith⟩),
      polyCurve_eq_add_stepVec v i (hmem _ ⟨by linarith, by linarith⟩)]
    simp only [cornerArc, div_eq_mul_inv]
    push_cast
    module

/-- **Refined polygons with isotopic roundings.**  If the roundings of `v₁` and `w₁` are those of
`v` and `w` at scales divided by `r` and `r₂`, those of `v` and `w` being isotopic, then so are
those of `v₁` and `w₁` at arbitrarily small pairs of scales. -/
theorem frequently_refined_isotopic {m₂ n r r₂ : ℕ} [NeZero r] [NeZero r₂]
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {w : Fin k × ZMod m₂ → EuclideanSpace ℝ (Fin 3)}
    {v₁ w₁ : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3)} (hn : n = m * r) (hn₂ : n = m₂ * r₂)
    (hv : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ i x, roundedCurve e v₁ i x = roundedCurve (e / r) v i (x / r))
    (hw : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ i x, roundedCurve e w₁ i x = roundedCurve (e / r₂) w i (x / r₂))
    (h : IsRoundedIsotopic v w) :
    ∃ᶠ e in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      ∃ L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
        (∀ i u, L i u = roundedCurve e.1 v₁ i (u * (n / (2 * Real.pi)))) ∧
        (∀ i u, L' i u = roundedCurve e.2 w₁ i (u * (n / (2 * Real.pi)))) ∧ L.IsotopicB L' := by
  have hscale : ∀ {c : ℕ} [NeZero c], Tendsto (fun ε : ℝ => (c : ℝ) * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    intro c _
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun ε hε =>
      show (0 : ℝ) < c * ε from mul_pos (Nat.cast_pos.2 (NeZero.pos c)) hε⟩
    simpa using ((continuous_const_mul (c : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
  refine (((hscale (c := r)).prodMk (hscale (c := r₂))).frequently ?_)
  refine (h.and_eventually (((hscale (c := r)).eventually hv).and
    ((hscale (c := r₂)).eventually hw))).mono fun ε => ?_
  rintro ⟨⟨L, L', hL, hL', hiso⟩, hev, hew⟩
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have hr₂ : (r₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r₂)
  refine ⟨L, L', fun i u => ?_, fun i u => ?_, hiso⟩
  · rw [hL, hev, mul_div_cancel_left₀ _ hr, hn]
    congr 1
    push_cast
    field_simp
  · rw [hL', hew, mul_div_cancel_left₀ _ hr₂, hn₂]
    congr 1
    push_cast
    field_simp

end LowDimensionalTopology.Tower.Tube
