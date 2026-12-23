/-
The shape of a plane curve with a new zigzag near its points.
-/
import Canon.Lemmas.Analysis.ImplicitSmooth
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Parabola
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.ZigzagRows

/-!
# The shape of a curve with a new zigzag

A plane curve into which a zigzag has been put turns at the two new turning points; near all other
points of the string it is a graph over the vertical axis, and off the string it has not changed.
-/

open Set Filter PlanarAlgebra IsotopyExtension
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy.ZigzagPlace

variable {T : Set ℂ} (Z : ZigzagPlace T) {B : Set ℂ} {H : ℝ → ℂ → ℂ}
  (hH : IsAmbientIsotopyRel B H) (hHT : ∀ p ∈ T, H 1 p = Z.map p)
include hH hHT

/-- Points of the changed curve near the new place of a point come from points near it. -/
theorem eventually_exists {p : ℂ} (hp : p ∈ T) {N : Set ℂ} (hN : N ∈ 𝓝 p) :
    ∀ᶠ z in 𝓝 (Z.map p), z ∈ Z.map '' T → ∃ p' ∈ T, p' ∈ N ∧ Z.map p' = z := by
  obtain ⟨⟨K, hK, hl, -⟩, -⟩ := hH.2.2 1
  have h1 : K (Z.map p) = p := by rw [← hHT p hp, hl]
  have h2 := hK.continuous.continuousAt (x := Z.map p)
  rw [ContinuousAt, h1] at h2
  filter_upwards [h2 hN] with z hz
  rintro ⟨p', hp', rfl⟩
  refine ⟨p', hp', ?_, rfl⟩
  have h3 : K (Z.map p') = p' := by rw [← hHT p' hp', hl]
  rwa [mem_preimage, h3] at hz

/-- Near the points off the rectangle the curve does not change. -/
theorem eventually_mem_image_iff {p : ℂ} (hp : p ∈ T) (hb : p ∉ Z.box) :
    ∀ᶠ z in 𝓝 p, z ∈ Z.map '' T ↔ z ∈ T := by
  have h1 := Z.eventually_map_eq hb
  have h2 := Z.eventually_exists hH hHT hp h1
  rw [h1.self_of_nhds] at h2
  filter_upwards [h1, h2] with z h1 h2
  constructor
  · intro hz
    obtain ⟨p', hp', h3, rfl⟩ := h2 hz
    have h4 : Z.map p' = p' := h3
    rwa [h4]
  · exact fun hz => ⟨z, hz, h1⟩

/-- Near a new place of the string the changed curve consists of new places of the string. -/
theorem eventually_exists_eq {y : ℝ} (hy : |Z.time y| < 3) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 (⟨Z.abscissa y, Z.height y⟩ : ℂ), z ∈ Z.map '' T →
      ∃ y', |y' - y| < ε ∧ z = ⟨Z.abscissa y', Z.height y'⟩ := by
  have h1 := Z.abs_time_lt_iff.1 hy
  have hb : (⟨Z.g y, y⟩ : ℂ) ∈ Z.box := ⟨h1, Z.abs_sub_lt y h1⟩
  have hp : (⟨Z.g y, y⟩ : ℂ) ∈ T := (Z.mem_iff _ hb.1 hb.2).2 rfl
  have h2 : ∀ᶠ z : ℂ in 𝓝 ⟨Z.g y, y⟩, |z.im - y| < ε :=
    Complex.continuous_im.continuousAt.eventually (Metric.ball_mem_nhds _ hε)
  have h3 := Z.eventually_exists hH hHT hp (inter_mem (Z.isOpen_box.mem_nhds hb) h2)
  rw [Z.map_of_eq (z := ⟨Z.g y, y⟩) rfl] at h3
  filter_upwards [h3] with z h3 hz
  obtain ⟨p', hp', ⟨h4, h5⟩, rfl⟩ := h3 hz
  exact ⟨p'.im, h5, Z.map_of_eq ((Z.mem_iff p' h4.1 h4.2).1 hp')⟩

/-- Where the height does not turn the changed string is a graph over the vertical axis. -/
theorem exists_graph {y : ℝ} (hy : |Z.time y| < 3) (hd : deriv Z.ζ (Z.time y) ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g (Z.height y) = Z.abscissa y ∧
      ∀ᶠ z in 𝓝 (⟨Z.abscissa y, Z.height y⟩ : ℂ), z ∈ Z.map '' T ↔ z.re = g z.im := by
  have hΦ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Z.height q.2 - q.1 :=
    (Z.contDiff_height.comp contDiff_snd).sub contDiff_fst
  obtain ⟨ψ, ε, δ, hε, hδ, -, hψ, hψ0, hsol⟩ := ParametricMorse.exists_contDiff_implicit hΦ
    (p₀ := Z.height y) (y₀ := y) (sub_self _) (by
      rw [deriv_sub_const, deriv_height]
      exact hd) one_pos
  refine ⟨Z.abscissa ∘ ψ, Z.contDiff_abscissa.comp hψ, by rw [Function.comp_apply, hψ0], ?_⟩
  have him : ContinuousAt Complex.im (⟨Z.abscissa y, Z.height y⟩ : ℂ) :=
    Complex.continuous_im.continuousAt
  have h1 : ContinuousAt (fun s => |Z.time (ψ s)|) (Z.height y) :=
    (Z.contDiff_time.continuous.comp hψ.continuous).abs.continuousAt
  filter_upwards [Z.eventually_exists_eq hH hHT hy hδ, him.eventually (Metric.ball_mem_nhds _ hε),
    him.eventually (h1.eventually_lt_const
      (show |Z.time (ψ (Z.height y))| < 3 by rwa [hψ0]))] with z h2 h3 h4
  obtain ⟨-, h5, h6⟩ := hsol z.im h3
  constructor
  · intro hz
    obtain ⟨y', hy', rfl⟩ := h2 hz
    rw [Function.comp_apply, ← h6 y' hy' (sub_self _)]
  · intro hz
    have h7 := Z.mk_mem_image h4
    rw [sub_eq_zero.1 h5, ← Function.comp_apply (f := Z.abscissa), ← hz] at h7
    exact h7

/-- The changed curve turns at the new turning points. -/
theorem exists_isParabolaAt (b : Bool) :
    ∃ a, IsParabolaAt (Z.map '' T) (Z.turnPoint b) (if b then -1 else 1) a := by
  have hζ := Z.isZigzag.contDiff
  have hs : |turnSign b / 4| = 1 / 4 := by cases b <;> norm_num [turnSign, abs_div]
  have ht := Z.time_im_add (turnSign b / 4)
  -- the height as a function of the abscissa
  have hu : ∀ x, HasDerivAt (fun x => (x - Z.c.re) / Z.δ) Z.δ⁻¹ x := fun x => by
    have h1 := ((hasDerivAt_id x).sub_const Z.c.re).div_const Z.δ
    rwa [one_div] at h1
  have hf : ∀ x, HasDerivAt (fun x => Z.c.im + Z.h * Z.ζ ((x - Z.c.re) / Z.δ))
      (Z.h * (deriv Z.ζ ((x - Z.c.re) / Z.δ) * Z.δ⁻¹)) x := fun x =>
    (((hζ.differentiable (by simp) _).hasDerivAt.comp x (hu x)).const_mul Z.h).const_add Z.c.im
  have hf' : ∀ x, HasDerivAt (fun x => Z.h * (deriv Z.ζ ((x - Z.c.re) / Z.δ) * Z.δ⁻¹))
      (Z.h * (deriv (deriv Z.ζ) ((x - Z.c.re) / Z.δ) * Z.δ⁻¹ * Z.δ⁻¹)) x := fun x =>
    ((((contDiff_infty_iff_deriv.1 hζ).2.differentiable (by simp) _).hasDerivAt.comp x
      (hu x)).mul_const _).const_mul Z.h
  have hre : ((Z.turnPoint b).re - Z.c.re) / Z.δ = turnSign b / 4 := by
    rw [turnPoint, add_sub_cancel_left, mul_div_cancel_left₀ _ Z.δ_ne]
  obtain ⟨hd, hdd⟩ := Z.isZigzag.deriv_turnSign b
  refine ComparisonTheorems.AnnularIsotopy.exists_isParabolaAt ?_
    (f := fun x => Z.c.im + Z.h * Z.ζ ((x - Z.c.re) / Z.δ)) ?_ ?_ ?_ ?_
  · rw [turnPoint_eq]
    exact Z.mk_mem_image (by rw [ht, hs]; norm_num)
  · exact contDiff_const.add (contDiff_const.mul (hζ.comp (by fun_prop)))
  · have h1 : ContinuousAt (fun z : ℂ => |(z.re - Z.c.re) / Z.δ|) (Z.turnPoint b) := by
      fun_prop
    have h2 := Z.eventually_exists_eq hH hHT (y := Z.c.im + Z.h * (turnSign b / 4))
      (by rw [ht, hs]; norm_num) (half_pos Z.h_pos)
    rw [← turnPoint_eq] at h2
    have h3 : |((Z.turnPoint b).re - Z.c.re) / Z.δ| < 1 := by
      rw [hre, hs]
      norm_num
    filter_upwards [h2, h1.eventually_lt_const h3] with z h2 h3
    constructor
    · intro hz
      obtain ⟨y', hy', rfl⟩ := h2 hz
      have h4 : |Z.time y'| ≤ 1 := by
        have h5 := abs_sub_le (Z.time y') (turnSign b / 4) 0
        have h6 : |Z.time y' - turnSign b / 4| < 1 / 2 := by
          rw [← ht, time, time, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos Z.h_pos,
            div_lt_iff₀ Z.h_pos]
          linarith
        rw [sub_zero, sub_zero, hs] at h5
        linarith
      simp only
      rw [Z.abscissa_eq h4, add_sub_cancel_left, mul_div_cancel_left₀ _ Z.δ_ne, height]
    · intro hz
      have h4 := Z.time_im_add ((z.re - Z.c.re) / Z.δ)
      have h5 := Z.mk_mem_image (y := Z.c.im + Z.h * ((z.re - Z.c.re) / Z.δ))
        (by rw [h4]; linarith)
      rwa [Z.abscissa_eq (by rw [h4]; exact h3.le), height, h4, mul_div_cancel₀ _ Z.δ_ne,
        add_sub_cancel, ← hz] at h5
  · rw [(hf _).deriv, hre, hd, zero_mul, mul_zero]
  · rw [funext fun x => (hf x).deriv, (hf' _).deriv, hre, mul_assoc, mul_left_comm]
    have h1 : 0 < Z.h * (Z.δ⁻¹ * Z.δ⁻¹) := mul_pos Z.h_pos (mul_self_pos.2 (inv_ne_zero Z.δ_ne))
    split_ifs at hdd ⊢
    · exact mul_neg_of_neg_of_pos hdd h1
    · exact mul_pos hdd h1

end ComparisonTheorems.AnnularIsotopy.ZigzagPlace
