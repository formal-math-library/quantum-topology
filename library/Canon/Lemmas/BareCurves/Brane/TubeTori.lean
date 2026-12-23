/-
Lemmas only: the two solid tori of the tube near a knot.
-/
import Canon.Lemmas.BareCurves.Brane.DiscPoint
import Canon.Lemmas.BareCurves.Brane.Parameter
import Canon.Lemmas.BareCurves.Brane.Ring
import Canon.Lemmas.BareCurves.Tube.Tori

/-!
# The two solid tori of the tube near a knot

The first torus is a neighbourhood of the knot in the zero section, run backwards, and the second
one a neighbourhood of the zero covectors in the shifted conormal.

## Main results

* `BareCurves.tubeMap_tubeBrane_zero`, `BareCurves.tubeMap_tubeBrane_one`: the points of the two
  tori.
* `BareCurves.eq_discInverse_of_tubeMap`, `BareCurves.eq_torusPoint_of_tubeMap`: the same points in
  the thickened surface.
-/

open Homfly (shadow)
open KnotContact OpenPartialHomeomorph Set SkeinCount
open scoped ComplexConjugate RealInnerProductSpace

noncomputable section

namespace BareCurves

private theorem exists_arg {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ∃ k : ℤ, (r * Complex.exp (θ * Complex.I)).arg = θ + k * (2 * Real.pi) := by
  rw [Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I]
  refine ⟨-toIocDiv Real.two_pi_pos (-Real.pi) θ, ?_⟩
  rw [toIocMod, zsmul_eq_mul]
  push_cast
  ring

variable {K : SpaceKnot} {M M' : ℝ → Space}

/-- The points of the first torus. -/
private theorem tubePoint_real (hM : M.Periodic (2 * Real.pi)) (hM' : M'.Periodic (2 * Real.pi))
    (θ x x' : ℝ) : tubePoint K M M' 1 ![Complex.exp (θ * Complex.I), x, x'] =
      (K 0 θ + x • M θ + x' • M' θ, 0) := by
  obtain ⟨k, hk⟩ := exists_arg one_pos θ
  rw [Complex.ofReal_one, one_mul] at hk
  simp [tubePoint, hk, (K.periodic 0).int_mul k θ, hM.int_mul k θ, hM'.int_mul k θ]

/-- The points of the second torus. -/
private theorem tubePoint_imag (hM : IsSpaceFrame K M M') {r : ℝ} (hr : 0 < r) (θ x x' : ℝ) :
    tubePoint K M M' 1 ![r * Complex.exp (θ * Complex.I), -Complex.I * x, -Complex.I * x'] =
      (K 0 θ, x • M θ + x' • M' θ +
        (Real.log r / ‖deriv (K 0) θ‖ ^ 2) • deriv (K 0) θ) := by
  obtain ⟨k, hk⟩ := exists_arg hr θ
  have h : (deriv (K 0)).Periodic (2 * Real.pi) := fun t => by
    rw [← deriv_comp_add_const, funext (K.periodic 0)]
  simp [tubePoint, hk, (K.periodic 0).int_mul k θ, hM.periodic.1.int_mul k θ,
    hM.periodic.2.int_mul k θ, h.int_mul k θ, inner_add_left, real_inner_smul_left,
    hM.inner_deriv θ, abs_of_pos hr]

/-- **The first torus** lies in the zero section. -/
theorem tubeMap_tubeBrane_zero (hM : IsSpaceFrame K M M') (s β δ : ℝ) {m : thickening tubeRegion}
    {ρ θ : ℝ} (hρ : ρ ∈ Ioo (1 / 4) (1 / 2)) (hm : shadow m.1 = ρ * Complex.exp (θ * Complex.I)) :
    tubeMap K M M' s β δ (tubeBrane m) = (K 0 (-θ) + (δ * univUnitBall (m.1 2)) • M (-θ) +
      (δ * (8 * ρ - 3)) • M' (-θ), 0) := by
  have hn : ‖shadow m.1‖ = ρ := by
    rw [hm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hρ.1])]
  obtain ⟨-, h1⟩ := (tubeBrane_apply m).resolve_right fun h => by
    linarith [h.1.1, hρ.2]
  have h2 : conj (shadow m.1) / ‖shadow m.1‖ = Complex.exp ((-θ : ℝ) * Complex.I) := by
    have h0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [hρ.1])
    rw [hn, hm, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, mul_div_cancel_left₀ _ h0]
    simp
  have h3 := tubePoint_real hM.periodic.1 hM.periodic.2 (K := K) (-θ) (δ * univUnitBall (m.1 2))
    (δ * (8 * ρ - 3))
  rw [Complex.ofReal_mul, Complex.ofReal_mul] at h3
  rw [tubeMap, h1, h2, hn]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.norm_exp_ofReal_mul_I, Real.one_rpow, Complex.ofReal_one, one_mul, h3, smul_zero]

/-- **The second torus** lies in the shifted conormal. -/
theorem tubeMap_tubeBrane_one (hM : IsSpaceFrame K M M') (s β δ : ℝ) {m : thickening tubeRegion}
    {ρ θ : ℝ} (hρ : ρ ∈ Ioo 1 2) (hm : shadow m.1 = ρ * Complex.exp (θ * Complex.I)) :
    tubeMap K M M' s β δ (tubeBrane m) = (K 0 θ, s⁻¹ • ((δ * univUnitBall (m.1 2)) • M θ +
      (δ * (2 * ρ - 3)) • M' θ + (s * β / ‖deriv (K 0) θ‖ ^ 2) • deriv (K 0) θ)) := by
  have h0 : 0 < ρ := by linarith [hρ.1]
  have hn : ‖shadow m.1‖ = ρ := by
    rw [hm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h0.le]
  obtain ⟨-, h1⟩ := (tubeBrane_apply m).resolve_left fun h => by
    linarith [h.1.2, hρ.1]
  have h2 : 2 * shadow m.1 / ‖shadow m.1‖ = 2 * Complex.exp (θ * Complex.I) := by
    have h0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
    rw [hn, hm]
    field_simp
  have h3 := tubePoint_imag hM (r := 2 ^ (s * β / Real.log 2)) (by positivity) θ
    (δ * univUnitBall (m.1 2)) (δ * (2 * ρ - 3))
  have h4 : ((2 ^ (s * β / Real.log 2 - 1) : ℝ) : ℂ) * (2 * Complex.exp (θ * Complex.I)) =
      (2 ^ (s * β / Real.log 2) : ℝ) * Complex.exp (θ * Complex.I) := by
    rw [← mul_assoc, Real.rpow_sub_one two_ne_zero]
    push_cast
    ring
  rw [Real.log_rpow two_pos, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne'] at h3
  have h5 : ‖(2 : ℂ) * Complex.exp (θ * Complex.I)‖ = 2 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_two]
  rw [tubeMap, h1, h2, hn]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h5, h4,
    mul_left_comm (δ : ℂ), ← Complex.ofReal_mul, h3]

variable {b g φ : ℝ → ℝ} {N N' : ℝ → Space} {K₁ : SpaceKnot} {β : ℝ}

section Embedding

variable (h : IsConormalFrame K b g N N') (hφ : IsParameter K b φ K₁ β) {s : ℝ} (hs : 0 < s)
  {δ : ℝ} (hi : Function.Injective (phaseBrane K b g N N'))
  {ψ : thickening tubeRegion → thickening phaseRegion}
  (hψ : ∀ m, tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ (tubeBrane m) = phaseBrane K b g N N' (ψ m))
  {m : thickening tubeRegion} {ρ θ : ℝ} (hm : shadow m.1 = ρ * Complex.exp (θ * Complex.I))
include h hφ hi hψ hm

/-- The first torus in the thickened disc. -/
theorem eq_discInverse_of_tubeMap (hρ : ρ ∈ Ioo (1 / 4) (1 / 2)) :
    (ψ m : EuclideanSpace ℝ (Fin 3)) = discInverse (K 0 (φ (-θ)) +
      (δ * univUnitBall (m.1 2)) • N (φ (-θ)) + (δ * (8 * ρ - 3)) • N' (φ (-θ))) := by
  obtain ⟨x, hx⟩ : ∃ x, x = K 0 (φ (-θ)) + (δ * univUnitBall (m.1 2)) • N (φ (-θ)) +
    (δ * (8 * ρ - 3)) • N' (φ (-θ)) := ⟨_, rfl⟩
  have h2 := norm_shadow_discInverse_lt x
  have h3 : phaseBrane K b g N N' ⟨discInverse x, mem_thickening_phaseRegion.2 (.inl h2)⟩ =
      (x, 0) :=
    (if_pos (if_pos (h2.trans (by norm_num)))).trans (Prod.ext (discPoint_discInverse _) rfl)
  have h4 := tubeMap_tubeBrane_zero (hφ.isSpaceFrame h.toIsSpaceFrame) s β δ hρ hm
  rw [hφ.apply_eq, hψ] at h4
  rw [← hx]
  exact congrArg Subtype.val (hi ((h4.trans (by rw [hx]; rfl)).trans h3.symm))

include hs in
/-- The second torus in the thickened ring. -/
theorem eq_torusPoint_of_tubeMap (hρ : ρ ∈ Ioo 1 2) :
    (ψ m : EuclideanSpace ℝ (Fin 3)) = torusPoint (φ θ, ⟨δ * univUnitBall (m.1 2) / (s * g (φ θ)),
      δ * (2 * ρ - 3) / (s * g (φ θ))⟩) := by
  have h4 := tubeMap_tubeBrane_one (hφ.isSpaceFrame h.toIsSpaceFrame) s β δ hρ hm
  rw [hφ.apply_eq, hψ] at h4
  refine congrArg Subtype.val (hi (h4.trans ?_) : ψ m = ringPoint _)
  rw [phaseBrane_ringPoint h, conormalPoint_zero h]
  have h1 := (h.shift_pos (φ θ)).2.ne'
  have h2 := norm_ne_zero_iff.2 (K.deriv_ne_zero 0 (φ θ))
  have h3 := (hφ.deriv_pos θ).ne'
  have h5 (x : ℝ) : s⁻¹ * (δ * x) = g (φ θ) * (δ * x / (s * g (φ θ))) := by field_simp
  have h6 : s⁻¹ * (s * β / (‖deriv φ θ‖ * ‖deriv (K 0) (φ θ)‖) ^ 2 * deriv φ θ) =
      b (φ θ) / ‖deriv (K 0) (φ θ)‖ ^ 2 := by
    rw [← hφ.mul_deriv θ, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
  refine Prod.ext rfl ?_
  simp only [hφ.deriv_eq, norm_smul, smul_add, smul_smul, Function.comp_apply, h5, h6]

end Embedding

end BareCurves
