/-
Velocities across tubes along rays of their discs.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube

/-!
# Velocities across squeezed tubes

Along a ray of a disc a squeezed tube runs along the same ray of the tube, faster or slower but
the same way.

## Main results

* `FiniteTypeFoundations.RelativeKirby.exists_radial_squeeze`
-/

open Set
open Canon (unitPoint squeeze)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℂ → V}

/-- The distance from the centre of the squeezed point at distance `y`. -/
def squeezeRadius (δ y : ℝ) : ℝ := δ * (√(1 + y ^ 2))⁻¹ * y

/-- Squeezing keeps the rays. -/
theorem squeeze_ofReal_mul {δ : ℝ} (hδ : 0 < δ) (y t : ℝ) :
    squeeze δ ((y : ℂ) * unitPoint t) = (squeezeRadius δ y : ℂ) * unitPoint t := by
  rw [Canon.squeeze_eq hδ, norm_mul, Complex.norm_real, Real.norm_eq_abs, Canon.norm_unitPoint,
    mul_one, sq_abs, Complex.real_smul, squeezeRadius]
  push_cast
  ring

/-- Squeezing moves out along the rays as one moves out. -/
theorem exists_hasDerivAt_squeezeRadius {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    ∃ k, 0 < k ∧ HasDerivAt (squeezeRadius δ) k y := by
  have hpos : (0 : ℝ) < 1 + y ^ 2 := by positivity
  refine ⟨δ * (√(1 + y ^ 2))⁻¹ ^ 3, by positivity, ?_⟩
  have hq : HasDerivAt (fun y => √(1 + y ^ 2)) (y / √(1 + y ^ 2)) y :=
    (((hasDerivAt_pow 2 y).const_add 1).sqrt hpos.ne').congr_deriv (by field_simp; ring)
  refine ((hq.fun_inv (Real.sqrt_pos.2 hpos).ne').const_mul δ |>.mul (hasDerivAt_id' y)).congr_deriv
    ?_
  have hne := (Real.sqrt_pos.2 hpos).ne'
  field_simp
  rw [Real.sq_sqrt hpos.le]
  ring

/-- The velocity along a ray. -/
theorem hasDerivAt_radial {g : ℝ → ℝ} {k y s : ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f (s, (g y : ℂ) * z)) (hg : HasDerivAt g k y) :
    HasDerivAt (fun y => f (s, (g y : ℂ) * z)) (k • fderiv ℝ f (s, (g y : ℂ) * z) (0, z)) y := by
  have h1 : HasDerivAt (fun y => (s, (g y : ℂ) * z)) (k • ((0 : ℝ), z)) y :=
    ((hasDerivAt_const y s).prodMk (hg.ofReal_comp.mul_const z)).congr_deriv (by
      simp [Complex.real_smul])
  simpa only [map_smul, Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt y h1

/-- The velocity along a ray of a squeezed tube is a positive multiple of that of the tube. -/
theorem exists_radial_squeeze (hf : ContDiff ℝ ∞ f) {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    ∃ k : ℝ, 0 < k ∧ ∀ s t,
      fderiv ℝ (fun p : ℝ × ℂ => f (p.1, squeeze δ p.2)) (s, (y : ℂ) * unitPoint t)
          (0, unitPoint t) =
        k • fderiv ℝ f (s, (squeezeRadius δ y : ℂ) * unitPoint t) (0, unitPoint t) := by
  obtain ⟨k, hk, hd⟩ := exists_hasDerivAt_squeezeRadius hδ y
  refine ⟨k, hk, fun s t => ?_⟩
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℂ => f (p.1, squeeze δ p.2) :=
    hf.comp (contDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd))
  have h1 := hasDerivAt_radial (z := unitPoint t) (s := s) (hc.differentiable (by simp) _)
    (hasDerivAt_id y)
  have h2 := hasDerivAt_radial (z := unitPoint t) (s := s) (hf.differentiable (by simp) _) hd
  have e : (fun y : ℝ => f (s, squeeze δ ((y : ℂ) * unitPoint t))) =
      fun y => f (s, (squeezeRadius δ y : ℂ) * unitPoint t) :=
    funext fun y => by rw [squeeze_ofReal_mul hδ]
  rw [← h2.deriv, ← e]
  simpa using h1.deriv.symm

end FiniteTypeFoundations.RelativeKirby

end
