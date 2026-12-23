/-
The angle around the great circle on the meridian of the surgery framed by zero.
-/
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.TubeComplement
import Canon.Lemmas.Manifold3.UnknotSurgery
import Canon.Manifold.Period

/-!
# The winding of the meridian

A map to the circle of the surgery along the great circle framed by `0` which extends the angle
of the second coordinate winds `m` times along the loop that runs `m` times around the meridian.

## Main results

* `Manifold3.ZeroSurgery.windingHom_meridian`: the winding.
-/

open scoped Manifold
open Set Metric AlgebraicTopology
open Manifold3.UnknotSurgery
open Knot.SphereTube (wCoord tube)

noncomputable section

namespace Manifold3.ZeroSurgery

variable {M : Type} [TopologicalSpace M] {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The second coordinate of a point of the tube `0` has the phase of the disc coordinate. -/
theorem phase_wCoord_tube_zero (t : ℝ) (w : ℂ) :
    phase (wCoord (tube 0 0 (t, w) : EuclideanSpace ℝ (Fin 4))) = phase w := by
  change phase (wCoord (Knot.SphereTube.tubeFun 0 (t, w))) = _
  rw [Knot.SphereTube.wCoord_tubeFun]
  have h : ((Knot.SphereTube.rho (t, w))⁻¹ : ℝ) > 0 :=
    inv_pos.2 (Knot.SphereTube.rho_pos _)
  simp only [Knot.SphereTube.twist, Int.cast_zero, zero_mul, Complex.exp_zero, one_mul, phase,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg h.le, Complex.ofReal_mul]
  exact mul_div_mul_left _ _ (by exact_mod_cast h.ne')

/-- **The winding of the meridian.**  The class of the extended angle takes the value `m` on the
loop that runs `m` times around the meridian. -/
theorem windingHom_meridian {f : C(M, Circle)}
    (hf : ∀ y ∈ Knot.SphereTube.greatCircle.complement,
      (f (φ y) : ℂ) = phase (wCoord (y : EuclideanSpace ℝ (Fin 4))))
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ ℤ}
    (hα : IsWindingHom (fun x => (f x : ℂ)) α) (m : ℤ) {μ : C(stdSimplex ℝ (Fin 2), M)}
    (hμ : ∀ s, μ s = φ (tube 0 0
      (0, Complex.exp (2 * m * Real.pi * (s : Fin 2 → ℝ) 1 * Complex.I)))) :
    α (cycleClass ℤ (singularChainComplexB ℤ M) 1
      (singularChainComplexB.ofSimplex ℤ 1 μ)) = m := by
  let θ : C(stdSimplex ℝ (Fin 2), ℝ) :=
    ⟨fun s => m * (s : Fin 2 → ℝ) 1,
      continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)⟩
  have hloop : μ (stdSimplex.vertex 0) = μ (stdSimplex.vertex 1) := by
    rw [hμ, hμ]
    have h : Complex.exp ((2 : ℂ) * m * Real.pi * Complex.I) = 1 :=
      Complex.exp_eq_one_iff.2 ⟨m, by ring⟩
    simp [stdSimplex.vertex, h]
  have h := hα.2.2 μ θ hloop fun s => by
    rw [hμ]
    have hne := Complex.exp_ne_zero
      (2 * (m : ℂ) * Real.pi * ((s : Fin 2 → ℝ) 1 : ℂ) * Complex.I)
    refine (hf _ ((tube 0).mem_complement 0 _ hne)).trans ?_
    rw [phase_wCoord_tube_zero, phase, show ‖Complex.exp
      (2 * (m : ℂ) * Real.pi * ((s : Fin 2 → ℝ) 1 : ℂ) * Complex.I)‖ = 1 from ?_,
      Complex.ofReal_one, div_one]
    · congr 1
      simp only [θ, ContinuousMap.coe_mk]
      push_cast
      ring
    · simp [Complex.norm_exp]
  have h1 : θ (stdSimplex.vertex 1) - θ (stdSimplex.vertex 0) = (m : ℝ) := by
    simp [θ, stdSimplex.vertex]
  rw [h1] at h
  exact_mod_cast h

end Manifold3.ZeroSurgery
