import Canon.Lemmas.Analysis.UnitaryGroup.Smearing
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Weyl systems

A Weyl system on a real vector space with an alternating form `ω` is a family of isometries with
`W u W v = exp (-i ω(u,v)/2) W (u + v)`, continuous on lines: `W u = exp (i x(u))` with
`[x(u), x(v)] = i ω(u,v)`.

## Main results

* `WeylSystem.group`: the one-parameter group of a vector.
* `WeylSystem.weyl_calculus_mul`: Weyl operators shift the functions of the generators.
* `WeylSystem.gaussian_mul`: a Gaussian of one generator moves the system by a transvection.
* `WeylSystem.intertwine_calculus`: covariance.
-/

open scoped InnerProductSpace BoundedContinuousFunction Topology
open MeasureTheory Filter

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- A **Weyl system** for the alternating form `ω`: isometries `W u` with
`W u W v = exp (-i ω(u,v)/2) W (u + v)`, continuous along lines. -/
structure WeylSystem (ω : LinearMap.BilinForm ℝ E) (W : E → H →L[ℂ] H) : Prop where
  alt : ∀ u, ω u u = 0
  map_zero : W 0 = 1
  map_mul : ∀ u v, W u * W v = Complex.exp ((-(ω u v) / 2 : ℝ) * Complex.I) • W (u + v)
  norm_map : ∀ u x, ‖W u x‖ = ‖x‖
  continuous : ∀ u x, Continuous fun t : ℝ => W (t • u) x

namespace WeylSystem

variable {ω : LinearMap.BilinForm ℝ E} {W : E → H →L[ℂ] H} (hW : WeylSystem ω W)

include hW

/-- The form of a Weyl system is antisymmetric. -/
theorem form_swap (u v : E) : ω v u = -ω u v := by
  have h := hW.alt (u + v)
  simp only [_root_.map_add, LinearMap.add_apply, hW.alt] at h
  linarith

/-- The one-parameter group of a vector. -/
theorem group (u : E) : UnitaryGroup fun t : ℝ => W (t • u) where
  map_zero := by rw [zero_smul, hW.map_zero]
  map_add s t := by
    rw [hW.map_mul, add_smul]
    simp [hW.alt]
  norm_map t := hW.norm_map (t • u)
  continuous := hW.continuous u

/-- Exchanging two Weyl operators costs a phase. -/
theorem mul_comm_smul (u v : E) :
    W u * W v = Complex.exp ((-ω u v : ℝ) * Complex.I) • (W v * W u) := by
  rw [hW.map_mul, hW.map_mul, smul_smul, ← Complex.exp_add, add_comm v u, hW.form_swap u v]
  congr 2
  push_cast
  ring

/-- Weyl operators of orthogonal vectors commute. -/
theorem commute_of_form_eq_zero {u v : E} (h : ω u v = 0) : Commute (W u) (W v) := by
  rw [Commute, SemiconjBy, hW.mul_comm_smul, h]
  simp

variable [CompleteSpace H]

/-- The bounded functions of the generator `x(u)`. -/
theorem calculus_congr_vector {u u' : E} (h : u = u') :
    (hW.group u).calculus = (hW.group u').calculus := by
  subst h
  rfl

/-- Weyl operators shift the functions of a generator:
`W v f(x(u)) = f(x(u) + ω(u,v)) W v`. -/
theorem weyl_calculus_mul (u v : E) (f : ℝ →ᵇ ℂ) :
    W v * (hW.group u).calculus f =
      (hW.group u).calculus (f.compContinuous ⟨fun x => x + ω u v, by fun_prop⟩) * W v := by
  refine ContinuousLinearMap.ext fun x => (hW.group u).weyl_calculus (ω u v) (W v)
    (fun t y => ?_) f x
  have h := DFunLike.congr_fun (hW.mul_comm_smul v (t • u)) y
  simp only [mul_apply_eq_comp, smul_apply, map_smul, smul_eq_mul, hW.form_swap u v] at h
  simp only [h]
  congr 3
  push_cast
  ring

/-- Functions of generators of orthogonal vectors commute. -/
theorem commute_calculus {u v : E} (h : ω u v = 0) (f g : ℝ →ᵇ ℂ) :
    Commute ((hW.group u).calculus f) ((hW.group v).calculus g) :=
  (hW.group u).commute_calculus_calculus (hW.group v)
    (fun s t => hW.commute_of_form_eq_zero (by simp [h])) f g

/-- The functions of `a x(u)` are those of `x(a u)`. -/
theorem calculus_smul_vector (a : ℝ) (u : E) (f : ℝ →ᵇ ℂ) :
    (hW.group (a • u)).calculus f =
      (hW.group u).calculus (f.compContinuous ⟨fun x => a * x, by fun_prop⟩) := by
  have h := (hW.group u).calculus_affine a 0 f
  simp only [add_zero] at h
  rw [← h]
  refine ContinuousLinearMap.ext fun x => ?_
  simpa using (hW.group (a • u)).intertwine_calculus ((hW.group u).affine a 0) 1
    (fun t y => by simp [smul_smul, mul_comm t a]) f x

/-- The Gaussian `x ↦ exp (i c x ^ 2)`. -/
theorem gaussian_mul (u v : E) (c : ℝ) {g : ℝ →ᵇ ℂ}
    (hg : ∀ x, g x = Complex.exp ((c * x ^ 2 : ℝ) * Complex.I)) :
    (hW.group u).calculus g * W v =
      W (v - (2 * c * ω u v) • u) * (hW.group u).calculus g := by
  set w := ω u v with hw
  have hdec : g.compContinuous ⟨fun x => x + w, by fun_prop⟩ =
      Complex.exp ((c * w ^ 2 : ℝ) * Complex.I) • (TrigPoly.char (2 * c * w) * g) := by
    ext x
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, hg,
      BoundedContinuousFunction.coe_smul, BoundedContinuousFunction.mul_apply, TrigPoly.char_apply,
      smul_eq_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h := hW.weyl_calculus_mul u v g
  rw [← hw, hdec, map_smul, _root_.map_mul, (hW.group u).calculus_char] at h
  have h' := congrArg (fun T => Complex.exp ((-(c * w ^ 2) : ℝ) * Complex.I) •
    (W (-((2 * c * w) • u)) * T)) h
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.exp_add, ← mul_assoc] at h'
  rw [hW.map_mul (-((2 * c * w) • u)) ((2 * c * w) • u), hW.map_mul (-((2 * c * w) • u)) v,
    neg_add_cancel, hW.map_zero] at h'
  simp only [_root_.map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul,
    hW.alt, ← hw, smul_mul_assoc, smul_smul, one_mul, ← Complex.exp_add, add_comm (-_) v,
    ← sub_eq_add_neg] at h'
  ring_nf at h'
  push_cast at h'
  ring_nf at h'
  simp only [Complex.exp_zero, one_smul] at h'
  rw [h'.symm]
  ring_nf

/-- A unitary that maps one system to another, up to a character, intertwines functions of
generators. -/
theorem intertwine_calculus {E' : Type*} [AddCommGroup E'] [Module ℝ E'] {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ω' : LinearMap.BilinForm ℝ E'} {W' : E' → K →L[ℂ] K} (hW' : WeylSystem ω' W')
    (S : H →L[ℂ] K) (L : E →ₗ[ℝ] E') (χ : E →ₗ[ℝ] ℝ)
    (hS : ∀ v x, S (W v x) = Complex.exp ((χ v : ℝ) * Complex.I) • W' (L v) (S x))
    (u : E) (f : ℝ →ᵇ ℂ) (x : H) :
    S ((hW.group u).calculus f x) =
      (hW'.group (L u)).calculus
        (f.compContinuous ⟨fun y => y + χ u, by fun_prop⟩) (S x) := by
  rw [(hW.group u).intertwine_calculus ((hW'.group (L u)).affine 1 (χ u)) S
    (fun t y => by rw [hS]; simp [mul_comm]) f x, (hW'.group (L u)).calculus_affine]
  congr 3
  ext y
  simp

end WeylSystem
