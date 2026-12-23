/-
The two divergence identities behind the Carleman estimate for first order systems split along a
function.
-/
import Canon.Lemmas.Analysis.DiracUniqueContinuation.DirDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# First order operators split along a function

A `Splitting` along a function `t` on an open set consists of a vector field `X` with `X t = 1`
and skew operator coefficients `S` whose symbol kills `dt`.  The operator is
`v ↦ X v + S v = ∑ Xᵢ ∂ᵢ v + ∑ Sᵢ ∂ᵢ v`.  This is the form taken by an operator of Dirac type
after multiplication by the adjoint of its symbol at `dt`.

## Main results

* `DiracUniqueContinuation.Splitting.sum_cross`: twice the product of the skew and the symmetric
  half of the conjugated operator is a divergence, plus the term of the second derivative of the
  weight, plus a first order term which only sees tangential derivatives.
* `DiracUniqueContinuation.Splitting.sum_norm_sq`: the square of the tangential operator is the
  quadratic form of its symbol, up to a divergence and a tangential first order term.
-/

open Set Finset
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace DiracUniqueContinuation

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A first order operator on an open set split along a function `t`: a vector field with
components `X`, on which `t` has derivative one, and skew coefficients `S` with
`∑ (∂ᵢ t) Sᵢ = 0`. -/
structure Splitting (e : ι → E) (Ω : Set E) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] where
  /-- The function along which the operator is split. -/
  t : E → ℝ
  /-- The components of the transversal vector field. -/
  X : ι → E → ℝ
  /-- The coefficients of the tangential part. -/
  S : ι → E → V →L[ℝ] V
  contDiffOn_t : ContDiffOn ℝ 2 t Ω
  contDiffOn_X : ∀ i, ContDiffOn ℝ 1 (X i) Ω
  contDiffOn_S : ∀ i, ContDiffOn ℝ 1 (S i) Ω
  X_t : ∀ x ∈ Ω, ∑ i, dirDeriv e t i x * X i x = 1
  S_t : ∀ x ∈ Ω, ∑ i, dirDeriv e t i x • S i x = 0
  skew : ∀ i, ∀ x ∈ Ω, ∀ a b, ⟪S i x a, b⟫ = -⟪a, S i x b⟫

/-- An element of a real vector space equal to its negative is zero. -/
theorem eq_zero_of_self_eq_neg {W : Type*} [AddCommGroup W] [Module ℝ W] {a : W}
    (h : a = -a) : a = 0 := by
  have h2 : (2 : ℝ) • a = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h
  simpa using h2

namespace Splitting

variable {e : ι → E} {Ω : Set E} (P : Splitting e Ω V)

/-- The transversal derivative `∑ Xᵢ ∂ᵢ v`. -/
def along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : E → F) (x : E) : F :=
  ∑ i, P.X i x • dirDeriv e v i x

/-- The tangential operator `∑ Sᵢ ∂ᵢ v`. -/
def tang (v : E → V) (x : E) : V := ∑ i, P.S i x (dirDeriv e v i x)

/-- The tangential part `∂ᵢ v - (∂ᵢ t) X v` of the derivative. -/
def tangDeriv (v : E → V) (i : ι) (x : E) : V :=
  dirDeriv e v i x - dirDeriv e P.t i x • P.along v x

/-- The divergence `∑ ∂ᵢ Xᵢ` of the transversal field. -/
def divX (x : E) : ℝ := ∑ i, dirDeriv e (P.X i) i x

/-- The divergence `∑ ∂ᵢ Sᵢ` of the tangential coefficients. -/
def divS (x : E) : V →L[ℝ] V := ∑ i, dirDeriv e (P.S i) i x

/-- The coefficients of the commutator of the two halves of the operator. -/
def comm (j : ι) (x : E) : V →L[ℝ] V :=
  (∑ i, dirDeriv e (P.X j) i x • P.S i x) - ∑ i, P.X i x • dirDeriv e (P.S j) i x

/-- The antisymmetric part `(Sᵢ Sⱼ - Sⱼ Sᵢ) / 2`. -/
def antiPart (i j : ι) (x : E) : V →L[ℝ] V :=
  (1 / 2 : ℝ) • ((P.S i x).comp (P.S j x) - (P.S j x).comp (P.S i x))

/-- The first order coefficients `∑ⱼ ∂ⱼ (antiPart i j)`. -/
def antiDiv (i : ι) (x : E) : V →L[ℝ] V := ∑ j, dirDeriv e (P.antiPart i j) j x

/-- The quadratic form of the symbol of the tangential operator, at the derivatives of `v`. -/
def symbolForm (v : E → V) (x : E) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i, ∑ j, ⟪P.S i x (P.S j x (dirDeriv e v i x)) +
    P.S j x (P.S i x (dirDeriv e v i x)), dirDeriv e v j x⟫

/-- The differential of `t` is continuously differentiable. -/
theorem contDiffOn_dt (hΩ : IsOpen Ω) (i : ι) : ContDiffOn ℝ 1 (dirDeriv e P.t i) Ω :=
  contDiffOn_dirDeriv e hΩ (n := 1) (by exact_mod_cast P.contDiffOn_t) i

/-- The antisymmetric part is continuously differentiable. -/
theorem contDiffOn_antiPart (i j : ι) : ContDiffOn ℝ 1 (P.antiPart i j) Ω :=
  (((P.contDiffOn_S i).clm_comp (P.contDiffOn_S j)).sub
    ((P.contDiffOn_S j).clm_comp (P.contDiffOn_S i))).const_smul _

/-- The derivatives of the coefficients are skew. -/
theorem skew_dirDeriv (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω) (i k : ι) (a b : V) :
    ⟪dirDeriv e (P.S i) k x a, b⟫ = -⟪a, dirDeriv e (P.S i) k x b⟫ := by
  have hd : DifferentiableAt ℝ (P.S i) x := differentiableAt_of_contDiffOn hΩ (P.contDiffOn_S i) hx
  have hA : ∀ c : V, DifferentiableAt ℝ (fun y => P.S i y c) x ∧
      dirDeriv e (fun y => P.S i y c) k x = dirDeriv e (P.S i) k x c := fun c =>
    ⟨hd.clm_apply (differentiableAt_const c),
      by rw [dirDeriv_clm_apply e hd (differentiableAt_const c), dirDeriv, fderiv_const_apply,
        zero_apply, map_zero, zero_add]⟩
  have h1 : dirDeriv e (fun y => ⟪P.S i y a, b⟫ + ⟪a, P.S i y b⟫) k x = 0 :=
    dirDeriv_eq_zero_of_eqOn_const e hΩ (c := 0)
      (fun y hy => by simp [P.skew i y hy a b]) hx k
  rw [dirDeriv_add e ((hA a).1.inner ℝ (differentiableAt_const b))
    ((differentiableAt_const a).inner ℝ (hA b).1),
    dirDeriv_inner e (hA a).1 (differentiableAt_const b),
    dirDeriv_inner e (differentiableAt_const a) (hA b).1, (hA a).2, (hA b).2] at h1
  simp only [dirDeriv, fderiv_const_apply, zero_apply, inner_zero_left,
    inner_zero_right, zero_add, add_zero] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- The commutator coefficients are tangential. -/
theorem sum_dt_comm (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω) :
    ∑ j, dirDeriv e P.t j x • P.comm j x = 0 := by
  have hdt := fun i => differentiableAt_of_contDiffOn hΩ (P.contDiffOn_dt hΩ i) hx
  have hdX := fun i => differentiableAt_of_contDiffOn hΩ (P.contDiffOn_X i) hx
  have hdS := fun i => differentiableAt_of_contDiffOn hΩ (P.contDiffOn_S i) hx
  have h1 : ∀ k, ∑ j, (dirDeriv e P.t j x * dirDeriv e (P.X j) k x +
      dirDeriv e (dirDeriv e P.t j) k x * P.X j x) = 0 := fun k => by
    have h := dirDeriv_eq_zero_of_eqOn_const e hΩ
      (f := fun y => ∑ j, dirDeriv e P.t j y • P.X j y) (c := (1 : ℝ))
      (fun y hy => by simpa only [smul_eq_mul] using P.X_t y hy) hx k
    rw [dirDeriv_sum (f := fun j y => dirDeriv e P.t j y • P.X j y) e univ
      fun j _ => (hdt j).fun_smul (hdX j)] at h
    rw [← h]
    exact sum_congr rfl fun j _ => by
      rw [dirDeriv_smul e (hdt j) (hdX j), smul_eq_mul, smul_eq_mul]
  have h2 : ∀ k, ∑ j, (dirDeriv e P.t j x • dirDeriv e (P.S j) k x +
      dirDeriv e (dirDeriv e P.t j) k x • P.S j x) = 0 := fun k => by
    have h := dirDeriv_eq_zero_of_eqOn_const e hΩ
      (f := fun y => ∑ j, dirDeriv e P.t j y • P.S j y) (c := 0)
      (fun y hy => P.S_t y hy) hx k
    rw [dirDeriv_sum (f := fun j y => dirDeriv e P.t j y • P.S j y) e univ
      fun j _ => (hdt j).fun_smul (hdS j)] at h
    rw [← h]
    exact sum_congr rfl fun j _ => by rw [dirDeriv_smul e (hdt j) (hdS j)]
  have h1' : ∀ k, ∑ j, dirDeriv e P.t j x * dirDeriv e (P.X j) k x =
      -∑ j, dirDeriv e (dirDeriv e P.t j) k x * P.X j x := fun k =>
    eq_neg_of_add_eq_zero_left (by rw [← sum_add_distrib]; exact h1 k)
  have h2' : ∀ k, ∑ j, dirDeriv e P.t j x • dirDeriv e (P.S j) k x =
      -∑ j, dirDeriv e (dirDeriv e P.t j) k x • P.S j x := fun k =>
    eq_neg_of_add_eq_zero_left (by rw [← sum_add_distrib]; exact h2 k)
  calc ∑ j, dirDeriv e P.t j x • P.comm j x
      = ∑ i, (∑ j, dirDeriv e P.t j x * dirDeriv e (P.X j) i x) • P.S i x -
          ∑ i, P.X i x • ∑ j, dirDeriv e P.t j x • dirDeriv e (P.S j) i x := by
        simp only [comm, smul_sub, smul_sum, sum_sub_distrib, sum_smul, smul_smul, mul_comm]
        congr 1 <;> exact sum_comm
    _ = 0 := by
        simp only [h1', h2', neg_smul, smul_neg, sum_neg_distrib, sum_smul, smul_sum, smul_smul]
        rw [sub_neg_eq_add, neg_add_eq_zero, sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
          rw [dirDeriv_comm e hΩ P.contDiffOn_t hx i j, mul_comm]

/-- The antisymmetric part kills `dt`. -/
theorem sum_dt_antiPart {x : E} (hx : x ∈ Ω) (j : ι) :
    ∑ i, dirDeriv e P.t i x • P.antiPart i j x = 0 := by
  have h : ∀ a, ∑ i, dirDeriv e P.t i x • P.S i x a = 0 := fun a => by
    simpa using congrArg (fun T : V →L[ℝ] V => T a) (P.S_t x hx)
  ext a
  have h' : ∑ i, dirDeriv e P.t i x • P.S j x (P.S i x a) = 0 := by
    rw [← map_zero (P.S j x), ← h a, map_sum]
    simp only [map_smul]
  simp only [antiPart, smul_comm _ (1 / 2 : ℝ), ← smul_sum, _root_.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_sub, sum_sub_distrib, h, h',
    sub_zero, smul_zero, zero_apply]

/-- The first order coefficients of the square are tangential. -/
theorem sum_dt_antiDiv (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω) :
    ∑ i, dirDeriv e P.t i x • P.antiDiv i x = 0 := by
  have hdt := fun i => differentiableAt_of_contDiffOn hΩ (P.contDiffOn_dt hΩ i) hx
  have hdM := fun i j => differentiableAt_of_contDiffOn hΩ (P.contDiffOn_antiPart i j) hx
  have h : ∀ j, ∑ i, (dirDeriv e P.t i x • dirDeriv e (P.antiPart i j) j x +
      dirDeriv e (dirDeriv e P.t i) j x • P.antiPart i j x) = 0 := fun j => by
    have h := dirDeriv_eq_zero_of_eqOn_const e hΩ
      (f := fun y => ∑ i, dirDeriv e P.t i y • P.antiPart i j y) (c := 0)
      (fun y hy => P.sum_dt_antiPart hy j) hx j
    rw [dirDeriv_sum (f := fun i y => dirDeriv e P.t i y • P.antiPart i j y) e univ
      fun i _ => (hdt i).fun_smul (hdM i j)] at h
    rw [← h]
    exact sum_congr rfl fun i _ => by rw [dirDeriv_smul e (hdt i) (hdM i j)]
  have hA : ∑ i, ∑ j, dirDeriv e (dirDeriv e P.t i) j x • P.antiPart i j x = 0 := by
    have hswap : ∀ i j, dirDeriv e (dirDeriv e P.t j) i x • P.antiPart j i x =
        -(dirDeriv e (dirDeriv e P.t i) j x • P.antiPart i j x) := fun i j => by
      rw [dirDeriv_comm e hΩ P.contDiffOn_t hx j i, antiPart, antiPart,
        ← neg_sub ((P.S i x).comp _), smul_neg, smul_neg]
    have := sum_comm (s := univ) (t := univ)
      (f := fun i j => dirDeriv e (dirDeriv e P.t i) j x • P.antiPart i j x)
    exact eq_zero_of_self_eq_neg (this.trans ((sum_congr rfl fun j _ => sum_congr rfl fun i _ =>
      hswap j i).trans (by simp only [sum_neg_distrib])))
  have : ∑ j, ∑ i, (dirDeriv e P.t i x • dirDeriv e (P.antiPart i j) j x +
      dirDeriv e (dirDeriv e P.t i) j x • P.antiPart i j x) = 0 := sum_eq_zero fun j _ => h j
  simp only [sum_add_distrib] at this
  rw [sum_comm (f := fun j i => dirDeriv e (dirDeriv e P.t i) j x • _), hA, add_zero,
    sum_comm] at this
  simpa [antiDiv, smul_sum] using this

variable {v : E → V} {q : E → ℝ}

/-- Tangential coefficients only see the tangential part of the derivative. -/
theorem sum_tangential {x : E} {C : ι → V →L[ℝ] V} (hC : ∑ j, dirDeriv e P.t j x • C j = 0) :
    ∑ j, C j (P.tangDeriv v j x) = ∑ j, C j (dirDeriv e v j x) := by
  have h : ∑ j, dirDeriv e P.t j x • C j (P.along v x) = 0 := by
    simpa using congrArg (fun T : V →L[ℝ] V => T (P.along v x)) hC
  simp only [tangDeriv, map_sub, map_smul, sum_sub_distrib, h, sub_zero]

/-- The flux of the cross term of the conjugated operator. -/
def fluxCross (v : E → V) (q : E → ℝ) (τ : ℝ) (j : ι) (x : E) : ℝ :=
  P.X j x * (⟪v x, P.tang v x⟫ - τ * (q x * ⟪v x, v x⟫)) - ⟪v x, P.S j x (P.along v x)⟫

/-- The flux of the square of the tangential operator. -/
def fluxSq (v : E → V) (j : ι) (x : E) : ℝ :=
  ⟪∑ i, P.antiPart i j x (dirDeriv e v i x), v x⟫

/-- The flux of the cross term is continuously differentiable. -/
theorem contDiffOn_fluxCross (hΩ : IsOpen Ω) (hv : ContDiffOn ℝ 2 v Ω) (hq : ContDiffOn ℝ 1 q Ω)
    (τ : ℝ) (j : ι) : ContDiffOn ℝ 1 (P.fluxCross v q τ j) Ω := by
  have hw : ∀ i, ContDiffOn ℝ 1 (dirDeriv e v i) Ω := fun i =>
    contDiffOn_dirDeriv e hΩ (n := 1) (by exact_mod_cast hv) i
  have hv1 : ContDiffOn ℝ 1 v Ω := hv.of_le one_le_two
  exact ((P.contDiffOn_X j).mul ((hv1.inner ℝ (ContDiffOn.sum fun i _ =>
      (P.contDiffOn_S i).clm_apply (hw i))).sub
      (contDiffOn_const.mul (hq.mul (hv1.inner ℝ hv1))))).sub
    (hv1.inner ℝ ((P.contDiffOn_S j).clm_apply
      (ContDiffOn.sum fun i _ => (P.contDiffOn_X i).smul (hw i))))

/-- The flux of the square is continuously differentiable. -/
theorem contDiffOn_fluxSq (hΩ : IsOpen Ω) (hv : ContDiffOn ℝ 2 v Ω) (j : ι) :
    ContDiffOn ℝ 1 (P.fluxSq v j) Ω :=
  (ContDiffOn.sum fun i _ => (P.contDiffOn_antiPart i j).clm_apply
    (contDiffOn_dirDeriv e hΩ (n := 1) (by exact_mod_cast hv) i)).inner ℝ
    (hv.of_le one_le_two)

/-- The divergence of the flux of the cross term. -/
theorem sum_cross (hΩ : IsOpen Ω) (hv : ContDiffOn ℝ 2 v Ω) (hq : ContDiffOn ℝ 1 q Ω) (τ : ℝ)
    {x : E} (hx : x ∈ Ω) :
    ∑ j, dirDeriv e (P.fluxCross v q τ j) j x =
      2 * ⟪P.along v x + ((1 / 2) * P.divX x) • v x,
          P.tang v x + (1 / 2 : ℝ) • P.divS x (v x) - (τ * q x) • v x⟫ -
        ⟪v x, ∑ j, P.comm j x (P.tangDeriv v j x)⟫ - τ * P.along q x * ⟪v x, v x⟫ := by
  have hdw := fun i => differentiableAt_of_contDiffOn hΩ
    (contDiffOn_dirDeriv e hΩ (n := 1) (by exact_mod_cast hv) i) hx
  have hdv := differentiableAt_of_contDiffOn hΩ (hv.of_le one_le_two) hx
  have hdq := differentiableAt_of_contDiffOn hΩ hq hx
  have hdX := fun i => differentiableAt_of_contDiffOn hΩ (P.contDiffOn_X i) hx
  have hdS := fun i => differentiableAt_of_contDiffOn hΩ (P.contDiffOn_S i) hx
  have hdT : DifferentiableAt ℝ (P.along v) x :=
    DifferentiableAt.fun_sum fun i _ => (hdX i).fun_smul (hdw i)
  have hdA : DifferentiableAt ℝ (P.tang v) x :=
    DifferentiableAt.fun_sum fun i _ => (hdS i).clm_apply (hdw i)
  have hA : ∀ j, dirDeriv e (P.tang v) j x = ∑ i, (P.S i x (dirDeriv e (dirDeriv e v i) j x) +
      dirDeriv e (P.S i) j x (dirDeriv e v i x)) := fun j =>
    (dirDeriv_sum (f := fun i y => P.S i y (dirDeriv e v i y)) e univ
      (fun i _ => (hdS i).clm_apply (hdw i)) j).trans
      (sum_congr rfl fun i _ => dirDeriv_clm_apply e (hdS i) (hdw i) j)
  have hT : ∀ j, dirDeriv e (P.along v) j x = ∑ i, (P.X i x • dirDeriv e (dirDeriv e v i) j x +
      dirDeriv e (P.X i) j x • dirDeriv e v i x) := fun j =>
    (dirDeriv_sum (f := fun i y => P.X i y • dirDeriv e v i y) e univ
      (fun i _ => (hdX i).fun_smul (hdw i)) j).trans
      (sum_congr rfl fun i _ => dirDeriv_smul e (hdX i) (hdw i) j)
  have hterm : ∀ j, dirDeriv e (P.fluxCross v q τ j) j x =
      P.X j x * (⟪v x, dirDeriv e (P.tang v) j x⟫ + ⟪dirDeriv e v j x, P.tang v x⟫ -
        τ * (q x * (2 * ⟪dirDeriv e v j x, v x⟫) + dirDeriv e q j x * ⟪v x, v x⟫)) +
      dirDeriv e (P.X j) j x * (⟪v x, P.tang v x⟫ - τ * (q x * ⟪v x, v x⟫)) -
      (⟪v x, P.S j x (dirDeriv e (P.along v) j x) + dirDeriv e (P.S j) j x (P.along v x)⟫ +
        ⟪dirDeriv e v j x, P.S j x (P.along v x)⟫) := fun j => by
    have hτ : DifferentiableAt ℝ (fun y => τ • (q y • ⟪v y, v y⟫)) x :=
      (differentiableAt_const τ).fun_smul (hdq.fun_smul (hdv.inner ℝ hdv))
    have hd1 : DifferentiableAt ℝ
        (fun y => ⟪v y, P.tang v y⟫ - τ • (q y • ⟪v y, v y⟫)) x :=
      (hdv.inner ℝ hdA).fun_sub hτ
    refine Eq.trans (dirDeriv_sub
      (f := fun y => P.X j y • (⟪v y, P.tang v y⟫ - τ • (q y • ⟪v y, v y⟫)))
      (g := fun y => ⟪v y, P.S j y (P.along v y)⟫) e ((hdX j).fun_smul hd1)
      (hdv.inner ℝ ((hdS j).clm_apply hdT)) j) ?_
    rw [dirDeriv_smul e (hdX j) hd1, dirDeriv_sub e (hdv.inner ℝ hdA) hτ,
      dirDeriv_smul e (differentiableAt_const τ) (hdq.fun_smul (hdv.inner ℝ hdv)),
      dirDeriv_smul e hdq (hdv.inner ℝ hdv), dirDeriv_inner e hdv hdA, dirDeriv_inner e hdv hdv,
      dirDeriv_inner e hdv ((hdS j).clm_apply hdT), dirDeriv_clm_apply e (hdS j) hdT,
      real_inner_comm (v x) (dirDeriv e v j x),
      dirDeriv_eq_zero_of_eqOn_const e hΩ (f := fun _ : E => τ) (fun _ _ => rfl) hx]
    simp only [smul_eq_mul]
    ring
  -- the terms of second order cancel, the others of first order form the commutator
  have h2 : ∑ j, P.X j x * ⟪v x, dirDeriv e (P.tang v) j x⟫ -
      ∑ j, ⟪v x, P.S j x (dirDeriv e (P.along v) j x)⟫ =
        -⟪v x, ∑ j, P.comm j x (P.tangDeriv v j x)⟫ := by
    rw [P.sum_tangential (P.sum_dt_comm hΩ hx)]
    simp only [hA, hT, comm, map_sum, map_add, map_smul, inner_sum, inner_add_right,
      inner_smul_right, sub_apply, _root_.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      inner_sub_right, mul_sum, mul_add, sum_add_distrib, sum_sub_distrib]
    rw [sum_comm (f := fun j i => P.X i x * ⟪v x, P.S j x (dirDeriv e (dirDeriv e v i) j x)⟫)]
    rw [sum_comm (f := fun j i => dirDeriv e (P.X i) j x * _)]
    rw [sum_comm (f := fun j i => P.X i x * ⟪v x, dirDeriv e (P.S j) i x _⟫)]
    have : ∀ i j, dirDeriv e (dirDeriv e v i) j x = dirDeriv e (dirDeriv e v j) i x :=
      dirDeriv_comm e hΩ hv hx
    simp only [fun i j => this i j] at *
    linarith
  have e1 : ∑ j, P.X j x * ⟪dirDeriv e v j x, P.tang v x⟫ = ⟪P.along v x, P.tang v x⟫ := by
    simp only [along, sum_inner, real_inner_smul_left]
  have e2 : ∑ j, P.X j x * ⟪dirDeriv e v j x, v x⟫ = ⟪P.along v x, v x⟫ := by
    simp only [along, sum_inner, real_inner_smul_left]
  have e3 : ∑ j, P.X j x * dirDeriv e q j x = P.along q x := by
    simp only [along, smul_eq_mul]
  have e4 : ∑ j, ⟪dirDeriv e v j x, P.S j x (P.along v x)⟫ = -⟪P.along v x, P.tang v x⟫ := by
    have : ∀ j, ⟪dirDeriv e v j x, P.S j x (P.along v x)⟫ =
        -⟪P.along v x, P.S j x (dirDeriv e v j x)⟫ := fun j => by
      rw [real_inner_comm, P.skew j x hx]
    simp only [this, tang, inner_sum, sum_neg_distrib]
  have e5 : ∑ j, ⟪v x, dirDeriv e (P.S j) j x (P.along v x)⟫ =
      -⟪P.along v x, P.divS x (v x)⟫ := by
    have : ∀ j, ⟪v x, dirDeriv e (P.S j) j x (P.along v x)⟫ =
        -⟪P.along v x, dirDeriv e (P.S j) j x (v x)⟫ := fun j => by
      rw [real_inner_comm, P.skew_dirDeriv hΩ hx]
    simp only [this, divS, _root_.sum_apply, inner_sum, sum_neg_distrib]
  have e6 : ⟪v x, P.divS x (v x)⟫ = 0 := by
    simp only [divS, _root_.sum_apply, inner_sum]
    refine sum_eq_zero fun j _ => ?_
    have := P.skew_dirDeriv hΩ hx j j (v x) (v x)
    rw [real_inner_comm] at this
    linarith
  have e7 : ∑ j, P.X j x * (q x * (2 * ⟪dirDeriv e v j x, v x⟫)) =
      q x * (2 * ⟪P.along v x, v x⟫) := by
    rw [← e2, mul_sum, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  calc ∑ j, dirDeriv e (P.fluxCross v q τ j) j x
      = (∑ j, P.X j x * ⟪v x, dirDeriv e (P.tang v) j x⟫ -
          ∑ j, ⟪v x, P.S j x (dirDeriv e (P.along v) j x)⟫) +
        ∑ j, P.X j x * ⟪dirDeriv e v j x, P.tang v x⟫ -
        τ * ∑ j, P.X j x * (q x * (2 * ⟪dirDeriv e v j x, v x⟫)) -
        τ * ⟪v x, v x⟫ * ∑ j, P.X j x * dirDeriv e q j x +
        P.divX x * (⟪v x, P.tang v x⟫ - τ * (q x * ⟪v x, v x⟫)) -
        ∑ j, ⟪v x, dirDeriv e (P.S j) j x (P.along v x)⟫ -
        ∑ j, ⟪dirDeriv e v j x, P.S j x (P.along v x)⟫ := by
        rw [divX, sum_mul, mul_sum, mul_sum]
        simp only [← sum_sub_distrib, ← sum_add_distrib, hterm, inner_add_right]
        exact sum_congr rfl fun j _ => by ring
    _ = _ := by
        rw [h2, e1, e7, e3, e5, e4]
        simp only [inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right, e6]
        ring

/-- The square of the tangential operator is the quadratic form of its symbol up to a
divergence and a tangential term. -/
theorem sum_norm_sq (hΩ : IsOpen Ω) (hv : ContDiffOn ℝ 2 v Ω) {x : E} (hx : x ∈ Ω) :
    ∑ j, dirDeriv e (P.fluxSq v j) j x =
      ⟪∑ i, P.antiDiv i x (P.tangDeriv v i x), v x⟫ + ‖P.tang v x‖ ^ 2 - P.symbolForm v x := by
  have hdw := fun i => differentiableAt_of_contDiffOn hΩ
    (contDiffOn_dirDeriv e hΩ (n := 1) (by exact_mod_cast hv) i) hx
  have hdv := differentiableAt_of_contDiffOn hΩ (hv.of_le one_le_two) hx
  have hdM := fun i j => differentiableAt_of_contDiffOn hΩ (P.contDiffOn_antiPart i j) hx
  have hterm : ∀ j, dirDeriv e (P.fluxSq v j) j x =
      ∑ i, ⟪P.antiPart i j x (dirDeriv e v i x), dirDeriv e v j x⟫ +
      ∑ i, ⟪P.antiPart i j x (dirDeriv e (dirDeriv e v i) j x), v x⟫ +
      ∑ i, ⟪dirDeriv e (P.antiPart i j) j x (dirDeriv e v i x), v x⟫ := fun j => by
    refine Eq.trans (dirDeriv_inner (f := fun y => ∑ i, P.antiPart i j y (dirDeriv e v i y)) e
      (DifferentiableAt.fun_sum fun i _ => (hdM i j).clm_apply (hdw i)) hdv j) ?_
    rw [dirDeriv_sum (f := fun i y => P.antiPart i j y (dirDeriv e v i y)) e univ
      fun i _ => (hdM i j).clm_apply (hdw i)]
    simp only [sum_inner, dirDeriv_clm_apply e (hdM _ _) (hdw _), inner_add_left,
      sum_add_distrib, add_assoc]
  have hzero : ∑ j, ∑ i, ⟪P.antiPart i j x (dirDeriv e (dirDeriv e v i) j x), v x⟫ = 0 := by
    refine eq_zero_of_self_eq_neg (sum_comm.trans ?_)
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [dirDeriv_comm e hΩ hv hx j i, antiPart, antiPart, ← neg_sub ((P.S i x).comp (P.S j x)),
      smul_neg, neg_apply, inner_neg_left]
  have hsq : ‖P.tang v x‖ ^ 2 - P.symbolForm v x =
      ∑ j, ∑ i, ⟪P.antiPart i j x (dirDeriv e v i x), dirDeriv e v j x⟫ := by
    rw [← real_inner_self_eq_norm_sq, tang, sum_inner, symbolForm, mul_sum,
      ← sum_sub_distrib, sum_comm (f := fun j i => ⟪P.antiPart i j x _, _⟫)]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have hs : ⟪P.S i x (dirDeriv e v i x), P.S j x (dirDeriv e v j x)⟫ =
        -⟪P.S j x (P.S i x (dirDeriv e v i x)), dirDeriv e v j x⟫ := by
      rw [P.skew j x hx, neg_neg]
    simp only [antiPart, FunLike.coe_smul, Pi.smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, real_inner_smul_left, inner_sub_left, inner_add_left, hs]
    ring
  have hN : ⟪∑ i, P.antiDiv i x (P.tangDeriv v i x), v x⟫ =
      ∑ j, ∑ i, ⟪dirDeriv e (P.antiPart i j) j x (dirDeriv e v i x), v x⟫ := by
    rw [P.sum_tangential (P.sum_dt_antiDiv hΩ hx)]
    simp only [antiDiv, _root_.sum_apply, sum_inner]
    exact sum_comm
  rw [add_sub_assoc, hN, hsq]
  simp only [hterm, sum_add_distrib, hzero]
  ring

end Splitting

end DiracUniqueContinuation
