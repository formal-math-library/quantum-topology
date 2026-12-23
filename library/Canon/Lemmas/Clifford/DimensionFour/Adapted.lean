/-
The symbols of the square of a Dirac operator at the centre of an adapted frame.
-/
import Canon.Lemmas.Analysis.HeatParametrix.Expansion
import Canon.Lemmas.Clifford.DimensionFour.HeatDensity
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Symbols in an adapted frame

In coordinates around the origin a frame `e a`, connection coefficients `ν a b c`, constant
Clifford generators, endomorphisms `Ω a` of the spinor connection and a potential `P` give the
operator `-∑ a (∇_a ∇_a - ∑ c, ν a a c ∇_c) + P`, with `∇_a u = d u (e a) + Ω a u`.  When the
frame is the standard one at the origin, the connection vanishes there and its derivative is
antisymmetric there, the Taylor coefficients of the operator have the symbols `E`, `B`, `Q`
needed by the heat parametrix.
-/

open Finset HeatParametrix AddMonoidAlgebra
open scoped Topology ContDiff

noncomputable section

namespace CliffordFour

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The second order coefficients `∑ a, e a i * e a j`. -/
def secondCoeff (A : Type*) [NormedRing A] [NormedAlgebra ℝ A]
    (e : Fin 4 → (Fin 4 → ℝ) → Fin 4 → ℝ) (z : Fin 4 → ℝ) (i j : Fin 4) : A :=
  algebraMap ℝ A (∑ a, e a z i * e a z j)

/-- The first order coefficients. -/
def firstCoeff (e : Fin 4 → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (ν : Fin 4 → Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ) (Ω : Fin 4 → (Fin 4 → ℝ) → A)
    (z : Fin 4 → ℝ) (j : Fin 4) : A :=
  -∑ a, (algebraMap ℝ A (fderiv ℝ (fun y => e a y j) z (e a z) - ∑ c, ν a a c z * e c z j)
    + (2 * e a z j) • Ω a z)

/-- The zeroth order coefficient. -/
def zerothCoeff (e : Fin 4 → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (ν : Fin 4 → Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ) (Ω : Fin 4 → (Fin 4 → ℝ) → A)
    (P : (Fin 4 → ℝ) → A) (z : Fin 4 → ℝ) : A :=
  P z - ∑ a, (fderiv ℝ (Ω a) z (e a z) + Ω a z * Ω a z - ∑ c, ν a a c z • Ω c z)

/-- The covariant derivative along a field of the frame. -/
def frameDeriv (e : Fin 4 → (Fin 4 → ℝ) → Fin 4 → ℝ) (Ω : Fin 4 → (Fin 4 → ℝ) → A) (a : Fin 4)
    (u : (Fin 4 → ℝ) → A) (z : Fin 4 → ℝ) : A :=
  fderiv ℝ u z (e a z) + Ω a z * u z

/-- A linear map on `ℝ ^ 4` in its values on the axes. -/
theorem clm_eq_sum {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : (Fin 4 → ℝ) →L[ℝ] G) (v : Fin 4 → ℝ) : L v = ∑ i, v i • L (Pi.single i 1) := by
  have hv : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Fin 4 → ℝ) := by
    simp [← Pi.single_smul, Finset.univ_sum_single]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul]

/-- **The operator of the coefficients** is the rough Laplacian plus the potential. -/
theorem opApply_coeff {e : Fin 4 → (Fin 4 → ℝ) → Fin 4 → ℝ}
    {ν : Fin 4 → Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ} {Ω : Fin 4 → (Fin 4 → ℝ) → A}
    (P : (Fin 4 → ℝ) → A) {u : (Fin 4 → ℝ) → A} {z : Fin 4 → ℝ}
    (he : ∀ a, DifferentiableAt ℝ (e a) z) (hΩ : ∀ a, DifferentiableAt ℝ (Ω a) z)
    (hu : ContDiff ℝ ∞ u) :
    opApply (secondCoeff A e z) (firstCoeff e ν Ω z) (zerothCoeff e ν Ω P z) u z
      = -∑ a, (frameDeriv e Ω a (frameDeriv e Ω a u) z - ∑ c, ν a a c z • frameDeriv e Ω c u z)
        + P z * u z := by
  have hp : ∀ j, DifferentiableAt ℝ (partialDeriv j u) z := fun j =>
    ((contDiff_partialDeriv j hu).differentiable (by simp)).differentiableAt
  have hej : ∀ a j, DifferentiableAt ℝ (fun y => e a y j) z := fun a j =>
    differentiableAt_pi.1 (he a) j
  have hu' : DifferentiableAt ℝ u z := (hu.differentiable (by simp)).differentiableAt
  have h1 : ∀ a, fderiv ℝ (fun y => fderiv ℝ u y (e a y)) z (e a z)
      = ∑ j, (fderiv ℝ (fun y => e a y j) z (e a z) • partialDeriv j u z
        + e a z j • ∑ i, e a z i • partialDeriv i (partialDeriv j u) z) := by
    intro a
    have hh : (fun y => fderiv ℝ u y (e a y)) = fun y => ∑ j, e a y j • partialDeriv j u y :=
      funext fun y => clm_eq_sum _ _
    rw [hh, fderiv_fun_sum (A := fun j y => e a y j • partialDeriv j u y)
      fun j _ => (hej a j).smul (hp j), FunLike.coe_sum, Finset.sum_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [fderiv_fun_smul (hej a j) (hp j)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    rw [clm_eq_sum (fderiv ℝ (partialDeriv j u) z), add_comm]
    rfl
  have hd : ∀ a, DifferentiableAt ℝ (fun y => fderiv ℝ u y (e a y)) z := fun a =>
    ((hu.fderiv_right (m := ∞) le_rfl).differentiable (by simp)).differentiableAt.clm_apply (he a)
  have h2 : ∀ a, fderiv ℝ (frameDeriv e Ω a u) z (e a z)
      = fderiv ℝ (fun y => fderiv ℝ u y (e a y)) z (e a z)
        + (fderiv ℝ (Ω a) z (e a z) * u z + Ω a z * fderiv ℝ u z (e a z)) := by
    intro a
    change fderiv ℝ (fun y => fderiv ℝ u y (e a y) + Ω a y * u y) z (e a z) = _
    rw [fderiv_fun_add (g := fun y => Ω a y * u y) (hd a) ((hΩ a).mul hu'),
      fderiv_fun_mul' (hΩ a) hu']
    simp [add_comm]
  have hpu : ∀ a, fderiv ℝ u z (e a z) = ∑ i, e a z i • partialDeriv i u z := fun a =>
    clm_eq_sum _ _
  simp only [frameDeriv] at h2 ⊢
  simp only [h2, h1, hpu, opApply, secondCoeff, firstCoeff, zerothCoeff,
    Algebra.algebraMap_eq_smul_one, Fin.sum_univ_four, add_mul, sub_mul, neg_mul, smul_mul_assoc,
    one_mul, mul_add, mul_smul_comm, mul_assoc, smul_add, smul_smul]
  module

/-- The curvature of connection coefficients that vanish at the origin. -/
def curvatureAt (ν : Fin 4 → Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ) (i j b c : Fin 4) : ℝ :=
  fderiv ℝ (ν j b c) 0 (Pi.single i 1) - fderiv ℝ (ν i b c) 0 (Pi.single j 1)

/-- The conditions on the data of an adapted frame at the origin. -/
structure IsAdapted (γ : Fin 4 → A) (e : Fin 4 → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (ν : Fin 4 → Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ) (Ω : Fin 4 → (Fin 4 → ℝ) → A)
    (P : (Fin 4 → ℝ) → A) (F : Fin 4 → Fin 4 → A) : Prop where
  /-- The fields are smooth. -/
  contDiffAt_frame : ∀ a, ContDiffAt ℝ ∞ (e a) 0
  /-- The coefficients are smooth. -/
  contDiffAt_coeff : ∀ a b c, ContDiffAt ℝ ∞ (ν a b c) 0
  /-- The connection on spinors is smooth. -/
  contDiffAt_conn : ∀ a, ContDiffAt ℝ ∞ (Ω a) 0
  /-- The potential is smooth. -/
  contDiffAt_pot : ContDiffAt ℝ ∞ P 0
  /-- The connection of the frame is metric. -/
  coeff_skew : ∀ a b c, ∀ᶠ z in 𝓝 0, ν a c b z = -ν a b c z
  /-- The connection on spinors is that of the frame up to a coefficient. -/
  conn_mem : ∀ a, ∀ᶠ z in 𝓝 0,
    Ω a z - (4⁻¹ : ℝ) • ∑ b, ∑ c, ν a b c z • (γ b * γ c) ∈ filtration γ 0
  /-- The potential has degree two. -/
  pot_mem : ∀ᶠ z in 𝓝 0, P z ∈ filtration γ 2
  /-- The symbol of the potential at the origin. -/
  pot_zero : P 0 - twoForm γ F ∈ filtration γ 1
  /-- The coefficients of the symbol commute with the generators. -/
  twist_mem : ∀ a b, F a b ∈ coefficients γ
  /-- The frame is standard at the origin. -/
  frame_zero : ∀ a, e a 0 = Pi.single a 1
  /-- The coefficients vanish at the origin. -/
  coeff_zero : ∀ a b c, ν a b c 0 = 0
  /-- The frame is radially parallel to second order. -/
  radial : ∀ k j b c,
    fderiv ℝ (ν j b c) 0 (Pi.single k 1) = -fderiv ℝ (ν k b c) 0 (Pi.single j 1)

omit [NormedRing A] [NormedAlgebra ℝ A] in
/-- The derivative of a function valued in a closed subspace lies in it. -/
theorem fderiv_mem {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {S : Submodule ℝ B}
    [IsClosed (S : Set B)] {f : (Fin 4 → ℝ) → B} {z : Fin 4 → ℝ} (hf : ContDiffAt ℝ 1 f z)
    (hS : ∀ᶠ y in 𝓝 z, f y ∈ S) (v : Fin 4 → ℝ) : fderiv ℝ f z v ∈ S := by
  have h := iteratedFDeriv_mem (m := 1) hf hS fun _ => v
  rwa [iteratedFDeriv_one_apply] at h

/-- The second derivative on two axes as an iterated derivative. -/
theorem iteratedFDeriv_two_eq {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : (Fin 4 → ℝ) → B} {z : Fin 4 → ℝ} (hf : DifferentiableAt ℝ (fderiv ℝ f) z)
    (v : Fin 2 → Fin 4 → ℝ) :
    iteratedFDeriv ℝ 2 f z v = fderiv ℝ (fun y => fderiv ℝ f y (v 1)) z (v 0) := by
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hf (differentiableAt_const _)]
  simp

variable {γ : Fin 4 → A} {e : Fin 4 → (Fin 4 → ℝ) → Fin 4 → ℝ}
  {ν : Fin 4 → Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ} {Ω : Fin 4 → (Fin 4 → ℝ) → A}
  {P : (Fin 4 → ℝ) → A} {F : Fin 4 → Fin 4 → A}

/-- The steps of the filtration are closed. -/
theorem isClosed_filtration [FiniteDimensional ℝ A] (γ : Fin 4 → A) (k : ℕ) :
    IsClosed (filtration γ k : Set A) :=
  (filtration γ k).closed_of_finiteDimensional

namespace IsAdapted

variable (h : IsAdapted γ e ν Ω P F)
include h

/-- The connection on spinors has degree two near the origin. -/
theorem conn_mem_two (a : Fin 4) : ∀ᶠ z in 𝓝 0, Ω a z ∈ filtration γ 2 := by
  filter_upwards [h.conn_mem a] with z hz
  rw [← sub_add_cancel (Ω a z) ((4⁻¹ : ℝ) • ∑ b, ∑ c, ν a b c z • (γ b * γ c))]
  refine add_mem (filtration_mono γ (Nat.zero_le 2) hz)
    (Submodule.smul_mem _ _ (sum_mem fun b _ => sum_mem fun c _ => Submodule.smul_mem _ _ ?_))
  simpa [word] using word_mul_mem_filtration (γ := γ) (l := [b, c]) le_rfl (one_mem _)

/-- The connection on spinors is a coefficient at the origin. -/
theorem conn_zero_mem (a : Fin 4) : Ω a 0 ∈ filtration γ 0 := by
  simpa [h.coeff_zero] using (h.conn_mem a).self_of_nhds

/-- The zeroth order coefficient is smooth. -/
theorem contDiffAt_zerothCoeff : ContDiffAt ℝ ∞ (zerothCoeff e ν Ω P) 0 :=
  h.contDiffAt_pot.sub (ContDiffAt.sum fun a _ =>
    ((((h.contDiffAt_conn a).fderiv_right (m := ∞) le_rfl).clm_apply (h.contDiffAt_frame a)).add
      ((h.contDiffAt_conn a).mul (h.contDiffAt_conn a))).sub
      (ContDiffAt.sum fun c _ => (h.contDiffAt_coeff a a c).smul (h.contDiffAt_conn c)))

/-- The first order coefficients are smooth. -/
theorem contDiffAt_firstCoeff (j : Fin 4) :
    ContDiffAt ℝ ∞ (fun z => firstCoeff e ν Ω z j) 0 := by
  have he : ∀ a k, ContDiffAt ℝ ∞ (fun y => e a y k) 0 := fun a k =>
    contDiffAt_pi.1 (h.contDiffAt_frame a) k
  refine (ContDiffAt.sum fun a _ => ?_).neg
  refine ((Algebra.linearMap ℝ A).toContinuousLinearMap.contDiff.contDiffAt.comp 0 ?_).add
    ((contDiffAt_const.mul (he a j)).smul (h.contDiffAt_conn a))
  exact (((he a j).fderiv_right (m := ∞) le_rfl).clm_apply (h.contDiffAt_frame a)).sub
    (ContDiffAt.sum fun c _ => (h.contDiffAt_coeff a a c).mul (he c j))

omit h in
/-- The second order coefficients are scalars. -/
theorem secondCoeff_mem (γ : Fin 4 → A) (z : Fin 4 → ℝ) (i j : Fin 4) :
    secondCoeff A e z i j ∈ filtration γ 0 :=
  mem_filtration_zero (algebraMap_mem_coefficients γ _)

/-- The first order coefficients have degree two near the origin. -/
theorem firstCoeff_mem (j : Fin 4) : ∀ᶠ z in 𝓝 0, firstCoeff e ν Ω z j ∈ filtration γ 2 := by
  filter_upwards [Filter.eventually_all.2 h.conn_mem_two] with z hz
  exact neg_mem (sum_mem fun a _ => add_mem
    (filtration_mono γ (Nat.zero_le 2) (mem_filtration_zero (algebraMap_mem_coefficients γ _)))
    (Submodule.smul_mem _ _ (hz a)))

/-- The first order coefficients are scalar at the origin. -/
theorem firstCoeff_zero_mem (j : Fin 4) : firstCoeff e ν Ω 0 j ∈ filtration γ 0 :=
  neg_mem (sum_mem fun a _ => add_mem (mem_filtration_zero (algebraMap_mem_coefficients γ _))
    (Submodule.smul_mem _ _ (h.conn_zero_mem a)))

variable [FiniteDimensional ℝ A]

/-- The terms of the zeroth order coefficient of degree two near the origin. -/
theorem linearPart_mem : ∀ᶠ z in 𝓝 0,
    P z - ∑ a, (fderiv ℝ (Ω a) z (e a z) - ∑ c, ν a a c z • Ω c z) ∈ filtration γ 2 := by
  have hc : ∀ a, ∀ᶠ z in 𝓝 0, ContDiffAt ℝ 1 (Ω a) z := fun a =>
    ((h.contDiffAt_conn a).of_le (mod_cast le_top)).eventually (by simp)
  filter_upwards [(Filter.eventually_all.2 h.conn_mem_two).eventually_nhds, h.pot_mem,
    Filter.eventually_all.2 hc] with z hz hP hd
  refine sub_mem hP (sum_mem fun a _ => sub_mem ?_
    (sum_mem fun c _ => Submodule.smul_mem _ _ (hz.self_of_nhds c)))
  have := isClosed_filtration γ 2
  exact fderiv_mem (hd a) (hz.mono fun y hy => hy a) _

/-- The zeroth order coefficient has degree four near the origin. -/
theorem zerothCoeff_mem : ∀ᶠ z in 𝓝 0, zerothCoeff e ν Ω P z ∈ filtration γ 4 := by
  filter_upwards [h.linearPart_mem, Filter.eventually_all.2 h.conn_mem_two] with z hl hz
  have he : zerothCoeff e ν Ω P z
      = P z - ∑ a, (fderiv ℝ (Ω a) z (e a z) - ∑ c, ν a a c z • Ω c z)
        - ∑ a, Ω a z * Ω a z := by
    simp only [zerothCoeff, sum_sub_distrib, sum_add_distrib]
    abel
  rw [he]
  refine sub_mem (filtration_mono γ (by norm_num) hl) (sum_mem fun a _ => ?_)
  have h4 := mul_mem_filtration (hz a) (hz a)
  exact h4

variable (hγ : IsCliffordFamily γ)
include hγ

/-- **The derivative of the connection on spinors** is minus half the curvature two-form, up to
a coefficient. -/
theorem fderiv_conn_mem (a k : Fin 4) :
    fderiv ℝ (Ω a) 0 (Pi.single k 1) + (2⁻¹ : ℝ) • spinCurvature γ (curvatureAt ν) a k
      ∈ filtration γ 0 := by
  have hν : ∀ b c, DifferentiableAt ℝ (ν a b c) 0 := fun b c =>
    (h.contDiffAt_coeff a b c).differentiableAt (by simp)
  have hq : DifferentiableAt ℝ
      (fun z => (4⁻¹ : ℝ) • ∑ b, ∑ c, ν a b c z • (γ b * γ c)) 0 :=
    (DifferentiableAt.fun_sum fun b _ => DifferentiableAt.fun_sum fun c _ =>
      (hν b c).smul_const (γ b * γ c)).fun_const_smul _
  have hΩ := (h.contDiffAt_conn a).differentiableAt (by simp)
  have := isClosed_filtration γ 0
  have hd : ContDiffAt ℝ ∞
      (fun z => Ω a z - (4⁻¹ : ℝ) • ∑ b, ∑ c, ν a b c z • (γ b * γ c)) 0 :=
    (h.contDiffAt_conn a).sub ((ContDiffAt.sum fun b _ => ContDiffAt.sum fun c _ =>
      (h.contDiffAt_coeff a b c).smul contDiffAt_const).const_smul (4⁻¹ : ℝ))
  have hm := fderiv_mem (S := filtration γ 0) (hd.of_le (mod_cast le_top)) (h.conn_mem a)
    (Pi.single k 1)
  rw [fderiv_fun_sub hΩ hq] at hm
  convert hm using 1
  rw [sub_apply, sub_eq_add_neg]
  congr 1
  have hskew : ∀ b c, fderiv ℝ (ν a c b) 0 (Pi.single k 1)
      = -fderiv ℝ (ν a b c) 0 (Pi.single k 1) := fun b c => by
    rw [Filter.EventuallyEq.fderiv_eq (h.coeff_skew a b c), fderiv_fun_neg]
    rfl
  have hRs : ∀ b c, algebraMap ℝ A (curvatureAt ν a k c b)
      = -algebraMap ℝ A (curvatureAt ν a k b c) := fun b c => by
    rw [curvatureAt, curvatureAt, h.radial a k c b, h.radial a k b c, hskew b c]
    simp only [map_sub, map_neg]
    abel
  rw [spinCurvature, hγ.twoForm_eq_sum hRs, fderiv_fun_const_smul
    (DifferentiableAt.fun_sum fun b _ => DifferentiableAt.fun_sum fun c _ =>
      (hν b c).smul_const (γ b * γ c)), smul_apply,
    fderiv_fun_sum (A := fun b z => ∑ c, ν a b c z • (γ b * γ c))
      fun b _ => DifferentiableAt.fun_sum fun c _ => (hν b c).smul_const (γ b * γ c)]
  simp only [FunLike.coe_sum, Finset.sum_apply,
    fun b => fderiv_fun_sum (𝕜 := ℝ) (u := univ) (A := fun c z => ν a b c z • (γ b * γ c))
      (x := (0 : Fin 4 → ℝ)) fun c _ => (hν b c).smul_const (γ b * γ c),
    fderiv_smul_const (hν _ _), ContinuousLinearMap.smulRight_apply,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_sum, smul_smul,
    ← sum_neg_distrib, ← neg_smul]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  congr 1
  rw [curvatureAt, h.radial a k b c]
  ring

/-- The linear first order symbol. -/
theorem fderiv_firstCoeff_mem (j k : Fin 4) :
    fderiv ℝ (fun z => firstCoeff e ν Ω z j) 0 (Pi.single k 1)
      - spinCurvature γ (curvatureAt ν) j k ∈ filtration γ 1 := by
  let g : (Fin 4 → ℝ) → ℝ := fun z =>
    ∑ a, (fderiv ℝ (fun y => e a y j) z (e a z) - ∑ c, ν a a c z * e c z j)
  have he : ∀ a l, ContDiffAt ℝ ∞ (fun y => e a y l) 0 := fun a l =>
    contDiffAt_pi.1 (h.contDiffAt_frame a) l
  have hg : DifferentiableAt ℝ g 0 := (ContDiffAt.sum fun a _ =>
    (((he a j).fderiv_right (m := ∞) le_rfl).clm_apply (h.contDiffAt_frame a)).sub
    (ContDiffAt.sum fun c _ => (h.contDiffAt_coeff a a c).mul (he c j))).differentiableAt
      (by simp)
  have hf : (fun z => firstCoeff e ν Ω z j)
      = fun z => -(g z • (1 : A) + ∑ a, (2 * e a z j) • Ω a z) := by
    funext z
    simp only [firstCoeff, g, sum_add_distrib, Algebra.algebraMap_eq_smul_one, ← sum_smul]
  have h2 : ∀ a, DifferentiableAt ℝ (fun z => (2 * e a z j) • Ω a z) 0 := fun a =>
    (((he a j).differentiableAt (by simp)).const_mul 2).smul
      ((h.contDiffAt_conn a).differentiableAt (by simp))
  rw [hf, fderiv_fun_neg, fderiv_fun_add (hg.smul_const _) (DifferentiableAt.fun_sum fun a _ => h2 a),
    fderiv_smul_const hg, fderiv_fun_sum fun a _ => h2 a]
  simp only [neg_apply, add_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply,
    fun a => fderiv_fun_smul (((he a j).differentiableAt (by simp)).const_mul (2 : ℝ))
      ((h.contDiffAt_conn a).differentiableAt (by simp)),
    smul_apply, h.frame_zero, sum_add_distrib]
  rw [sum_eq_single j (fun a _ ha => by simp [ha.symm]) (by simp),
    Pi.single_eq_same, mul_one]
  refine filtration_mono γ zero_le_one ?_
  have hj := Submodule.smul_mem _ (-2 : ℝ) (h.fderiv_conn_mem hγ j k)
  have h1 : (fderiv ℝ g 0 (Pi.single k 1)) • (1 : A) ∈ filtration γ 0 :=
    Submodule.smul_mem _ _ (one_mem_filtration γ)
  convert sub_mem (sub_mem hj h1) (sum_mem (t := univ) fun a _ => Submodule.smul_mem _
    ((fderiv ℝ (fun z => 2 * e a z j) 0) (Pi.single k 1)) (h.conn_zero_mem a)) using 1
  module

omit h hγ [FiniteDimensional ℝ A] in
/-- A difference of squares in the filtration. -/
theorem mul_sub_mem {x y X Y : A} (hX : X ∈ filtration γ 2) (hy : y ∈ filtration γ 2)
    (hx : x - X ∈ filtration γ 0) (hY : y - Y ∈ filtration γ 0) :
    x * y - X * Y ∈ filtration γ 2 := by
  rw [show x * y - X * Y = (x - X) * y + X * (y - Y) by noncomm_ring]
  exact add_mem (by simpa using mul_mem_filtration hx hy)
    (by simpa using mul_mem_filtration hX hY)

/-- The zeroth order coefficient at the origin. -/
theorem zerothCoeff_zero_mem :
    zerothCoeff e ν Ω P 0 - twoForm γ F ∈ filtration γ 1 := by
  have hd : ∀ a, fderiv ℝ (Ω a) 0 (e a 0) ∈ filtration γ 0 := fun a => by
    rw [h.frame_zero]
    have hR : spinCurvature γ (curvatureAt ν) a a = 0 := by
      simp [spinCurvature, twoForm, curvatureAt]
    simpa [hR] using h.fderiv_conn_mem hγ a a
  simp only [zerothCoeff, h.coeff_zero, zero_smul, sum_const_zero, sub_zero]
  rw [sub_right_comm]
  exact sub_mem h.pot_zero (filtration_mono γ zero_le_one (sum_mem fun a _ => add_mem (hd a)
    (by simpa using mul_mem_filtration (h.conn_zero_mem a) (h.conn_zero_mem a))))

omit hγ in
/-- The zeroth order coefficient has degree two to first order. -/
theorem fderiv_zerothCoeff_mem (v : Fin 4 → ℝ) :
    fderiv ℝ (zerothCoeff e ν Ω P) 0 v ∈ filtration γ 2 := by
  let Lp : (Fin 4 → ℝ) → A := fun z =>
    P z - ∑ a, (fderiv ℝ (Ω a) z (e a z) - ∑ c, ν a a c z • Ω c z)
  have hL : ContDiffAt ℝ ∞ Lp 0 := h.contDiffAt_pot.sub (ContDiffAt.sum fun a _ =>
    (((h.contDiffAt_conn a).fderiv_right (m := ∞) le_rfl).clm_apply (h.contDiffAt_frame a)).sub
      (ContDiffAt.sum fun c _ => (h.contDiffAt_coeff a a c).smul (h.contDiffAt_conn c)))
  have hΩ : ∀ a, DifferentiableAt ℝ (Ω a) 0 := fun a =>
    (h.contDiffAt_conn a).differentiableAt (by simp)
  have hf : zerothCoeff e ν Ω P = fun z => Lp z - ∑ a, Ω a z * Ω a z := by
    funext z
    simp only [zerothCoeff, Lp, sum_sub_distrib, sum_add_distrib]
    abel
  rw [hf, fderiv_fun_sub (hL.differentiableAt (by simp))
    (DifferentiableAt.fun_sum fun a _ => (hΩ a).fun_mul (hΩ a)),
    fderiv_fun_sum (A := fun a z => Ω a z * Ω a z) fun a _ => (hΩ a).mul (hΩ a)]
  have := isClosed_filtration γ 2
  have hd : ∀ a, fderiv ℝ (Ω a) 0 v ∈ filtration γ 2 := fun a =>
    fderiv_mem ((h.contDiffAt_conn a).of_le (mod_cast le_top)) (h.conn_mem_two a) v
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply,
    fun a => fderiv_fun_mul' (hΩ a) (hΩ a), add_apply, smul_apply]
  refine sub_mem (fderiv_mem (hL.of_le (mod_cast le_top)) h.linearPart_mem v)
    (sum_mem fun a _ => add_mem ?_ ?_)
  · simpa using mul_mem_filtration (h.conn_zero_mem a) (hd a)
  · simpa using mul_mem_filtration (hd a) (h.conn_zero_mem a)

/-- **The quadratic zeroth order symbol.** -/
theorem iteratedFDeriv_zerothCoeff_mem (j k : Fin 4) :
    (2⁻¹ : ℝ) • iteratedFDeriv ℝ 2 (zerothCoeff e ν Ω P) 0
        ![Pi.single j 1, Pi.single k 1]
      - (2⁻¹ : ℝ) • (quadSymbol (spinCurvature γ (curvatureAt ν)) j k
        + quadSymbol (spinCurvature γ (curvatureAt ν)) k j) ∈ filtration γ 3 := by
  let Lp : (Fin 4 → ℝ) → A := fun z =>
    P z - ∑ a, (fderiv ℝ (Ω a) z (e a z) - ∑ c, ν a a c z • Ω c z)
  have hL : ContDiffAt ℝ ∞ Lp 0 := h.contDiffAt_pot.sub (ContDiffAt.sum fun a _ =>
    (((h.contDiffAt_conn a).fderiv_right (m := ∞) le_rfl).clm_apply (h.contDiffAt_frame a)).sub
      (ContDiffAt.sum fun c _ => (h.contDiffAt_coeff a a c).smul (h.contDiffAt_conn c)))
  have hf : zerothCoeff e ν Ω P = fun z => Lp z - ∑ a, Ω a z * Ω a z := by
    funext z
    simp only [zerothCoeff, Lp, sum_sub_distrib, sum_add_distrib]
    abel
  set v : Fin 2 → Fin 4 → ℝ := ![Pi.single j 1, Pi.single k 1]
  have := isClosed_filtration γ 2
  have h2 : ((2 : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hLm := iteratedFDeriv_mem (m := 2) (hL.of_le h2) h.linearPart_mem v
  let W : Fin 4 → A := fun a =>
    fderiv ℝ (fun y => fderiv ℝ (Ω a) y (Pi.single k 1)) 0 (Pi.single j 1)
  have hsq : ∀ a, iteratedFDeriv ℝ 2 (fun z => Ω a z * Ω a z) 0 v
      = fderiv ℝ (Ω a) 0 (Pi.single j 1) * fderiv ℝ (Ω a) 0 (Pi.single k 1)
        + fderiv ℝ (Ω a) 0 (Pi.single k 1) * fderiv ℝ (Ω a) 0 (Pi.single j 1)
        + (W a * Ω a 0 + Ω a 0 * W a) := by
    intro a
    have hc := h.contDiffAt_conn a
    have hd := hc.differentiableAt (by simp)
    have hd' : DifferentiableAt ℝ (fun y => fderiv ℝ (Ω a) y (Pi.single k 1)) 0 :=
      (((hc.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const)).differentiableAt (by simp)
    rw [iteratedFDeriv_two_eq (((hc.mul hc).fderiv_right (m := ∞) le_rfl).differentiableAt
      (by simp))]
    have hev : (fun y => fderiv ℝ (fun z => Ω a z * Ω a z) y (Pi.single k 1)) =ᶠ[𝓝 0]
        fun y => fderiv ℝ (Ω a) y (Pi.single k 1) * Ω a y
          + Ω a y * fderiv ℝ (Ω a) y (Pi.single k 1) := by
      filter_upwards [(hc.of_le (mod_cast le_top : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with y hy
      simp [fderiv_fun_mul' (hy.differentiableAt one_ne_zero) (hy.differentiableAt one_ne_zero),
        add_comm]
    simp only [v, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    rw [hev.fderiv_eq, fderiv_fun_add (hd'.fun_mul hd) (hd.fun_mul hd'), fderiv_fun_mul' hd' hd,
      fderiv_fun_mul' hd hd']
    simp only [add_apply, smul_apply, W, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    abel
  have hsum : iteratedFDeriv ℝ 2 (zerothCoeff e ν Ω P) 0 v
      = iteratedFDeriv ℝ 2 Lp 0 v - ∑ a, iteratedFDeriv ℝ 2 (fun z => Ω a z * Ω a z) 0 v := by
    rw [hf, fun_iteratedFDeriv_sub_apply (hL.of_le h2)
      ((ContDiffAt.sum fun a _ => (h.contDiffAt_conn a).mul (h.contDiffAt_conn a)).of_le h2),
      iteratedFDeriv_fun_sum_apply
        fun a _ => ((h.contDiffAt_conn a).mul (h.contDiffAt_conn a)).of_le h2]
    simp
  set B := spinCurvature γ (curvatureAt ν)
  have hX : ∀ a l, -((2⁻¹ : ℝ) • B a l) ∈ filtration γ 2 := fun a l =>
    neg_mem (Submodule.smul_mem _ _ (spinCurvature_mem_filtration _ _ _))
  have hx : ∀ a l, fderiv ℝ (Ω a) 0 (Pi.single l 1) - -((2⁻¹ : ℝ) • B a l) ∈ filtration γ 0 :=
    fun a l => by simpa using h.fderiv_conn_mem hγ a l
  have hy : ∀ a l, fderiv ℝ (Ω a) 0 (Pi.single l 1) ∈ filtration γ 2 := fun a l => by
    simpa using add_mem (filtration_mono γ (Nat.zero_le 2) (hx a l)) (hX a l)
  have hm : ∀ a l l', fderiv ℝ (Ω a) 0 (Pi.single l 1) * fderiv ℝ (Ω a) 0 (Pi.single l' 1)
      - (4⁻¹ : ℝ) • (B a l * B a l') ∈ filtration γ 2 := fun a l l' => by
    have := mul_sub_mem (hX a l) (hy a l') (hx a l) (hx a l')
    rwa [neg_mul_neg, smul_mul_smul_comm, show (2⁻¹ : ℝ) * 2⁻¹ = 4⁻¹ by norm_num] at this
  have hW : ∀ a, W a * Ω a 0 + Ω a 0 * W a ∈ filtration γ 2 := fun a => by
    have hW' : W a ∈ filtration γ 2 := by
      have hc := h.contDiffAt_conn a
      have h' := iteratedFDeriv_mem (m := 2) (hc.of_le h2) (h.conn_mem_two a) v
      rw [iteratedFDeriv_two_eq ((hc.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp))]
        at h'
      simpa [W, v] using h'
    exact add_mem (by simpa using mul_mem_filtration hW' (h.conn_zero_mem a))
      (by simpa using mul_mem_filtration (h.conn_zero_mem a) hW')
  have key := sub_mem (Submodule.smul_mem _ (2⁻¹ : ℝ) hLm)
    (Submodule.smul_mem _ (2⁻¹ : ℝ)
      (sum_mem (t := univ) fun a _ => add_mem (add_mem (hm a j k) (hm a k j)) (hW a)))
  refine filtration_mono γ (by norm_num : 2 ≤ 3) ?_
  convert key using 1
  rw [hsum]
  simp only [hsq, quadSymbol, sum_add_distrib, sum_sub_distrib, ← smul_sum]
  module

end IsAdapted

/-- **The symbols of an adapted frame.**  A jet whose low terms are the Taylor terms of the
coefficients and whose terms lie in the filtration has the symbols `E`, `B` and `Q`. -/
theorem IsAdapted.hasSymbols [FiniteDimensional ℝ A] (h : IsAdapted γ e ν Ω P F)
    (hγ : IsCliffordFamily γ) {J : Jet A 4}
    (ha : ∀ i j m, J.a i j m ∈ CoeffsIn (filtration γ 0))
    (hb : ∀ i m, J.b i m ∈ CoeffsIn (filtration γ 2))
    (hc : ∀ m, J.c m ∈ CoeffsIn (filtration γ 4))
    (hbT : ∀ i, ∀ m ≤ 1, J.b i m = multilinearPoly fun σ => (m.factorial : ℝ)⁻¹ •
      iteratedFDeriv ℝ m (fun z => firstCoeff e ν Ω z i) 0 fun k => Pi.single (σ k) 1)
    (hcT : ∀ m ≤ 2, J.c m = multilinearPoly fun σ => (m.factorial : ℝ)⁻¹ •
      iteratedFDeriv ℝ m (zerothCoeff e ν Ω P) 0 fun k => Pi.single (σ k) 1) :
    J.HasSymbols (filtration γ) (twoForm γ F) (spinCurvature γ (curvatureAt ν))
      (quadSymbol (spinCurvature γ (curvatureAt ν))) := by
  have hexp : ∀ σ : Fin 1 → Fin 4, exponent σ = Pi.single (σ 0) 1 := fun σ => by simp [exponent]
  have hexp2 : ∀ σ : Fin 2 → Fin 4, exponent σ = Pi.single (σ 0) 1 + Pi.single (σ 1) 1 := fun σ =>
    by simp [exponent, Fin.sum_univ_two]
  have hc0 : J.c 0 = single 0 (zerothCoeff e ν Ω P 0) := by
    rw [hcT 0 (by norm_num)]
    simp [multilinearPoly, exponent]
  have hF : J.IsFiltered (filtration γ) :=
    { mono := filtration_mono γ
      mul_mem := mul_mem_filtration
      one_mem := one_mem_filtration γ
      a_mem := ha
      b_zero_mem := fun i => by
        rw [hbT i 0 zero_le_one]
        refine sum_mem fun σ _ => single_mem_coeffsIn ?_
        simpa using h.firstCoeff_zero_mem i
      b_mem := hb
      c_low_mem := fun m hm => by
        interval_cases m
        · rw [hc0]
          refine single_mem_coeffsIn ?_
          simpa using add_mem (filtration_mono γ one_le_two (h.zerothCoeff_zero_mem hγ))
            (twoForm_mem_filtration h.twist_mem)
        · rw [hcT 1 (by norm_num)]
          refine sum_mem fun σ _ => single_mem_coeffsIn ?_
          simpa [iteratedFDeriv_one_apply] using h.fderiv_zerothCoeff_mem _
      c_mem := hc }
  refine { hF with
    E_mem := twoForm_mem_filtration h.twist_mem
    B_mem := spinCurvature_mem_filtration _
    B_antisymm := spinCurvature_antisymm fun i j a b => by simp [curvatureAt]
    c_zero := ?_, b_one := fun i => ?_, c_two := ?_ }
  · rw [hc0, ← single_sub]
    exact single_mem_coeffsIn (h.zerothCoeff_zero_mem hγ)
  · rw [hbT i 1 le_rfl, multilinearPoly,
      ← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp, ← sum_sub_distrib]
    refine sum_mem fun j _ => ?_
    rw [hexp]
    simp only [Equiv.funUnique_symm_apply, uniqueElim_const]
    rw [← single_sub]
    refine single_mem_coeffsIn ?_
    simpa [iteratedFDeriv_one_apply] using h.fderiv_firstCoeff_mem hγ i j
  · set Q := quadSymbol (spinCurvature γ (curvatureAt ν))
    have hsym : ∑ i, ∑ j, single (Pi.single i 1 + Pi.single j 1) (Q i j)
        = ∑ i, ∑ j, (single (Pi.single i 1 + Pi.single j 1)
          ((2⁻¹ : ℝ) • (Q i j + Q j i)) : Poly A 4) := by
      have hh : ∑ i, ∑ j, single (Pi.single i 1 + Pi.single j 1) (Q j i)
          = ∑ i, ∑ j, (single (Pi.single i 1 + Pi.single j 1) (Q i j) : Poly A 4) := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [add_comm]
      simp only [← smul_single, single_add, smul_add, sum_add_distrib, ← smul_sum, hh]
      module
    rw [hsym, hcT 2 le_rfl, multilinearPoly, ← (finTwoArrowEquiv (Fin 4)).symm.sum_comp,
      Fintype.sum_prod_type, ← sum_sub_distrib]
    refine sum_mem fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_mem fun j _ => ?_
    rw [hexp2]
    simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [← single_sub]
    refine single_mem_coeffsIn ?_
    have hv : (fun k : Fin 2 => (Pi.single (![i, j] k) (1 : ℝ) : Fin 4 → ℝ))
        = ![Pi.single i 1, Pi.single j 1] := by
      funext k
      fin_cases k <;> rfl
    rw [hv]
    simpa using h.iteratedFDeriv_zerothCoeff_mem hγ i j

end CliffordFour
