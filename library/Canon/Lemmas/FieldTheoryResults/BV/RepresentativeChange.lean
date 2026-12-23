/-
The path of gauge data between two gauge fixings.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Variation.GraphWeight
import Canon.Lemmas.FieldTheoryResults.BV.PropagatorDifference

/-!
# The path between two gauge fixings

The representatives are moved linearly by the derivatives of their primitives and the propagator
quadratically.  Along the path the derivative of the propagator is the kernel of the representatives
of that time, and its velocity is the sum of the products of the primitives with these
representatives and of a derivative.

## Main definitions

* `FieldTheoryResults.BV.GaugeChange.path`: the path.

## Main results

* `FieldTheoryResults.BV.GaugeChange.isSmooth_path`: its forms are smooth.
* `FieldTheoryResults.BV.GaugeChange.path_at_zero`, `FieldTheoryResults.BV.GaugeChange.eta_path_one`: its ends.
* `FieldTheoryResults.BV.GaugeChange.extDeriv_eta_path`: the kernel at each time.
* `FieldTheoryResults.BV.GaugeChange.velocity_path`: the velocity at each time.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology Polynomial

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BV

open BVBFV

section Linear

variable {n : ℕ} {P : PolarisedManifold n} {r : Fin (n + 2) → ℕ}

/-- The kernel is homogeneous in the first family. -/
theorem crossForm_smul_left (t : ℝ) (α : ∀ p : Fin (n + 2), Fin (r p) → P.closedA p)
    (β : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p)) :
    crossForm (t • α) β = t • crossForm α β := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp [crossForm, externalWedge_smul_left, castForm_apply, Finset.mul_sum, mul_left_comm]

/-- The kernel is homogeneous in the second family. -/
theorem crossForm_smul_right (t : ℝ) (α : ∀ p : Fin (n + 2), Fin (r p) → P.closedA p)
    (β : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p)) :
    crossForm α (t • β) = t • crossForm α β := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp [crossForm, externalWedge_smul_right, castForm_apply, Finset.mul_sum, mul_left_comm]

/-- The kernel of two moved families. -/
theorem crossForm_moved (t : ℝ) (α α' : ∀ p : Fin (n + 2), Fin (r p) → P.closedA p)
    (β β' : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p)) (z : P.M × P.M) :
    crossForm (α + t • α') (β + t • β') z = crossForm α β z +
      t • (crossForm α' β z + crossForm α β' z) + t ^ 2 • crossForm α' β' z := by
  simp only [crossForm_add_add, crossForm_smul_left, crossForm_smul_right, Pi.smul_apply, smul_add,
    smul_smul, pow_two]
  abel

/-- The first sum on a moved family. -/
theorem firstPrimitive_add_smul (a : ∀ p : Fin (n + 1), Fin (r p.succ) → formsA P p)
    (B β : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p)) (t : ℝ) :
    firstPrimitive a (B + t • β) = firstPrimitive a B + t • firstPrimitive a β := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp [firstPrimitive, externalWedge_add_right, externalWedge_smul_right, castForm_apply,
    Finset.sum_add_distrib, Finset.mul_sum, mul_add, mul_left_comm]

/-- The second sum on a moved family. -/
theorem secondPrimitive_add_smul (A α : ∀ p : Fin (n + 2), Fin (r p) → P.closedA p)
    (b : ∀ p : Fin (n + 1), Fin (r p.castSucc) → formsB P (n - p)) (t : ℝ) :
    secondPrimitive (A + t • α) b = secondPrimitive A b + t • secondPrimitive α b := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp [secondPrimitive, externalWedge_add_left, externalWedge_smul_left, castForm_apply,
    Finset.sum_add_distrib, Finset.mul_sum, mul_add, mul_left_comm]

/-- A sum of three terms of which the last vanishes. -/
theorem cons_three {ι X : Type*} {W : ι → X → Type*} [∀ r x, AddCommGroup (W r x)]
    [∀ r x, Module ℝ (W r x)] (a b : ∀ r x, W r x) (t u : ℝ) (r : ι) (x : X) :
    ![a, b, fun _ => 0] (0 : Fin 3) r x + t • ![a, b, fun _ => 0] (1 : Fin 3) r x +
      u • ![a, b, fun _ => 0] (2 : Fin 3) r x = a r x + t • b r x := by
  show a r x + t • b r x + u • (0 : W r x) = a r x + t • b r x
  rw [smul_zero, add_zero]

end Linear

namespace GaugeChange

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {gf gf' : GaugeFixing P}
  {c : ResidualBases gf} (D : GaugeChange c gf')

/-- The representatives of the first bases. -/
abbrev basesA (c : ResidualBases gf) : ∀ p : Fin (m + 1 + 2), Fin (c.rank p) → P.closedA p :=
  fun p i => gf.repA _ (c.basisA p i)

/-- The representatives of the dual bases. -/
abbrev basesB (c : ResidualBases gf) :
    ∀ p : Fin (m + 1 + 2), Fin (c.rank p) → P.closedB (m + 1 + 1 - p) :=
  fun p i => gf.repB _ (c.basisB p i)

/-- The velocity of the propagator at the start. -/
def etaLinear : P.PairForm (m + 1) :=
  firstPrimitive D.a (basesB c) + secondPrimitive (basesA c) D.b +
    Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) D.lam

/-- **The path.** -/
def path : GaugeFormPath c.gaugeData where
  order := 3
  coeff := ![1, X, X ^ 2]
  eta := ![gf.propagator, D.etaLinear, firstPrimitive D.a (changeB c gf')]
  chi := ![fun r => (basesA c r.1 r.2).1.1, fun r => (changeA c gf' r.1 r.2).1.1, fun _ => 0]
  chiDual := ![fun r => (basesB c r.1 r.2).1.1, fun r => (changeB c gf' r.1 r.2).1.1, fun _ => 0]

theorem isAdmissible_etaLinear : IsAdmissible P univ D.etaLinear :=
  (((isRegular_of_mem_pairForms (firstPrimitive_mem _ _)).add
    (isRegular_of_mem_pairForms (secondPrimitive_mem _ _))).isAdmissible).add
    (D.admissible.extDeriv isOpen_univ)

/-- A sum over the terms of the path. -/
theorem sum_path {W : Type*} [AddCommMonoid W] (f : Fin D.path.order → W) :
    ∑ i, f i = f (0 : Fin 3) + f (1 : Fin 3) + f (2 : Fin 3) :=
  Fin.sum_univ_three f

/-- The forms of the path are smooth. -/
theorem isSmooth_path : D.path.IsSmooth := by
  refine ⟨fun (i : Fin 3) => ?_, fun (i : Fin 3) r => ?_, fun (i : Fin 3) r => ?_⟩
  · match i with
    | 0 => exact gf.isPropagator.1
    | 1 => exact isSmoothOnTwoPointsIn_univ_iff.1 D.isAdmissible_etaLinear.smooth
    | 2 =>
      exact (isSmoothOnTwoPoints_of_isSmoothForm
        (isSmoothForm_of_mem_pairForms (firstPrimitive_mem _ _)))
  · match i with
    | 0 => exact (basesA c r.1 r.2).1.2.1
    | 1 => exact (changeA c gf' r.1 r.2).1.2.1
    | 2 => exact isSmoothForm_zero
  · match i with
    | 0 => exact (basesB c r.1 r.2).1.2.1
    | 1 => exact (changeB c gf' r.1 r.2).1.2.1
    | 2 => exact isSmoothForm_zero

/-- The propagator at a time. -/
theorem eta_path (t : ℝ) : (D.path.at' t).eta =
    gf.propagator + t • D.etaLinear + t ^ 2 • firstPrimitive D.a (changeB c gf') := by
  funext x
  simp only [sum_path]
  simp only [path, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, eval_one, eval_pow, eval_X, Pi.add_apply, Pi.smul_apply]
  rw [one_smul]

/-- The representatives at a time. -/
theorem chi_path (t : ℝ) (r : c.gaugeData.Res) :
    (D.path.at' t).chi r = ((basesA c + t • changeA c gf') r.1 r.2).1.1 := by
  funext x
  simp only [sum_path]
  simp only [path, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, eval_one, eval_pow, eval_X, Pi.add_apply, Pi.smul_apply]
  rw [one_smul]
  exact cons_three (fun r => (basesA c r.1 r.2).1.1) (fun r => (changeA c gf' r.1 r.2).1.1) t _ r x

/-- The dual representatives at a time. -/
theorem chiDual_path (t : ℝ) (r : c.gaugeData.Res) :
    (D.path.at' t).chiDual r = ((basesB c + t • changeB c gf') r.1 r.2).1.1 := by
  funext x
  simp only [sum_path]
  simp only [path, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, eval_one, eval_pow, eval_X, Pi.add_apply, Pi.smul_apply]
  rw [one_smul]
  exact cons_three (fun r => (basesB c r.1 r.2).1.1) (fun r => (changeB c gf' r.1 r.2).1.1) t _ r x

/-- The path starts at the data of the first gauge fixing. -/
theorem path_at_zero : D.path.at' 0 = c.gaugeData := by
  have he : (D.path.at' 0).eta = c.gaugeData.eta := by
    rw [eta_path, zero_smul, zero_pow two_ne_zero, zero_smul, add_zero, add_zero]; rfl
  have hχ : (D.path.at' 0).chi = c.gaugeData.chi := funext fun r => by
    rw [chi_path, zero_smul, add_zero]; rfl
  have hψ : (D.path.at' 0).chiDual = c.gaugeData.chiDual :=
    funext fun r => (D.chiDual_path 0 r).trans
      (congrArg
      (fun f : ∀ p : Fin (m + 1 + 2), Fin (c.rank p) → P.closedB (m + 1 + 1 - p) =>
        (f r.1 r.2).1.1)
      ((congrArg (basesB c + ·) (zero_smul ℝ (changeB c gf'))).trans (add_zero _)))
  exact congr (congr (congrArg c.gaugeData.withForms he) hχ) hψ

/-- It ends at the propagator of the second. -/
theorem eta_path_one {z : P.M × P.M} (hne : z.1 ≠ z.2) :
    (D.path.at' 1).eta z = gf'.propagator z := by
  rw [eta_path, ← sub_add_cancel (gf'.propagator z) (gf.propagator z), D.propagator_sub z hne]
  simp only [etaLinear, Pi.add_apply, one_smul, one_pow]
  abel

/-- **The kernel along the path.** -/
theorem extDeriv_eta_path (t : ℝ) {z : P.M × P.M} (hne : z.1 ≠ z.2) :
    Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (D.path.at' t).eta z =
      crossForm (basesA c + t • changeA c gf') (basesB c + t • changeB c gf') z := by
  have hz : z ∈ (univ : Set (P.M × P.M)) ∩ {z | z.1 ≠ z.2} := ⟨mem_univ z, hne⟩
  have hη := (isAdmissible_of_isPropagator gf.isPropagator).smooth.1
  have hQ := (isRegular_of_mem_pairForms (firstPrimitive_mem D.a (changeB c gf'))).smooth
  have hL := D.isAdmissible_etaLinear.smooth.1
  have h₁ := (isRegular_of_mem_pairForms (firstPrimitive_mem D.a (basesB c))).smooth
  have h₂ := (isRegular_of_mem_pairForms (secondPrimitive_mem (basesA c) D.b)).smooth
  have hd := D.admissible.smooth.1
  have hU : IsOpen ((univ : Set (P.M × P.M)) ∩ {z | z.1 ≠ z.2}) :=
    isOpen_inter_offDiagonal isOpen_univ
  have eQ := congrFun (extDeriv_firstPrimitive (changeB c gf') D.changeA_zero D.extDeriv_a) z
  have eL : Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) D.etaLinear z =
      crossForm (changeA c gf') (basesB c) z + crossForm (basesA c) (changeB c gf') z :=
    ((((h₁.add h₂).mono inter_subset_left).extDeriv_add (hd.extDeriv hU) hz).trans
      (congrArg₂ (· + ·) ((h₁.extDeriv_add h₂ (mem_univ z)).trans
        (congrArg₂ (· + ·)
          (congrFun (extDeriv_firstPrimitive (basesB c) D.changeA_zero D.extDeriv_a) z)
          (congrFun (extDeriv_secondPrimitive (basesA c) D.changeB_last D.extDeriv_b) z)))
        (extDeriv_extDeriv_apply hU hd hz))).trans (add_zero _)
  have e₁ := (hη.add (hL.smul t)).extDeriv_add ((hQ.smul (t ^ 2)).mono inter_subset_left) hz
  have e₂ := hη.extDeriv_add (hL.smul t) hz
  rw [eta_path]
  refine (e₁.trans (congrArg₂ (· + ·) (e₂.trans (congrArg₂ (· + ·)
    (extDeriv_propagator c gf hne)
    ((congrFun (Manifold.extDeriv_smul t D.etaLinear) z).trans (congrArg (t • ·) eL))))
    ((congrFun (Manifold.extDeriv_smul (t ^ 2) (firstPrimitive D.a (changeB c gf'))) z).trans
      (congrArg ((t ^ 2) • ·) eQ)))).trans ?_
  exact (crossForm_moved t _ _ _ _ z).symm

/-- **The velocity along the path.** -/
theorem velocity_path (t : ℝ) {z : P.M × P.M} (hne : z.1 ≠ z.2) :
    (D.path.derivative.at' t).eta z =
      firstPrimitive D.a (basesB c + t • changeB c gf') z +
        secondPrimitive (basesA c + t • changeA c gf') D.b z +
        Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
          (D.lam - t • middlePrimitive D.a D.b) z := by
  have hz : z ∈ (univ : Set (P.M × P.M)) ∩ {z | z.1 ≠ z.2} := ⟨mem_univ z, hne⟩
  have hU := (isRegular_of_mem_pairForms (middlePrimitive_mem D.a D.b)).smooth
  have hmid := congrFun (secondPrimitive_sub_firstPrimitive (a := D.a) (b := D.b)
    D.changeA_zero D.extDeriv_a D.changeB_last D.extDeriv_b) z
  have h : (D.path.derivative.at' t).eta z =
      D.etaLinear z + (2 * t) • firstPrimitive D.a (changeB c gf') z := by
    simp only [GaugeFormPath.derivative]
    refine (D.sum_path _).trans ?_
    simp only [path, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons,
      Matrix.tail_cons, derivative_one, derivative_X, derivative_X_pow, eval_zero, eval_one,
      eval_mul, eval_C, eval_pow, eval_X, zero_smul, zero_add, one_smul]
    norm_num
  have e₁ := congrFun (firstPrimitive_add_smul D.a (basesB c) (changeB c gf') t) z
  have e₂ := congrFun (secondPrimitive_add_smul (basesA c) (changeA c gf') D.b t) z
  have e₃ := (D.admissible.smooth.1.extDeriv_sub ((hU.smul t).mono inter_subset_left) hz).trans
    (congrArg (_ - ·) ((congrFun (Manifold.extDeriv_smul t (middlePrimitive D.a D.b)) z).trans
      (congrArg (t • ·) hmid.symm)))
  refine h.trans ?_
  rw [e₁, e₂, e₃]
  simp only [etaLinear, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_sub, two_mul, add_smul]
  abel

end GaugeChange

end FieldTheoryResults.BV
