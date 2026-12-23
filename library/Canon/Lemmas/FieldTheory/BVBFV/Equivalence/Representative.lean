/-
Exact changes of representatives.
-/
import Canon.Lemmas.FieldTheory.BVBFV.BoundarySquare
import Canon.Lemmas.FieldTheory.BVBFV.ClosureDerivation
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.ExactChange

/-!
# Changes of representatives

Let `S` solve the master equation and let its derivative along a residual vector `x` be a closed
functional `K` of the boundary fields.  For a linear functional `A` of the boundary fields the
change of `S` by `± ħ² A K ± iħ b (x, ·) DA` moves the representative paired with `x` by an exact
form.  The result again solves the master equation and gives a cohomologous state.

## Main results

* `BVBFV.master_exp_mul`
* `BVBFV.IsSolution.add_representativeChange`
* `BVBFV.IsSolution.areCohomologous_representativeChange`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u w

noncomputable section

namespace BVBFV

section series

variable {V : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {B : GradedSpace.{u}} {R : Type w} [CommRing R] [Algebra ℝ R]
  {L : GradedMap ((GradedSpace.ofDegrees V).prod B) ((GradedSpace.ofDegrees V).prod B) (-1)}
  {c₁ c₂ : R}

/-- If the products by `U` keep a class of solutions, the exponential of `U` times a member is a
solution. -/
theorem master_exp_mul (hb : IsOddSymplectic b)
    {S : (List ((GradedSpace.ofDegrees V).prod B).Point → R) → Prop}
    {U G : List ((GradedSpace.ofDegrees V).prod B).Point → R} (hU : U [] = 0) (hG : S G)
    (hsol : ∀ X, S X → c₁ • laplacian b X + c₂ • derivation L X = 0)
    (hstep : ∀ X, S X → S (mul U X)) :
    c₁ • laplacian b (mul (exp U) G) + c₂ • derivation L (mul (exp U) G) = 0 := by
  have hS : ∀ m, S (mul (pow U m) G) := fun m => by
    induction m with
    | zero => rwa [show pow U 0 = one from rfl, one_mul']
    | succ m ih =>
      rw [show pow U (m + 1) = mul U (pow U m) from rfl, mul_assoc']
      exact hstep _ ih
  funext l
  rw [master_congr (f' := ∑ m ∈ Finset.range (l.length + 3),
    algebraMap ℝ R (m.factorial : ℝ)⁻¹ • mul (pow U m) G) l fun k hk => by
      rw [exp_mul_apply hU G k (show k.length < l.length + 3 by omega), Finset.sum_apply]
      simp [Algebra.smul_def]]
  show masterHom hb L c₁ c₂ _ l = _
  rw [map_sum, Finset.sum_eq_zero fun m _ => by
    rw [map_smul, show masterHom hb L c₁ c₂ (mul (pow U m) G) = 0 from hsol _ (hS m), smul_zero]]

end series

variable {n : ℕ} {P : PolarisedManifold n} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)] {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {ħ : ℝ} {g : ℤ} {x : V g}
  {S A : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}

/-- The change of the action `S` that moves the representative paired with `x` by the derivative
of `A`. -/
def representativeChange (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (ħ : ℝ) {g : ℤ} (x : V g)
    (A S : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) :
    List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ :=
  ((ħ : ℂ) ^ 2 * koszulSign ℂ g g) • mul A (insertion (leftPoint (boundaryFields P) x) S) +
    (boundaryCoeff n ħ * koszulSign ℂ 1 (-1 - g)) •
      mul (pairingFunctional b (boundaryFields P) x) (derivation (boundaryDerivative P) A)

variable (hb : IsOddSymplectic b) (h : IsSolution b ħ S)
  (hA : A ∈ formalFunctionals _ ℂ) (hA1 : ∀ l, l.length ≠ 1 → A l = 0) (hAg : HasDegree g A)
  (hA0 : ∀ (k : ℤ) (v : V k), insertion (leftPoint (boundaryFields P) v) A = 0)
  (hAk : HasKernels A) (hDAk : HasKernels (derivation (boundaryDerivative P) A))
  (hK0 : ∀ (k : ℤ) (v : V k), insertion (leftPoint (boundaryFields P) v)
    (insertion (leftPoint (boundaryFields P) x) S) = 0)
  (hKd : derivation (boundaryDerivative P) (insertion (leftPoint (boundaryFields P) x) S) = 0)

include hb h hA hA1 hAg hA0 hK0 hKd in
/-- The series of the change of a representative. -/
theorem master_representativeChange :
    quantumOperator b ħ (mul (mul (pairingFunctional b (boundaryFields P) x) A)
        (expSeries (representativeChange b ħ x A S) (exp S))) =
        mul (exp (representativeChange b ħ x A S)) (exp S) - exp S ∧
      quantumOperator b ħ (mul (exp (representativeChange b ħ x A S)) (exp S)) = 0 := by
  set L := boundaryDerivative (V := V) P
  set K := insertion (leftPoint (boundaryFields P) x) S
  set U := representativeChange b ħ x A S
  have hK1 : ∀ l, l.length ≠ 1 → K l = 0 := fun l hl => h.length _ (by simpa using hl)
  have hU0 : U [] = 0 := by
    simp [U, representativeChange, hA1 [] (by simp)]
  have hKg : ∀ a, twist a K = koszulSign ℂ a g • K := fun a => by
    rw [twist_insertion_of_twist (m := 0) (fun e => by
      rw [h.twist_eq, koszulSign_zero_right, one_smul]), add_zero]
    rfl
  have hdA' : ∀ a, twist a (derivation L A) = koszulSign ℂ a (g - 1) • derivation L A := fun a => by
    rw [twist_of_hasDegree (hasDegree_derivation L hAg), show g - -1 = g - 1 + 2 by ring,
      koszulSign_add_right, koszulSign_of_even a even_two, mul_one]
  have h0d : ∀ (k : ℤ) (v : V k),
      insertion (leftPoint (boundaryFields P) v) (derivation L A) = 0 := fun k v =>
        funext fun m => by
    show derivation L A (leftPoint (boundaryFields P) v :: m) = 0
    rw [derivation_cons, show L.apply (leftPoint (boundaryFields P) v) = [] from rfl, hA0,
      ← zero_smul ℂ (0 : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ),
      derivation_smul]
    simp
  have hdd : derivation L (derivation L A) = 0 := derivation_boundaryDerivative_derivation P hA
  set C : (List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) → Prop := fun X =>
    (ħ : ℂ) ^ 2 • laplacian b X + boundaryCoeff n ħ • derivation L X = 0 ∧
      (∀ k, IsLinearMap ℝ fun v : V k => insertion (leftPoint (boundaryFields P) v) X) ∧
      insertion (leftPoint (boundaryFields P) x) X = mul K X
  have hG : C (exp S) := ⟨(quantumOperator_eq (exp_mem h.mem)).symm.trans h.master,
    isLinearMap_insertion (exp_mem h.mem), funext fun l => exp_cons h.twist_eq _ l⟩
  have hstep : ∀ X, C X →
      (ħ : ℂ) ^ 2 • laplacian b (mul (mul (pairingFunctional b (boundaryFields P) x) A) X) +
        boundaryCoeff n ħ •
          derivation L (mul (mul (pairingFunctional b (boundaryFields P) x) A) X) = mul U X ∧
      C (mul U X) := fun X hX =>
    master_step_residual hb (fun y z hz => boundaryDerivative_apply_mem hz) x
      (twist_of_hasDegree hAg) hA0 hdA' h0d hdd hKg hK0 hKd hX.1 hX.2.1 hX.2.2
  have hU : U ∈ formalFunctionals _ ℂ :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (mul_mem hA (insertion_mem h.mem _)))
      (Submodule.smul_mem _ _ (mul_mem (pairingFunctional_mem x) (derivation_mem _ hA)))
  rw [quantumOperator_eq (mul_mem (mul_mem (pairingFunctional_mem x) hA)
    (expSeries_mem hU (exp_mem h.mem))), quantumOperator_eq (mul_mem (exp_mem hU) (exp_mem h.mem))]
  exact ⟨exists_master_eq_exp_mul_sub hb (P := C) hU0 hG hstep,
    master_exp_mul hb (S := C) hU0 hG (fun X hX => hX.1) fun X hX => (hstep X hX).2⟩

include hb h hA hA1 hAg hAk hDAk in
/-- The change of a representative is quadratic, of degree zero and with smooth kernels. -/
theorem representativeChange_props :
    representativeChange b ħ x A S ∈ formalFunctionals _ ℂ ∧
      (∀ l, l.length ≠ 2 → representativeChange b ħ x A S l = 0) ∧
      HasDegree 0 (representativeChange b ħ x A S) ∧
      HasKernels (representativeChange b ħ x A S) := by
  have hZ1 : ∀ l, l.length ≠ 1 →
      pairingFunctional (R := ℂ) b (boundaryFields P) x l = 0 := fun l hl => by
    rcases l with _ | ⟨⟨i | i, v⟩, _ | ⟨z, l⟩⟩ <;> try rfl
    simp at hl
  have hKd' : HasDegree (-g) (insertion (leftPoint (boundaryFields P) x) S) := fun l hl =>
    h.degree _ (by
      rw [listDegree_cons]
      show g + _ ≠ 0
      omega)
  refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ (mul_mem hA (insertion_mem h.mem _)))
      (Submodule.smul_mem _ _ (mul_mem (pairingFunctional_mem x) (derivation_mem _ hA))),
    fun l hl => ?_, ?_,
    ((hAk.mul (h.kernels.insertion (⟨⟨g⟩, x⟩ : (GradedSpace.ofDegrees V).Point))).smul _).add
      (((hasKernels_pairingFunctional x).mul hDAk).smul _)⟩
  · show _ * mul A _ l + _ * mul _ _ l = 0
    rw [mul_eq_zero_of_length (g := insertion (leftPoint (boundaryFields P) x) S) (j := 1) hA1
      (fun m hm => h.length _ (by simpa using hm)) l hl,
      mul_eq_zero_of_length hZ1 (derivation_eq_zero_of_length _ hA1) l hl, mul_zero, mul_zero,
      add_zero]
  · refine HasDegree.add (HasDegree.smul ?_ _) (HasDegree.smul ?_ _)
    · simpa using hAg.mul hKd'
    · rw [show (0 : ℤ) = -1 - g + (g - -1) by ring]
      exact (hasDegree_pairingFunctional hb x).mul (hasDegree_derivation (boundaryDerivative P) hAg)

include hb h hA hA1 hAg hA0 hAk hDAk hK0 hKd in
/-- **The changed action solves the master equation.** -/
theorem IsSolution.add_representativeChange :
    IsSolution b ħ (S + representativeChange b ħ x A S) := by
  obtain ⟨hm, hl, hd, hk⟩ := representativeChange_props (ħ := ħ) hb h hA hA1 hAg hAk hDAk
  refine ⟨Submodule.add_mem _ h.mem hm,
    fun l h2 => by rw [Pi.add_apply, h.length l h2, hl l h2, add_zero],
    h.degree.add hd, h.kernels.add hk, ?_⟩
  rw [add_comm S, exp_add (fun a => by
    rw [twist_of_hasDegree hd, koszulSign_zero_right, one_smul]) h.twist_eq]
  exact (master_representativeChange hb h hA hA1 hAg hA0 hK0 hKd).2

include hb h hA hA1 hAg hA0 hAk hDAk hK0 hKd in
/-- **An exact change of a representative gives a cohomologous state.** -/
theorem IsSolution.areCohomologous_representativeChange {T : GradedBasis V → ℂ}
    (hT : IsHalfDensity T) :
    AreCohomologous b ħ (fun e => T e • exp S)
      (fun e => T e • exp (S + representativeChange b ħ x A S)) := by
  obtain ⟨hm, hl, hd, hk⟩ := representativeChange_props (ħ := ħ) hb h hA hA1 hAg hAk hDAk
  refine ⟨fun e => T e • mul (mul (pairingFunctional b (boundaryFields P) x) A)
      (expSeries (representativeChange b ħ x A S) (exp S)),
    fun e e' => ?_, fun e => ⟨?_, fun l hl' => ?_⟩, fun e => ?_⟩
  · show T e' • _ = _ • T e • _
    rw [hT e e', smul_assoc]
  · exact IsRegular.smul ((isRegular_iff _).2 ⟨mul_mem (mul_mem (pairingFunctional_mem x) hA)
      (expSeries_mem hm (exp_mem h.mem)),
      ((hasKernels_pairingFunctional x).mul hAk).mul (hk.expSeries h.kernels.exp)⟩) _
  · have hdeg := ((hasDegree_pairingFunctional hb x).mul hAg).mul
      (hasDegree_expSeries hd h.degree.exp)
    show T e * _ = 0
    rw [hdeg l (by omega), mul_zero]
  · show T e • exp (S + _) - T e • exp S = _
    rw [quantumOperator_smul hb, (master_representativeChange hb h hA hA1 hAg hA0 hK0 hKd).1,
      add_comm S, exp_add (fun a => by
        rw [twist_of_hasDegree hd, koszulSign_zero_right, one_smul]) h.twist_eq, smul_sub]

end BVBFV
