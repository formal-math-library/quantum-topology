/-
Changes of an action by closed boundary terms which change the state by exact terms.
-/
import Canon.FieldTheory.BVBFV.AbelianBFState
import Canon.Lemmas.FieldTheory.BVBFV.BoundaryDerivative
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Degree
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Linear
import Canon.Lemmas.FieldTheory.BVBFV.LinearFunctions
import Canon.Lemmas.FieldTheory.BVBFV.State.Distributional

/-!
# Exact changes

An action `S₀` solves the master equation.  A closed quadratic term `U` of the boundary fields is an
exact change of `S₀` if adding it, after any other such term, changes `exp S₀` by an exact term.
Derivatives of boundary terms are exact changes, and so are products of a closed linear functional
with the derivative of `S₀` along a residual vector.

## Main definitions

* `BVBFV.AreCohomologous b ħ Ψ Ψ'`: the difference of two states is exact, with smooth kernels.

## Main results

* `BVBFV.IsExactChange.add`: exact changes add.
* `BVBFV.IsExactChange.areCohomologous`: an exact change changes the state by an exact one.
* `BVBFV.IsExactChange.derivation`: exact boundary terms.
* `BVBFV.IsExactChange.mul_residual`: products with derivatives along residual vectors.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)] {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {ħ : ℝ}
  {S₀ U U' A : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}

/-- The coefficient of the derivation in the quantum operator. -/
def boundaryCoeff (n : ℕ) (ħ : ℝ) : ℂ := Complex.I * ħ * (-1) ^ (n + 1)

theorem boundaryCoeff_ne_zero (hħ : ħ ≠ 0) : boundaryCoeff n ħ ≠ 0 := by
  simp [boundaryCoeff, Complex.I_ne_zero, hħ]

/-- The quantum operator as a combination of the Laplacian and the derivation. -/
theorem quantumOperator_eq
    {f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (hf : f ∈ formalFunctionals _ ℂ) :
    quantumOperator b ħ f =
      ((ħ : ℂ) ^ 2) • laplacian b f + boundaryCoeff n ħ • derivation (boundaryDerivative P) f := by
  rw [quantumOperator, abelianBoundaryOperator_eq P ħ hf]
  funext l
  simp [boundaryCoeff, Complex.real_smul]

/-- The vector field of the boundary fields only reaches boundary fields. -/
theorem boundaryDerivative_apply_mem
    {y z : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point}
    (hz : z ∈ (boundaryDerivative P).apply y) : ∃ i, z.1 = Sum.inr i := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
  rcases y with ⟨i | i | i, v⟩
  · simp [boundaryDerivative] at hc
  · obtain rfl := List.mem_singleton.1 hc
    exact ⟨_, rfl⟩
  · obtain rfl := List.mem_singleton.1 hc
    exact ⟨_, rfl⟩

/-- The functionals vanishing identically have kernels. -/
theorem hasKernels_zero :
    HasKernels (0 : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) :=
  fun _ _ i => (kernelFunctions i).zero_mem

/-- The series of a change of gauge keeps the kernels. -/
theorem HasKernels.expSeries
    {G : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (hU : HasKernels U) (hG : HasKernels G) : HasKernels (expSeries U G) := by
  intro r m i
  have h : HasKernels (∑ k ∈ Finset.range (r.length + m + 1),
      algebraMap ℝ ℂ ((k + 1).factorial : ℝ)⁻¹ • BVBFV.mul (BVBFV.pow U k) G) :=
    Finset.sum_induction _ HasKernels (fun a b => HasKernels.add) hasKernels_zero
      fun k _ => ((hU.pow k).mul hG).smul _
  convert h r m i using 1
  funext β
  simp [boundaryValue, BVBFV.expSeries, Finset.sum_apply, residualList]

/-- The linear functions of the residual fields have kernels. -/
theorem hasKernels_pairingFunctional {g : ℤ} (x : V g) :
    HasKernels (pairingFunctional (R := ℂ) b (boundaryFields P) x) := by
  intro r m i
  rcases m with _ | m
  · exact mem_kernelFunctions_zero i _
  · convert (kernelFunctions i).zero_mem using 1
    funext β
    rcases r with _ | ⟨⟨⟨h⟩, v⟩, r⟩
    · simp only [boundaryValue, residualList, List.map_nil, List.nil_append, List.ofFn_succ]
      rfl
    · simp only [boundaryValue, residualList, List.map_cons, List.cons_append, List.ofFn_succ]
      rcases r with _ | ⟨y, r⟩ <;> rfl

variable (P V) in
/-- The closed quadratic terms of the boundary fields: formal functionals of degree zero, supported
on pairs of boundary fields, with smooth kernels, killed by the boundary derivation. -/
def closedBoundaryTerms :
    Submodule ℂ (List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) where
  carrier := {f | f ∈ formalFunctionals _ ℂ ∧ (∀ l, l.length ≠ 2 → f l = 0) ∧ HasDegree 0 f ∧
    (∀ (g : ℤ) (v : V g), insertion (leftPoint (boundaryFields P) v) f = 0) ∧
    derivation (boundaryDerivative P) f = 0 ∧ HasKernels f}
  add_mem' {f g} hf hg := ⟨Submodule.add_mem _ hf.1 hg.1,
    fun l hl => by rw [Pi.add_apply, hf.2.1 l hl, hg.2.1 l hl, add_zero], hf.2.2.1.add hg.2.2.1,
    fun k v => funext fun l => by
      show f _ + g _ = 0
      rw [show f (leftPoint _ v :: l) = 0 from congrFun (hf.2.2.2.1 k v) l,
        show g (leftPoint _ v :: l) = 0 from congrFun (hg.2.2.2.1 k v) l, add_zero],
    by rw [derivation_add, hf.2.2.2.2.1, hg.2.2.2.2.1, add_zero],
    hf.2.2.2.2.2.add hg.2.2.2.2.2⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    by rw [← zero_smul ℂ (0 : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ),
      derivation_smul, zero_smul, zero_smul], hasKernels_zero⟩
  smul_mem' c f hf := ⟨Submodule.smul_mem _ c hf.1,
    fun l hl => by rw [Pi.smul_apply, hf.2.1 l hl, smul_zero], hf.2.2.1.smul c,
    fun k v => funext fun l => by
      show c • f _ = 0
      rw [show f (leftPoint _ v :: l) = 0 from congrFun (hf.2.2.2.1 k v) l, smul_zero],
    by rw [derivation_smul, hf.2.2.2.2.1, smul_zero], hf.2.2.2.2.2.smul c⟩

/-- A closed boundary term is even. -/
theorem twist_closedBoundaryTerm (hU : U ∈ closedBoundaryTerms P V) (a : ℤ) : twist a U = U := by
  rw [twist_of_hasDegree hU.2.2.1, koszulSign_zero_right, one_smul]

/-- An action which solves the master equation: quadratic, of degree zero, with smooth kernels,
and with `exp` killed by the quantum operator. -/
structure IsSolution (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (ħ : ℝ)
    (S : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) : Prop where
  /-- It is a formal functional. -/
  mem : S ∈ formalFunctionals _ ℂ
  /-- It is supported on pairs. -/
  length : ∀ l, l.length ≠ 2 → S l = 0
  /-- It has degree zero. -/
  degree : HasDegree 0 S
  /-- It has smooth kernels. -/
  kernels : HasKernels S
  /-- Its exponential solves the master equation. -/
  master : quantumOperator b ħ (exp S) = 0

/-- A solution is even. -/
theorem IsSolution.twist_eq (h : IsSolution b ħ S₀) (a : ℤ) : twist a S₀ = S₀ := by
  rw [twist_of_hasDegree h.degree, koszulSign_zero_right, one_smul]

/-- Adding a closed boundary term to a solution gives one. -/
theorem IsSolution.add (hb : IsOddSymplectic b) (h : IsSolution b ħ S₀)
    (hU : U ∈ closedBoundaryTerms P V) : IsSolution b ħ (S₀ + U) := by
  refine ⟨Submodule.add_mem _ h.mem hU.1,
    fun l hl => by rw [Pi.add_apply, h.length l hl, hU.2.1 l hl, add_zero],
    h.degree.add hU.2.2.1, h.kernels.add hU.2.2.2.2.2, ?_⟩
  have hev := twist_closedBoundaryTerm hU
  rw [add_comm S₀ U, exp_add hev h.twist_eq, quantumOperator_eq (mul_mem (exp_mem hU.1)
    (exp_mem h.mem)), master_mul_of_closed hb (m := 0) (fun a => by
      rw [twist_exp hev, koszulSign_zero_right, one_smul]) (fun g v => ?_)
      (by rw [derivation_exp _ hev, hU.2.2.2.2.1, zero_mul']),
    ← quantumOperator_eq (exp_mem h.mem), h.master, mul_zero', smul_zero]
  funext l
  show exp U (leftPoint _ v :: l) = 0
  rw [exp_cons hev, show insertion (leftPoint _ v) U = 0 from hU.2.2.2.1 g v, zero_mul']
  rfl

variable (b ħ S₀) in
/-- The closed boundary term `U` is an **exact change** of the solution `S₀`. -/
def IsExactChange (U : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) :
    Prop :=
  U ∈ closedBoundaryTerms P V ∧ ∀ U₀ ∈ closedBoundaryTerms P V,
    ∃ χ, IsRegular χ ∧ HasDegree (-1) χ ∧
      quantumOperator b ħ χ = exp (S₀ + U₀ + U) - exp (S₀ + U₀)

/-- Exact changes add. -/
theorem IsExactChange.add (hb : IsOddSymplectic b) (hU : IsExactChange b ħ S₀ U)
    (hU' : IsExactChange b ħ S₀ U') : IsExactChange b ħ S₀ (U + U') := by
  refine ⟨Submodule.add_mem _ hU.1 hU'.1, fun U₀ h₀ => ?_⟩
  obtain ⟨χ, hχr, hχd, hχ⟩ := hU.2 U₀ h₀
  obtain ⟨χ', hχr', hχd', hχ'⟩ := hU'.2 (U₀ + U) (Submodule.add_mem _ h₀ hU.1)
  refine ⟨χ + χ', (isRegular_iff _).2 ⟨Submodule.add_mem _ hχr.1 hχr'.1,
    ((isRegular_iff χ).1 hχr).2.add ((isRegular_iff χ').1 hχr').2⟩, hχd.add hχd', ?_⟩
  rw [quantumOperator_add hb, hχ, hχ', show S₀ + (U₀ + U) + U' = S₀ + U₀ + (U + U') by abel,
    show S₀ + (U₀ + U) = S₀ + U₀ + U by abel]
  abel

/-- An exact change stays one after a closed boundary term. -/
theorem IsExactChange.shift (hU : IsExactChange b ħ S₀ U) (h₀ : U' ∈ closedBoundaryTerms P V) :
    IsExactChange b ħ (S₀ + U') U :=
  ⟨hU.1, fun U₁ h₁ => by
    rw [show S₀ + U' + U₁ = S₀ + (U' + U₁) from add_assoc _ _ _]
    exact hU.2 _ (Submodule.add_mem _ h₀ h₁)⟩

/-- No change is exact. -/
theorem isExactChange_zero (hb : IsOddSymplectic b) : IsExactChange b ħ S₀ 0 := by
  refine ⟨Submodule.zero_mem _, fun U₀ _ => ⟨0, (isRegular_iff _).2 ⟨Submodule.zero_mem _,
    hasKernels_zero⟩, fun _ _ => rfl, ?_⟩⟩
  rw [add_zero, sub_self, quantumOperator_eq (Submodule.zero_mem _)]
  exact map_zero (masterHom hb _ _ _)

/-- Two half-densities `Ψ`, `Ψ'` on the residual fields, with values in functionals of the boundary
fields, are **cohomologous**: `Ψ' - Ψ = (ħ²Δ + Ω) χ` for a half-density `χ` of degree `-1` whose
values have smooth kernels. -/
def AreCohomologous (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (ħ : ℝ)
    (Ψ Ψ' : GradedBasis V → List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) :
    Prop :=
  ∃ χ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ,
    IsHalfDensity χ ∧ (∀ e, IsRegular (χ e) ∧ HasDegree (-1) (χ e)) ∧
      ∀ e, Ψ' e - Ψ e = quantumOperator b ħ (χ e)

/-- Cohomologous states are equivalent, without a change of sign. -/
theorem AreCohomologous.areEquivalent
    {Ψ Ψ' : GradedBasis V → List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (h : AreCohomologous b ħ Ψ Ψ') : AreEquivalent b ħ Ψ Ψ' := by
  obtain ⟨χ, hχ, hreg, heq⟩ := h
  exact ⟨1, Or.inl rfl, χ, ⟨hχ, fun e => (hreg e).1.isDistributional⟩, fun e => (hreg e).2,
    fun e => (congrArg (Ψ' e - ·) (one_smul ℂ (Ψ e))).trans (heq e)⟩

/-- An exact change of the action changes the state by an exact one. -/
theorem IsExactChange.areCohomologous (hb : IsOddSymplectic b)
    {U : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (hU : IsExactChange b ħ S₀ U)
    {T : GradedBasis V → ℂ} (hT : IsHalfDensity T) :
    AreCohomologous b ħ (fun e => T e • exp S₀) (fun e => T e • exp (S₀ + U)) := by
  obtain ⟨χ, hχr, hχd, hχ⟩ := hU.2 0 (Submodule.zero_mem _)
  rw [add_zero] at hχ
  refine ⟨fun e => T e • χ, fun e e' => ?_, fun e => ⟨hχr.smul _, fun l hl => ?_⟩, fun e => ?_⟩
  · show T e' • χ = _ • T e • χ
    rw [hT e e', smul_assoc]
  · show T e * χ l = 0
    rw [hχd l hl, mul_zero]
  · show T e • exp (S₀ + U) - T e • exp S₀ = _
    rw [quantumOperator_smul hb, hχ, smul_sub]

/-- **Exact boundary terms**: derivatives of odd boundary terms are exact changes. -/
theorem IsExactChange.derivation (hb : IsOddSymplectic b) (hħ : ħ ≠ 0) (h : IsSolution b ħ S₀)
    (hA : A ∈ formalFunctionals _ ℂ) (hA1 : HasDegree (-1) A)
    (hA0 : ∀ (g : ℤ) (v : V g), insertion (leftPoint (boundaryFields P) v) A = 0)
    (hAk : HasKernels A)
    (hDA : BVBFV.derivation (boundaryDerivative P) A ∈ closedBoundaryTerms P V) :
    IsExactChange b ħ S₀ (BVBFV.derivation (boundaryDerivative P) A) := by
  have hc := boundaryCoeff_ne_zero (n := n) hħ
  refine ⟨hDA, fun U₀ h₀ => ?_⟩
  set c := (boundaryCoeff n ħ)⁻¹
  set A' := c • A with hA'
  have hU : boundaryCoeff n ħ • BVBFV.derivation (boundaryDerivative P) A' =
      BVBFV.derivation (boundaryDerivative P) A := by
    rw [hA', derivation_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hS := h.add hb h₀
  have hev := twist_closedBoundaryTerm hDA
  have hU0 : BVBFV.derivation (boundaryDerivative P) A [] = 0 := derivation_nil _ _
  have hser := exists_master_eq_exp_mul_sub (P := fun X => (ħ : ℂ) ^ 2 • laplacian b X +
      boundaryCoeff n ħ • BVBFV.derivation (boundaryDerivative P) X = 0)
    (L := boundaryDerivative P) (c₁ := (ħ : ℂ) ^ 2) (c₂ := boundaryCoeff n ħ) hb
    (N := A') (U := BVBFV.derivation (boundaryDerivative P) A) (G := exp (S₀ + U₀)) hU0
    ((quantumOperator_eq (exp_mem hS.mem)).symm.trans hS.master) fun X hX => by
      have hs := master_step_boundary (c₁ := (ħ : ℂ) ^ 2) (c₂ := boundaryCoeff n ħ) hb
        (A := A') (fun a => by rw [twist_of_hasDegree (hA1.smul c), koszulSign_comm a (-1),
          koszulSign_neg_one, koszulSign_comm 1 a])
        (fun g v => funext fun l => by
          show c • A _ = 0
          rw [show A (leftPoint _ v :: l) = 0 from congrFun (hA0 g v) l, smul_zero])
        (by rw [hA', derivation_smul, derivation_smul, hDA.2.2.2.2.1, smul_zero])
        (fun a => by
          rw [hA', derivation_smul]; exact twist_of_hasDegree (hDA.2.2.1.smul c) a)
        (fun g v => funext fun l => by
          rw [hA', derivation_smul]
          show c • BVBFV.derivation _ A _ = 0
          rw [show BVBFV.derivation (boundaryDerivative P) A (leftPoint _ v :: l) = 0 from
            congrFun (hDA.2.2.2.1 g v) l, smul_zero])
        hX
      rw [hU] at hs
      exact hs
  have hmem := mul_mem (Submodule.smul_mem _ c hA) (expSeries_mem hDA.1 (exp_mem hS.mem))
  refine ⟨mul A' (expSeries (BVBFV.derivation (boundaryDerivative P) A) (exp (S₀ + U₀))), ?_, ?_,
    ?_⟩
  · exact (isRegular_iff _).2 ⟨hmem, (hAk.smul c).mul (hDA.2.2.2.2.2.expSeries hS.kernels.exp)⟩
  · simpa using (hA1.smul c).mul (hasDegree_expSeries hDA.2.2.1 hS.degree.exp)
  · rw [quantumOperator_eq hmem, hser, ← exp_add hev hS.twist_eq, add_comm]

/-- **Products with derivatives along residual vectors**: for a closed linear functional `A` of
the boundary fields, `A ∂ₓS₀` is an exact change. -/
theorem IsExactChange.mul_residual (hb : IsOddSymplectic b) (hħ : ħ ≠ 0)
    (h : IsSolution b ħ S₀) {g : ℤ} (x : V g)
    (hA : A ∈ formalFunctionals _ ℂ) (hA1 : ∀ l, l.length ≠ 1 → A l = 0) (hAg : HasDegree g A)
    (hA0 : ∀ (k : ℤ) (v : V k), insertion (leftPoint (boundaryFields P) v) A = 0)
    (hAk : HasKernels A) (hAd : BVBFV.derivation (boundaryDerivative P) A = 0)
    (hK0 : ∀ (k : ℤ) (v : V k), insertion (leftPoint (boundaryFields P) v)
      (insertion (leftPoint (boundaryFields P) x) S₀) = 0)
    (hKd : BVBFV.derivation (boundaryDerivative P)
      (insertion (leftPoint (boundaryFields P) x) S₀) = 0) :
    IsExactChange b ħ S₀ (mul A (insertion (leftPoint (boundaryFields P) x) S₀)) := by
  set K := insertion (leftPoint (boundaryFields P) x) S₀ with hK
  have hKg : HasDegree (-g) K := fun l hl => h.degree _ fun hc => hl (by
    rw [listDegree_cons] at hc
    have : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree
      (leftPoint (boundaryFields P) x).1 = g := rfl
    omega)
  have hKk : HasKernels K := h.kernels.insertion ⟨⟨g⟩, x⟩
  have hKf : K ∈ formalFunctionals _ ℂ := insertion_mem h.mem _
  have hK1 : ∀ l, l.length ≠ 1 → K l = 0 := fun l hl => h.length _ (by simpa using hl)
  have hAKd : HasDegree 0 (mul A K) := by simpa using hAg.mul hKg
  have hAK0 : ∀ (k : ℤ) (v : V k), insertion (leftPoint (boundaryFields P) v) (mul A K) = 0 :=
    fun k v => by
    funext l
    show mul A K (leftPoint (boundaryFields P) v :: l) = 0
    rw [mul_cons, hA0, zero_mul', hK0, mul_zero']
    simp
  have hAKD : BVBFV.derivation (boundaryDerivative P) (mul A K) = 0 := by
    rw [derivation_mul, hAd, zero_mul', hKd, mul_zero', add_zero]
  have hmem : mul A K ∈ closedBoundaryTerms P V :=
    ⟨mul_mem hA hKf, fun l hl => mul_eq_zero_of_length hA1 hK1 l hl, hAKd, hAK0, hAKD,
      hAk.mul hKk⟩
  refine ⟨hmem, fun U₀ h₀ => ?_⟩
  set c : ℂ := (((ħ : ℂ) ^ 2) * koszulSign ℂ g g)⁻¹ with hc
  have hkk := koszulSign_mul_self (R := ℂ) g g
  have hc0 : ((ħ : ℂ) ^ 2) * koszulSign ℂ g g ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (by exact_mod_cast hħ)) (fun h0 => by
      rw [h0, zero_mul] at hkk
      exact zero_ne_one hkk)
  set A' := c • A with hA'
  set Z := pairingFunctional (R := ℂ) b (boundaryFields P) x
  have hS := h.add hb h₀
  have hev := twist_closedBoundaryTerm hmem
  have hDA' : BVBFV.derivation (boundaryDerivative P) A' = 0 := by
    rw [hA', derivation_smul, hAd, smul_zero]
  have hA'g : HasDegree g A' := hAg.smul c
  have hA'0 : ∀ (k : ℤ) (v : V k), insertion (leftPoint (boundaryFields P) v) A' = 0 :=
    fun k v => funext fun l => by
    show c • A _ = 0
    rw [show A (leftPoint (boundaryFields P) v :: l) = 0 from congrFun (hA0 k v) l, smul_zero]
  have hxS : insertion (leftPoint (boundaryFields P) x) (S₀ + U₀) = K := funext fun l => by
    show S₀ _ + U₀ _ = S₀ _
    rw [show U₀ (leftPoint (boundaryFields P) x :: l) = 0 from congrFun (h₀.2.2.2.1 g x) l,
      add_zero]
  have hser := exists_master_eq_exp_mul_sub
    (P := fun X => (ħ : ℂ) ^ 2 • laplacian b X +
        boundaryCoeff n ħ • BVBFV.derivation (boundaryDerivative P) X = 0 ∧
      (∀ k, IsLinearMap ℝ fun v : V k => insertion (leftPoint (boundaryFields P) v) X) ∧
      insertion (leftPoint (boundaryFields P) x) X = mul K X)
    (L := boundaryDerivative P) (c₁ := (ħ : ℂ) ^ 2) (c₂ := boundaryCoeff n ħ) hb
    (N := mul Z A') (U := mul A K) (G := exp (S₀ + U₀))
    (mul_eq_zero_of_length hA1 hK1 [] (by simp))
    ⟨(quantumOperator_eq (exp_mem hS.mem)).symm.trans hS.master,
      isLinearMap_insertion (exp_mem hS.mem), funext fun l => by
      show exp (S₀ + U₀) (leftPoint (boundaryFields P) x :: l) = _
      rw [exp_cons hS.twist_eq, hxS]⟩
    fun X hX => by
      obtain ⟨hX, hlin, hxX⟩ := hX
      have hz : ∀ a : ℤ, twist a
          (0 : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) =
          koszulSign ℂ a (g - 1) • 0 := fun a => by rw [twist_apply_zero, smul_zero]
      have hs := master_step_residual (c₁ := (ħ : ℂ) ^ 2) (c₂ := boundaryCoeff n ħ) hb
        (L := boundaryDerivative P) (fun y z hz => boundaryDerivative_apply_mem hz) x
        (A := A') (K := K) (twist_of_hasDegree hA'g) hA'0
        (by rw [hDA']; exact hz)
        (fun k v => by rw [hDA']; rfl)
        (by rw [hDA', ← zero_smul ℂ
            (0 : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ),
          derivation_smul, zero_smul, zero_smul])
        (fun a => by
          rw [hK, twist_insertion_of_twist (m := 0) (fun e => by
            rw [h.twist_eq, koszulSign_zero_right, one_smul]), add_zero]
          rfl)
        (fun k v => hK0 k v) hKd hX hlin hxX
      simp only [hDA', mul_zero', smul_zero, add_zero] at hs
      have e : (((ħ : ℂ) ^ 2) * koszulSign ℂ g g) • mul A' K = mul A K := by
        rw [hA', smul_mul', smul_smul, hc, mul_inv_cancel₀ hc0, one_smul]
      rw [e] at hs
      exact hs
  have hmem' := mul_mem (mul_mem (pairingFunctional_mem (b := b) x) (Submodule.smul_mem _ c hA))
    (expSeries_mem hmem.1 (exp_mem hS.mem))
  refine ⟨mul (mul Z A') (expSeries (mul A K) (exp (S₀ + U₀))), ?_, ?_, ?_⟩
  · exact (isRegular_iff _).2 ⟨hmem', ((hasKernels_pairingFunctional x).mul (hAk.smul c)).mul
        (hmem.2.2.2.2.2.expSeries hS.kernels.exp)⟩
  · have hd := ((hasDegree_pairingFunctional hb x).mul hA'g).mul
      (hasDegree_expSeries hmem.2.2.1 hS.degree.exp)
    simpa using hd
  · rw [quantumOperator_eq hmem', hser, ← exp_add hev hS.twist_eq, add_comm]

end BVBFV
