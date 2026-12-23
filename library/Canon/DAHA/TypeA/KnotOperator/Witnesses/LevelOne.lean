/-
The space of the torus for two variables at level one with t = q.
-/
import Canon.DAHA.TypeA.EvaluationPairing.Sanity
import Canon.DAHA.TypeA.Macdonald.Sanity
import Canon.Lemmas.DAHA.TypeA.DeltaOperator
import Canon.FieldTheory.RationalFunctionValue
import Canon.Lemmas.DAHA.TypeA.Stable.Extremal
import Canon.Lemmas.DAHA.TypeA.Stable.Parameters
import Canon.Lemmas.DAHA.TypeA.Stable.Triangular
import Mathlib.Data.Finset.Image
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Two variables at level one

For a primitive cube root of unity `r`, so `q = t = r²`, the classes of `1`, `X_1 + X_2` and
`X_1 X_2` are a basis of the space of the torus: `(X_1 + X_2)² - X_1 X_2` and
`(X_1 + X_2) X_1 X_2 + 1` are in the kernel.

## Main results

* `DAHA.TypeA.LevelOne.classBasis`: the basis.
* `DAHA.TypeA.LevelOne.indexedBasis`: the basis, indexed by three given partitions.
* `DAHA.TypeA.LevelOne.levelPartition_spec`: the partitions `∅`, `(1)`, `(1, 1)` are those of
  level one and the three polynomials are their Macdonald polynomials.
-/

noncomputable section

namespace DAHA.TypeA.LevelOne

open MacdonaldSanity EvaluationPairingSanity

/-- A primitive cube root of unity, as a unit. -/
def root₃ : ℂˣ :=
  Units.mk0 _ (Complex.exp_ne_zero (2 * Real.pi * Complex.I / ((3 : ℕ) : ℂ)))

/-- Its cube is `1` and it is a root of `x² + x + 1`. -/
theorem root₃_spec : (root₃ : ℂ) ^ 3 = 1 ∧ (root₃ : ℂ) ^ 2 + root₃ + 1 = 0 ∧
    IsPrimitiveRoot (root₃ : ℂ) 3 := by
  have h : IsPrimitiveRoot (root₃ : ℂ) 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  refine ⟨h.pow_eq_one, ?_, h⟩
  have hs := h.geom_sum_eq_zero (by norm_num)
  simp [Finset.sum_range_succ] at hs
  linear_combination hs

/-- The inverse of the root is its square. -/
theorem root₃_inv : (↑root₃⁻¹ : ℂ) = (root₃ : ℂ) ^ 2 := by
  rw [Units.val_inv_eq_inv_val, inv_eq_one_div, div_eq_iff root₃.ne_zero, ← root₃_spec.1]
  ring

/-- The exchange of two variables. -/
theorem simpleSwap_two {K : Type*} [Field K] (i : Fin 1) (a b : ℤ) :
    simpleSwap i (mon ![a, b] : Laurent K 1) = mon ![b, a] := by
  obtain rfl := Subsingleton.elim i 0
  rw [simpleSwap_mon]
  congr 1
  funext j
  fin_cases j <;> simp [swapExponent]

/-- An exponent in two variables as a pair. -/
theorem exponent_eq (a : Exponent 1) : a = ![a 0, a 1] := funext fun j => by fin_cases j <;> rfl

/-- The products of `X_1 + X_2` and of `X_1 X_2` with a monomial. -/
theorem sum_mul (a b : ℤ) :
    (mon ![1, 0] + mon ![0, 1] : Laurent ℂ 1) * mon ![a, b] =
        mon ![a + 1, b] + mon ![a, b + 1] ∧
      (mon ![1, 1] : Laurent ℂ 1) * mon ![a, b] = mon ![a + 1, b + 1] := by
  refine ⟨?_, ?_⟩
  · rw [add_mul, mon_mul, mon_mul]
    congr 2 <;> (funext j; fin_cases j <;> simp [add_comm])
  · rw [mon_mul]
    congr 1
    funext j; fin_cases j <;> simp [add_comm]

/-- A symmetric subspace of symmetric polynomials that contains `1` and is stable under the
multiplications by `X_1 + X_2` and `(X_1 X_2)^(±1)` contains every symmetric polynomial. -/
theorem eq_top_of_stable (W : Submodule ℂ (Laurent ℂ 1)) (h1 : (1 : Laurent ℂ 1) ∈ W)
    (he : ∀ f ∈ W, (mon ![1, 0] + mon ![0, 1] : Laurent ℂ 1) * f ∈ W)
    (hp : ∀ f ∈ W, (mon ![1, 1] : Laurent ℂ 1) * f ∈ W)
    (hm : ∀ f ∈ W, (mon ![-1, -1] : Laurent ℂ 1) * f ∈ W)
    {f : Laurent ℂ 1} (hf : f ∈ symmetricLaurent ℂ 1) : f ∈ W := by
  have hz : ∀ c : ℤ, ∀ g ∈ W, (mon ![c, c] : Laurent ℂ 1) * g ∈ W := by
    intro c
    induction c using Int.induction_on with
    | zero =>
      intro g hg
      rwa [show (![(0 : ℤ), 0] : Exponent 1) = 0 from funext fun j => by fin_cases j <;> rfl,
        mon_zero, one_mul]
    | succ m ih =>
      intro g hg
      have := hp _ (ih g hg)
      rwa [← mul_assoc, (sum_mul (m : ℤ) m).2] at this
    | pred m ih =>
      intro g hg
      have := hm _ (ih g hg)
      rwa [← mul_assoc, mon_mul, show (![(-1 : ℤ), -1] : Exponent 1) + ![-(m : ℤ), -(m : ℤ)] =
        ![-(m : ℤ) - 1, -(m : ℤ) - 1] from
          funext fun j => by fin_cases j <;> simp <;> omega] at this
  have hd : ∀ d : ℕ, (mon ![(d : ℤ), 0] + mon ![0, (d : ℤ)] : Laurent ℂ 1) ∈ W := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      rcases d with _ | _ | d
      · rw [Nat.cast_zero, show (![(0 : ℤ), 0] : Exponent 1) = 0 from
          funext fun j => by fin_cases j <;> rfl, mon_zero]
        exact W.add_mem h1 h1
      · simpa using he _ h1
      · have e1 := he _ (ih (d + 1) (by omega))
        have e2 := hp _ (ih d (by omega))
        have h := W.sub_mem e1 e2
        rw [mul_add, mul_add, (sum_mul _ _).1, (sum_mul _ _).1, (sum_mul _ _).2,
          (sum_mul _ _).2] at h
        push_cast at h ⊢
        simp only [add_assoc, one_add_one_eq_two] at h ⊢
        convert h using 1
        module
  have hab : ∀ a b : ℤ, b ≤ a → (mon ![a, b] + mon ![b, a] : Laurent ℂ 1) ∈ W := fun a b hab => by
    obtain ⟨d, hd'⟩ := Int.le.dest hab
    have h := hz b _ (hd d)
    rwa [mul_add, mon_mul, mon_mul,
      show (![b, b] : Exponent 1) + ![(d : ℤ), 0] = ![a, b] from
        funext fun j => by fin_cases j <;> simp [← hd'],
      show (![b, b] : Exponent 1) + ![0, (d : ℤ)] = ![b, a] from
        funext fun j => by fin_cases j <;> simp [← hd']] at h
  have hall : ∀ g : Laurent ℂ 1, g + simpleSwap 0 g ∈ W := by
    intro g
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      have h := W.add_mem ha hb
      rw [map_add]
      convert h using 1
      abel
    | single a c =>
      rw [show (AddMonoidAlgebra.single a c : Laurent ℂ 1) = c • mon a by
        simp [mon, AddMonoidAlgebra.smul_single], map_smul, ← smul_add]
      refine W.smul_mem c ?_
      rw [exponent_eq a, simpleSwap_two]
      rcases le_total (a 1) (a 0) with h | h
      · exact hab _ _ h
      · rw [add_comm]; exact hab _ _ h
  have h := W.smul_mem (2⁻¹ : ℂ) (hall f)
  rwa [mem_symmetricLaurent.1 hf 0, ← two_smul ℂ f, smul_smul,
    inv_mul_cancel₀ (two_ne_zero' ℂ), one_smul] at h

/-- `X_1 + X_2` as a symmetric polynomial. -/
def boxPoly : symmetricLaurent ℂ 1 :=
  ⟨mon ![1, 0] + mon ![0, 1], mem_symmetricLaurent.2 fun i => by
    rw [map_add, simpleSwap_two, simpleSwap_two, add_comm]⟩

/-- `X_1 X_2` as a symmetric polynomial. -/
def colPoly : symmetricLaurent ℂ 1 :=
  ⟨mon ![1, 1], mem_symmetricLaurent.2 fun i => simpleSwap_two i 1 1⟩

/-- The sum of the variables in two variables. -/
theorem variableSum_two : variableSum ℂ 1 = mon ![1, 0] + mon ![0, 1] := by
  rw [variableSum, Fin.sum_univ_two, show eps (0 : Fin 2) = ![1, 0] from
    funext fun j => by fin_cases j <;> simp [eps], show eps (1 : Fin 2) = ![0, 1] from
    funext fun j => by fin_cases j <;> simp [eps]]

/-- The operator `f(Y⁻¹)`. -/
def yOperator : Laurent ℂ 1 →ₐ[ℂ] Module.End ℂ (Laurent ℂ 1) :=
  (scaledRep 1 (root₃ ^ 2) 1 root₃).comp (yLaurent.comp invertVars.toAlgHom)

/-- The pairing is `f(Y⁻¹) g` at `t^(-ρ)`. -/
theorem pairing_eq (f g : Laurent ℂ 1) :
    evaluationPairing 1 root₃ root₃ f g = evalRho root₃ (yOperator f g) := by
  rw [evaluationPairing_eq, evaluation_mul_ofLaurent]
  rfl

/-- The pairing is symmetric here. -/
theorem pairing_comm (f g : Laurent ℂ 1) :
    evaluationPairing 1 root₃ root₃ f g = evaluationPairing 1 root₃ root₃ g f :=
  evaluationPairing_comm f g

/-- A symmetric function of the `Y` keeps symmetric polynomials symmetric. -/
theorem yOperator_symmetric {f g : Laurent ℂ 1} (hf : f ∈ symmetricLaurent ℂ 1)
    (hg : g ∈ symmetricLaurent ℂ 1) : yOperator f g ∈ symmetricLaurent ℂ 1 := by
  rw [mem_symmetricLaurent] at hf hg ⊢
  exact fun i => simpleSwap_polynomialRep_yLaurent (simpleSwap_invertVars hf) hg i

/-- The kernel is stable under multiplication by symmetric polynomials. -/
theorem kernel_mul {R : symmetricLaurent ℂ 1}
    (hR : R ∈ evaluationKernel 1 root₃ root₃) (h : symmetricLaurent ℂ 1) :
    h * R ∈ evaluationKernel 1 root₃ root₃ := by
  rw [mem_evaluationKernel]
  intro f
  suffices h0 : evaluationPairing 1 root₃ root₃ ((h : Laurent ℂ 1) * R) f = 0 from
    ⟨h0, (pairing_comm _ _).trans h0⟩
  rw [pairing_eq, mul_comm, map_mul, Module.End.mul_apply, ← pairing_eq]
  exact ((mem_evaluationKernel R).1 hR ⟨_, yOperator_symmetric h.2 f.2⟩).1

/-- An eigenvector of the operators of `X_1 + X_2` and `X_1 X_2` with value `0` is in the
kernel. -/
theorem mem_kernel_of_eigen {R : symmetricLaurent ℂ 1} {a b : ℂ} (hb : b ≠ 0)
    (ha : yOperator (mon ![1, 0] + mon ![0, 1]) R = a • (R : Laurent ℂ 1))
    (hc : yOperator (mon ![1, 1]) R = b • (R : Laurent ℂ 1))
    (h0 : evalRho root₃ (R : Laurent ℂ 1) = 0) : R ∈ evaluationKernel 1 root₃ root₃ := by
  let W : Submodule ℂ (Laurent ℂ 1) :=
    (ℂ ∙ (R : Laurent ℂ 1)).comap
      (LinearMap.applyₗ (R : Laurent ℂ 1) ∘ₗ yOperator.toLinearMap)
  have hstep : ∀ (e : Laurent ℂ 1) (c : ℂ), yOperator e R = c • (R : Laurent ℂ 1) →
      ∀ f ∈ W, e * f ∈ W := fun e c he f hf => by
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hf
    refine Submodule.mem_span_singleton.2 ⟨d * c, ?_⟩
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply] at hd ⊢
    rw [map_mul, Module.End.mul_apply, ← hd, map_smul, he, smul_smul]
  have hc' : yOperator (mon ![-1, -1]) R = b⁻¹ • (R : Laurent ℂ 1) := by
    have h := congrArg (yOperator (mon ![-1, -1])) hc
    rw [← Module.End.mul_apply, ← map_mul, mon_mul,
      show (![(-1 : ℤ), -1] : Exponent 1) + ![1, 1] = 0 from
        funext fun j => by fin_cases j <;> simp, mon_zero, map_one, Module.End.one_apply,
      map_smul] at h
    conv_rhs => rw [h, smul_smul, inv_mul_cancel₀ hb, one_smul]
  rw [mem_evaluationKernel]
  intro f
  have hmem : (f : Laurent ℂ 1) ∈ W := eq_top_of_stable W
    (by simp [W])
    (hstep _ a ha) (hstep _ b hc) (hstep _ _ hc') f.2
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hmem
  have h2 : evaluationPairing 1 root₃ root₃ (f : Laurent ℂ 1) R = 0 := by
    rw [pairing_eq]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.applyₗ_apply_apply] at hd
    rw [← hd, map_smul, h0, smul_zero]
  exact ⟨(pairing_comm _ _).trans h2, h2⟩

/-- The operator of `X_1 + X_2` is `t^(-1/2)` times Macdonald's. -/
theorem yOperator_sum (f : Laurent ℂ 1) :
    yOperator (mon ![1, 0] + mon ![0, 1]) f =
      (↑root₃⁻¹ : ℂ) • macdonaldOperator 1 (root₃ ^ 2) root₃ f := by
  rw [macdonaldOperator_eq_yLaurent, LinearMap.smul_apply, smul_smul, ← Units.val_mul, pow_one,
    inv_mul_cancel, Units.val_one, one_smul, variableSum_two]
  rfl

section Column

variable {K : Type*} [Field K] (q v : Kˣ)

/-- A unit operator that multiplies a product, on its inverse. -/
theorem unit_inv_mul {W : (Module.End K (Laurent K 1))ˣ} {P : Laurent K 1} {a b : K}
    (hab : a * b = 1) (h : ∀ g, W.val (P * g) = a • (P * W.val g)) (g : Laurent K 1) :
    (W⁻¹).val (P * g) = b • (P * (W⁻¹).val g) := by
  have hi := congrArg (W⁻¹).val (h ((W⁻¹).val g))
  rw [← Module.End.mul_apply W.val, Units.mul_inv, Module.End.one_apply, ← Module.End.mul_apply,
    Units.inv_mul, Module.End.one_apply, map_smul] at hi
  rw [hi, smul_smul, mul_comm b, hab, one_smul]

/-- The operators `Y⁻¹` multiply `X_1 X_2` by `q`. -/
theorem yInv_col_mul {i : ℕ} (hi : i ≤ 1) (g : Laurent K 1) :
    scaledRep 1 q 1 v
        (((y i)⁻¹ : (ScaledAlgebra 1 q 1 v)ˣ) : ScaledAlgebra 1 q 1 v)
        (mon ![1, 1] * g) =
      (q : K) • (mon ![1, 1] * scaledRep 1 q 1 v
        (((y i)⁻¹ : (ScaledAlgebra 1 q 1 v)ˣ) : ScaledAlgebra 1 q 1 v) g) := by
  have hcol : ∀ j : Fin 1, simpleSwap j (mon ![1, 1] : Laurent K 1) = mon ![1, 1] :=
    fun j => simpleSwap_two j 1 1
  obtain ⟨T, hT⟩ : ∃ T, T = heckeUnit (K := K) (n := 1) v 0 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = shiftUnit (K := K) (n := 1) q 1 := ⟨_, rfl⟩
  have hq : (q : K) * (↑q⁻¹ : K) = 1 := Units.mul_inv q
  have t1 : ∀ g, T.val ((mon ![1, 1] : Laurent K 1) * g) = (1 : K) • (mon ![1, 1] * T.val g) :=
    fun g => by
      rw [hT, heckeUnit_apply _ Nat.one_pos, heckeUnit_apply _ Nat.one_pos, one_smul]
      exact demazureLusztig_mul _ _ (hcol _) g
  have p1 : ∀ g, P.val ((mon ![1, 1] : Laurent K 1) * g) =
      (↑q⁻¹ : K) • (mon ![1, 1] * P.val g) := fun g => by
    rw [hP, shiftUnit_apply, shiftUnit_apply, map_mul, shift_mon,
      show rotate 1 ![(1 : ℤ), 1] = ![1, 1] from funext fun j => by fin_cases j <;> rfl,
      smul_mul_assoc]
    congr 2
    simp [shiftScalar]
  have e0 : ∀ g, scaledRep 1 q 1 v
      (((y 0)⁻¹ : (ScaledAlgebra 1 q 1 v)ˣ) : ScaledAlgebra 1 q 1 v) g =
      (T⁻¹).val ((P⁻¹).val g) := fun g => by
    rw [hT, hP]; exact y_zero_inv_apply _ _ g
  have h0 : ∀ g, (T⁻¹).val ((P⁻¹).val ((mon ![1, 1] : Laurent K 1) * g)) =
      (q : K) • (mon ![1, 1] * (T⁻¹).val ((P⁻¹).val g)) := fun g => by
    rw [unit_inv_mul (by rw [mul_comm]; exact hq) p1, map_smul,
      unit_inv_mul (mul_one 1) t1, one_smul]
  interval_cases i
  · rw [e0, e0, h0]
  · rw [y_one_inv_apply, y_one_inv_apply, ← hT, t1, one_smul, e0, e0, h0, map_smul, t1, one_smul]

/-- Macdonald's operator multiplies `X_1 X_2` by `q`. -/
theorem macdonaldOperator_col_mul (g : Laurent K 1) :
    macdonaldOperator 1 q v (mon ![1, 1] * g) =
      (q : K) • (mon ![1, 1] * macdonaldOperator 1 q v g) := by
  simp only [macdonaldOperator_yInv, LinearMap.smul_apply, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, LinearMap.add_apply]
  rw [yInv_col_mul q v (Nat.zero_le 1), yInv_col_mul q v le_rfl, ← smul_add, ← mul_add,
    mul_smul_comm, smul_comm]

/-- The rows of `(1, 1)`. -/
theorem twoRows_rowLen : twoRows.rowLen 0 = 1 ∧ twoRows.rowLen 1 = 1 :=
  ⟨YoungDiagram.rowLen_ofRowLens ⟨0, by simp⟩, YoungDiagram.rowLen_ofRowLens ⟨1, by simp⟩⟩

/-- `P_(1,1) = X_1 X_2` in two variables, for independent parameters. -/
theorem isMacdonald_twoRows (h : IndependentParameters q v) :
    IsMacdonaldPolynomial q v twoRows (mon ![1, 1] : Laurent K 1) := by
  have hrow := twoRows_rowLen
  have hlam : partitionExponent 1 twoRows = ![1, 1] := by
    funext j
    fin_cases j <;> simp [partitionExponent, hrow.1, hrow.2]
  refine isMacdonaldPolynomial_of_eigen h ?_ (fun i => simpleSwap_two i 1 1)
    (by simp [hlam, mon]) ?_
  · by_contra hc
    have hm : (2, 0) ∈ twoRows := YoungDiagram.mem_iff_lt_colLen.2 (by omega)
    exact absurd (YoungDiagram.mem_ofRowLens.1 hm).1 (by simp)
  · rw [show (mon ![1, 1] : Laurent K 1) = mon ![1, 1] * 1 from (mul_one _).symm,
      macdonaldOperator_col_mul, (isMacdonald_empty _ _).eigen, mul_smul_comm, smul_smul]
    congr 1
    have h0 : ∀ j, (⊥ : YoungDiagram).rowLen j = 0 := fun j => by
      by_contra h
      exact YoungDiagram.notMem_bot (j, 0)
        (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
    simp [macdonaldEigenvalue, h0, hrow.1, hrow.2, Fin.sum_univ_two]
    ring

end Column

/-- The operator of `X_1 X_2` multiplies a symmetric homogeneous polynomial of degree `d` by
`q^d`. -/
theorem yOperator_col {f : Laurent ℂ 1} (hf : f ∈ symmetricLaurent ℂ 1) (d : ℤ)
    (hd : ∀ a, f.coeff a ≠ 0 → a 0 + a 1 = d) :
    yOperator (mon ![1, 1]) f = ((root₃ ^ (2 * d) : ℂˣ) : ℂ) • f := by
  rw [mem_symmetricLaurent] at hf
  have hy : ∀ j : Fin 2,
      (yLaurent (invertVars (mon (eps j))) : ScaledAlgebra 1 (root₃ ^ 2) 1 root₃) =
        ((y j)⁻¹ : (ScaledAlgebra 1 (root₃ ^ 2) 1 root₃)ˣ).val :=
    fun j => algHom_invertVars_mon_eps _ (yLaurent_mon_eps j)
  have hop : yOperator (mon ![1, 1]) f =
      scaledRep 1 (root₃ ^ 2) 1 root₃ ((y 0)⁻¹ : (ScaledAlgebra 1 (root₃ ^ 2) 1 root₃)ˣ).val
        (scaledRep 1 (root₃ ^ 2) 1 root₃
          ((y 1)⁻¹ : (ScaledAlgebra 1 (root₃ ^ 2) 1 root₃)ˣ).val f) := by
    have he : (mon ![1, 1] : Laurent ℂ 1) = mon (eps 0) * mon (eps 1) := by
      rw [mon_mul]; congr 1; funext j; fin_cases j <;> simp [eps]
    rw [he, map_mul, Module.End.mul_apply]
    show scaledRep 1 (root₃ ^ 2) 1 root₃ (yLaurent (invertVars (mon (eps 0))))
      (scaledRep 1 (root₃ ^ 2) 1 root₃ (yLaurent (invertVars (mon (eps 1)))) f) = _
    rw [hy 0, hy 1]
    rfl
  obtain ⟨T, hT⟩ : ∃ T, T = heckeUnit (K := ℂ) (n := 1) root₃ 0 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = shiftUnit (K := ℂ) (n := 1) (root₃ ^ 2) 1 := ⟨_, rfl⟩
  have hTf : T.val f = (root₃ : ℂ) • f := by rw [hT]; exact heckeUnit_of_symmetric hf Nat.one_pos
  have hPP : P.val (P.val f) = ((root₃ ^ (-(2 * d)) : ℂˣ) : ℂ) • f := by
    rw [hP, shiftUnit_apply, shiftUnit_apply]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)
    have key : ∀ g : Laurent ℂ 1, (∀ a, g.coeff a ≠ 0 → a 0 + a 1 = d) →
        scaledShift (root₃ ^ 2) 1 (scaledShift (root₃ ^ 2) 1 g) =
          ((root₃ ^ (-(2 * d)) : ℂˣ) : ℂ) • g := by
      intro g hg
      rw [← AddMonoidAlgebra.sum_coeff_single g]
      simp only [Finsupp.sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [show (AddMonoidAlgebra.single b (g.coeff b) : Laurent ℂ 1) = g.coeff b • mon b by
        simp [mon, AddMonoidAlgebra.smul_single], map_smul, map_smul, shift_mon, map_smul,
        shift_mon, show rotate 1 (rotate 1 b) = b from funext fun j => by fin_cases j <;> rfl,
        smul_smul, smul_smul, smul_smul, mul_assoc, ← Units.val_mul, mul_comm]
      congr 2
      rw [shiftScalar, shiftScalar, one_zpow, one_zpow, one_mul, one_mul,
        show rotate 1 b (Fin.last 1) = b 0 from rfl, show Fin.last 1 = (1 : Fin 2) from rfl,
        ← zpow_natCast root₃ 2, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hg b
          (Finsupp.mem_support_iff.1 hb)]
      congr 1
      push_cast
      ring_nf
    rw [key f hd]
  have inv_apply : ∀ (W : (Module.End ℂ (Laurent ℂ 1))ˣ) (x z : Laurent ℂ 1), W.val x = z →
      (W⁻¹).val z = x := fun W x z h => by
    rw [← h, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]
  have hPi : (P⁻¹).val ((P⁻¹).val f) = ((root₃ ^ (2 * d) : ℂˣ) : ℂ) • f := by
    refine inv_apply P _ _ (Eq.symm (inv_apply P _ _ ?_))
    rw [map_smul, map_smul, hPP, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
      Units.val_one, one_smul]
  have hTi : (T⁻¹).val f = (↑root₃⁻¹ : ℂ) • f := by
    refine inv_apply T _ _ ?_
    rw [map_smul, hTf, smul_smul, Units.inv_mul, one_smul]
  rw [hop, y_one_inv_apply, ← hT, hTf, map_smul, y_zero_inv_apply, ← hT, ← hP, map_smul,
    y_zero_inv_apply, ← hT, ← hP]
  rw [← Module.End.mul_apply T.val, Units.mul_inv, Module.End.one_apply, map_smul, hPi,
    map_smul, map_smul, hTi, smul_smul, smul_smul]
  congr 1
  rw [mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

/-- A monomial at `t^(-ρ)`, for `v = r`. -/
theorem evalRho_values (a b : ℤ) :
    evalRho root₃ (mon ![a, b] : Laurent ℂ 1) = ((root₃ ^ (b - a) : ℂˣ) : ℂ) := by
  simp [evalRho, mon, rhoScalar, Fin.sum_univ_two]
  ring_nf

/-- Homogeneity of a sum of monomials of one degree. -/
theorem degree_add {f g : Laurent ℂ 1} {d : ℤ} (hf : ∀ a, f.coeff a ≠ 0 → a 0 + a 1 = d)
    (hg : ∀ a, g.coeff a ≠ 0 → a 0 + a 1 = d) (a : Exponent 1)
    (h : (f + g).coeff a ≠ 0) : a 0 + a 1 = d := by
  by_cases h1 : f.coeff a = 0
  · exact hg a (by simpa [h1] using h)
  · exact hf a h1

/-- Homogeneity of a monomial. -/
theorem degree_mon (i j : ℤ) (a : Exponent 1) (h : (mon ![i, j] : Laurent ℂ 1).coeff a ≠ 0) :
    a 0 + a 1 = i + j := by
  classical
  simp only [mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h
  split_ifs at h with h'
  · subst h'; simp
  · exact absurd rfl h

/-- The operators on `1`, `X_1 + X_2` and `X_1 X_2`. -/
theorem yOperator_values :
    (yOperator (mon ![1, 0] + mon ![0, 1]) 1 = (-1 : ℂ) • (1 : Laurent ℂ 1) ∧
      yOperator (mon ![1, 1]) 1 = (1 : ℂ) • (1 : Laurent ℂ 1)) ∧
    (yOperator (mon ![1, 0] + mon ![0, 1]) (mon ![1, 0] + mon ![0, 1]) =
        (-(root₃ : ℂ)) • (mon ![1, 0] + mon ![0, 1]) ∧
      yOperator (mon ![1, 1]) (mon ![1, 0] + mon ![0, 1]) =
        ((root₃ : ℂ) ^ 2) • (mon ![1, 0] + mon ![0, 1])) ∧
    (yOperator (mon ![1, 0] + mon ![0, 1]) (mon ![1, 1]) =
        (-((root₃ : ℂ) ^ 2)) • (mon ![1, 1] : Laurent ℂ 1) ∧
      yOperator (mon ![1, 1]) (mon ![1, 1]) = (root₃ : ℂ) • (mon ![1, 1] : Laurent ℂ 1)) := by
  obtain ⟨h3, hs, -⟩ := root₃_spec
  have h1d : (1 : Laurent ℂ 1) = mon ![0, 0] := by
    rw [show (![(0 : ℤ), 0] : Exponent 1) = 0 from funext fun j => by fin_cases j <;> rfl, mon_zero]
  have D1 : macdonaldOperator 1 (root₃ ^ 2) root₃ (1 : Laurent ℂ 1) =
      ((root₃ : ℂ) ^ 2 + 1) • (1 : Laurent ℂ 1) := by
    rw [(isMacdonald_empty _ _).eigen]
    have h0 : ∀ j, (⊥ : YoungDiagram).rowLen j = 0 := fun j => by
      by_contra h
      exact YoungDiagram.notMem_bot (j, 0) (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
    simp [macdonaldEigenvalue, h0, Fin.sum_univ_two]
  have D2 : macdonaldOperator 1 (root₃ ^ 2) root₃ (mon ![1, 0] + mon ![0, 1]) =
      ((root₃ : ℂ) ^ 4 + 1) • (mon ![1, 0] + mon ![0, 1] : Laurent ℂ 1) := by
    rw [(isMacdonald_one_two_variables _ _).eigen]
    simp [eigenvalue_box]
    ring_nf
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [yOperator_sum, D1, smul_smul, root₃_inv]
    congr 1
    linear_combination (root₃ : ℂ) * h3 + hs
  · rw [yOperator_col (one_mem _) 0 (fun a h => by rw [h1d] at h; exact degree_mon 0 0 a h)]
    simp
  · rw [yOperator_sum, D2, smul_smul, root₃_inv]
    congr 1
    linear_combination ((root₃ : ℂ) ^ 3 + 1) * h3 + hs
  · rw [yOperator_col (f := mon ![1, 0] + mon ![0, 1]) boxPoly.2 1
      (degree_add (degree_mon 1 0) (degree_mon 0 1))]
    norm_num
  · rw [yOperator_sum, show (mon ![1, 1] : Laurent ℂ 1) = mon ![1, 1] * 1 from (mul_one _).symm,
      macdonaldOperator_col_mul, Units.val_pow_eq_pow_val, D1, mul_smul_comm, smul_smul, smul_smul,
      root₃_inv]
    congr 1
    linear_combination ((root₃ : ℂ) ^ 3 + (root₃ : ℂ) + 1) * h3 + hs
  · rw [yOperator_col (f := mon ![1, 1]) colPoly.2 2 (degree_mon 1 1)]
    congr 1
    rw [Units.val_zpow_eq_zpow_val]
    norm_num [zpow_ofNat]
    linear_combination (root₃ : ℂ) * h3

/-- `(X_1 + X_2)² - X_1 X_2` as a symmetric polynomial. -/
def squareRelation : symmetricLaurent ℂ 1 :=
  ⟨mon ![2, 0] + mon ![0, 2] + (1 : ℂ) • mon ![1, 1], mem_symmetricLaurent.2 fun i => by
    rw [map_add, map_add, map_smul, simpleSwap_two, simpleSwap_two, simpleSwap_two,
      add_comm (mon ![0, 2] : Laurent ℂ 1)]⟩

/-- The two relations. -/
theorem relations_mem_kernel :
    squareRelation ∈ evaluationKernel 1 root₃ root₃ ∧
      colPoly * boxPoly + 1 ∈ evaluationKernel 1 root₃ root₃ := by
  obtain ⟨h3, hs, -⟩ := root₃_spec
  constructor
  · refine mem_kernel_of_eigen (a := 2 * (root₃ : ℂ) ^ 2)
      (b := ((root₃ ^ (2 * 2 : ℤ) : ℂˣ) : ℂ)) (Units.ne_zero _) ?_ ?_ ?_
    · show yOperator _ (mon ![2, 0] + mon ![0, 2] + (1 : ℂ) • mon ![1, 1]) = _
      rw [yOperator_sum, macdonaldOperator_degree_two, root₃_inv]
      simp only [squareRelation, smul_add, smul_smul, Units.val_pow_eq_pow_val, mul_one]
      match_scalars <;> linear_combination ((root₃ : ℂ) ^ 5 + (root₃ : ℂ) ^ 2) * h3
    · refine yOperator_col squareRelation.2 2 (degree_add (degree_add (degree_mon 2 0)
        (degree_mon 0 2)) fun a h => degree_mon 1 1 a ?_)
      simpa using h
    · simp only [squareRelation, map_add, map_smul, evalRho_values]
      norm_num [Units.val_zpow_eq_zpow_val, zpow_neg]
      field_simp
      linear_combination ((root₃ : ℂ) ^ 2 - root₃ + 1) * hs
  · have hR : ((colPoly * boxPoly + 1 : symmetricLaurent ℂ 1) : Laurent ℂ 1) =
        mon ![1, 1] * (mon ![1, 0] + mon ![0, 1]) + 1 := rfl
    have h1d : (1 : Laurent ℂ 1) = mon ![0, 0] := by
      rw [show (![(0 : ℤ), 0] : Exponent 1) = 0 from funext fun j => by fin_cases j <;> rfl,
        mon_zero]
    refine mem_kernel_of_eigen (a := -1) (b := 1) one_ne_zero ?_ ?_ ?_ <;> rw [hR]
    · rw [map_add, yOperator_values.1.1, yOperator_sum, macdonaldOperator_col_mul,
        Units.val_pow_eq_pow_val, smul_comm, ← mul_smul_comm, ← yOperator_sum,
        yOperator_values.2.1.1, mul_smul_comm, smul_smul,
        smul_add]
      congr 2
      linear_combination (-1 : ℂ) * h3
    · rw [map_add, yOperator_values.1.2, yOperator_col
        (f := mon ![1, 1] * (mon ![1, 0] + mon ![0, 1])) (mul_mem colPoly.2 boxPoly.2) 3
        fun a h => ?_]
      · rw [Units.val_zpow_eq_zpow_val]
        norm_num [zpow_ofNat]
        rw [show (root₃ : ℂ) ^ 6 = 1 by linear_combination ((root₃ : ℂ) ^ 3 + 1) * h3, one_smul]
      · have e1 : (![(1 : ℤ), 1] : Exponent 1) + ![1, 0] = ![2, 1] :=
          funext fun j => by fin_cases j <;> simp
        have e2 : (![(1 : ℤ), 1] : Exponent 1) + ![0, 1] = ![1, 2] :=
          funext fun j => by fin_cases j <;> simp
        rw [mul_add, mon_mul, mon_mul, e1, e2] at h
        refine degree_add (fun a h => ?_) (fun a h => ?_) a h
        · exact degree_mon 2 1 a h
        · exact degree_mon 1 2 a h
    · rw [map_add, map_mul, evalRho_values, map_add, map_one, evalRho_values, evalRho_values]
      norm_num [Units.val_zpow_eq_zpow_val, zpow_neg]
      field_simp
      linear_combination hs

/-- The three polynomials. -/
def poly : Fin 3 → symmetricLaurent ℂ 1 := ![1, boxPoly, colPoly]

/-- Their classes. -/
def cls (i : Fin 3) : TorusSpace 1 root₃ root₃ := Submodule.Quotient.mk (poly i)

/-- Their pairings. -/
theorem pairing_values :
    ∀ i j, evaluationPairing 1 root₃ root₃ (poly i : Laurent ℂ 1) (poly j) =
      ![![(1 : ℂ), -1, 1], ![-1, (root₃ : ℂ), -((root₃ : ℂ) ^ 2)],
        ![1, -((root₃ : ℂ) ^ 2), (root₃ : ℂ)]] i j := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := yOperator_values
  obtain ⟨h3, hs, -⟩ := root₃_spec
  have ev0 : evalRho root₃ (1 : Laurent ℂ 1) = 1 := map_one _
  have ev1 : evalRho root₃ (mon ![1, 0] + mon ![0, 1] : Laurent ℂ 1) = -1 := by
    rw [map_add, evalRho_values, evalRho_values]
    norm_num [Units.val_zpow_eq_zpow_val]
    field_simp
    linear_combination hs
  have ev2 : evalRho root₃ (mon ![1, 1] : Laurent ℂ 1) = 1 := by
    simp [evalRho_values]
  intro i j
  rw [pairing_eq]
  fin_cases i <;> fin_cases j <;>
    simp [poly, boxPoly, colPoly, a0, b0, a1, b1, a2, b2, ev0, ev1, ev2, map_one, map_smul,
      -map_add, -smul_add, -neg_smul]

/-- The classes are independent. -/
theorem cls_linearIndependent : LinearIndependent ℂ cls := by
  obtain ⟨-, hs, hp⟩ := root₃_spec
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmem : ∑ i, c i • poly i ∈ evaluationKernel 1 root₃ root₃ := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simpa [Submodule.Quotient.mk_smul, cls] using hc
  have key : ∀ j, ∑ i, c i * evaluationPairing 1 root₃ root₃ (poly j : Laurent ℂ 1)
      (poly i) = 0 := fun j => by
    have := ((mem_evaluationKernel _).1 hmem (poly j)).2
    simpa [Fin.sum_univ_three] using this
  have e0 := key 0
  have e1 := key 1
  have e2 := key 2
  simp [Fin.sum_univ_three, pairing_values] at e0 e1 e2
  have hne : (root₃ : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (hp.ne_one (by norm_num))
  have hr : (root₃ : ℂ) + (root₃ : ℂ) ^ 2 = -1 := by linear_combination hs
  have h12 : c 1 = (1 + (root₃ : ℂ)) * c 2 := by
    refine mul_left_cancel₀ hne ?_
    linear_combination e0 + e1
  have hsum : c 1 + c 2 = 0 := by
    have h0 : ((root₃ : ℂ) * (1 - root₃)) * (c 1 + c 2) = 0 := by linear_combination e1 + e2
    exact (mul_eq_zero.1 h0).resolve_left
      (mul_ne_zero root₃.ne_zero fun h => hne (by linear_combination -h))
  have h2 : c 2 = 0 := by
    have h0 : (2 + (root₃ : ℂ)) * c 2 = 0 := by linear_combination hsum - h12
    refine (mul_eq_zero.1 h0).resolve_left fun h => ?_
    have : (root₃ : ℂ) = -2 := by linear_combination h
    rw [this] at hs
    norm_num at hs
  have h1 : c 1 = 0 := by linear_combination hsum - h2
  intro i
  fin_cases i
  · simpa [h1, h2] using e0
  · exact h1
  · exact h2

/-- The classes span. -/
theorem cls_span : ⊤ ≤ Submodule.span ℂ (Set.range cls) := by
  intro z _
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨hsq, hrel⟩ := relations_mem_kernel
  let m : symmetricLaurent ℂ 1 := ⟨mon ![-1, -1], mem_symmetricLaurent.2 fun i =>
    simpleSwap_two i (-1) (-1)⟩
  have hm : m * colPoly = 1 := Subtype.ext (by
    show mon ![-1, -1] * mon ![1, 1] = (1 : Laurent ℂ 1)
    rw [mon_mul, show (![(-1 : ℤ), -1] : Exponent 1) + ![1, 1] = 0 from
      funext fun j => by fin_cases j <;> simp, mon_zero])
  let π : symmetricLaurent ℂ 1 →ₗ[ℂ] TorusSpace 1 root₃ root₃ := Submodule.mkQ _
  have eq1 : π (boxPoly * boxPoly) = π colPoly := by
    refine (Submodule.Quotient.eq _).2 ?_
    rw [show boxPoly * boxPoly - colPoly = squareRelation from Subtype.ext ?_]
    · exact hsq
    · show (mon ![1, 0] + mon ![0, 1] : Laurent ℂ 1) * (mon ![1, 0] + mon ![0, 1]) - mon ![1, 1] =
        mon ![2, 0] + mon ![0, 2] + (1 : ℂ) • mon ![1, 1]
      rw [mul_add, (sum_mul 1 0).1, (sum_mul 0 1).1]
      norm_num
      abel
  have eq2 : π (colPoly * boxPoly) = -π 1 := by
    rw [← sub_eq_zero, sub_neg_eq_add, ← map_add]
    exact (Submodule.Quotient.mk_eq_zero _).2 hrel
  have hmul : ∀ h g g' : symmetricLaurent ℂ 1, π g = π g' → π (h * g) = π (h * g') :=
    fun h g g' e => (Submodule.Quotient.eq _).2 (by
      rw [← mul_sub]; exact kernel_mul ((Submodule.Quotient.eq _).1 e) h)
  have eq3 : π (colPoly * colPoly) = -π boxPoly := by
    rw [hmul colPoly _ _ eq1.symm, ← mul_assoc,
      mul_comm (colPoly * boxPoly) boxPoly, hmul boxPoly _ (-1) (by rw [eq2, map_neg]),
      ← map_neg]
    exact congrArg π (Subtype.ext (by simp))
  have eq4 : π (m * 1) = -π boxPoly := by
    have h := hmul m _ (-1) (by rw [eq2, map_neg])
    rw [← mul_assoc, hm, one_mul, show m * -1 = -(m * 1) from Subtype.ext (by simp), map_neg] at h
    rw [h, neg_neg]
  have eq5 : π (m * boxPoly) = -π colPoly := by
    rw [mul_comm, ← mul_one m, hmul boxPoly (m * 1) (-boxPoly) (by rw [eq4, map_neg]),
      show boxPoly * -boxPoly = -(boxPoly * boxPoly) from Subtype.ext (by simp), map_neg, eq1]
  let S := (Submodule.span ℂ (Set.range cls)).comap π
  have hc : ∀ i, poly i ∈ S := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hneg : ∀ i, -π (poly i) ∈ Submodule.span ℂ (Set.range cls) := fun i =>
    neg_mem (hc i)
  have mapS : ∀ h : symmetricLaurent ℂ 1, (∀ i, h * poly i ∈ S) → ∀ g ∈ S, h * g ∈ S := by
    intro h hh g hg
    have hsub : ∀ w ∈ Submodule.span ℂ (Set.range cls), ∀ g, π g = w → h * g ∈ S := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        intro g hg
        show π (h * g) ∈ Submodule.span ℂ (Set.range cls)
        rw [hmul h g (poly i) hg]
        exact hh i
      | zero =>
        intro g hg
        show π (h * g) ∈ Submodule.span ℂ (Set.range cls)
        rw [hmul h g 0 (by rw [hg, map_zero]), mul_zero, map_zero]
        exact zero_mem _
      | add x x' _ _ ihx ihx' =>
        intro g hg
        obtain ⟨gx, hgx⟩ := Submodule.mkQ_surjective _ x
        obtain ⟨gy, hgy⟩ := Submodule.mkQ_surjective _ x'
        show π (h * g) ∈ Submodule.span ℂ (Set.range cls)
        rw [hmul h g (gx + gy) (by rw [hg, map_add, ← hgx, ← hgy]), mul_add, map_add]
        exact add_mem (ihx gx hgx) (ihx' gy hgy)
      | smul a x _ ih =>
        intro g hg
        obtain ⟨gx, hgx⟩ := Submodule.mkQ_surjective _ x
        show π (h * g) ∈ Submodule.span ℂ (Set.range cls)
        rw [hmul h g (a • gx) (by rw [hg, map_smul, ← hgx]), mul_smul_comm, map_smul]
        exact Submodule.smul_mem _ a (ih gx hgx)
    exact hsub _ hg g rfl
  have hW := eq_top_of_stable (S.map (symmetricLaurent ℂ 1).val.toLinearMap)
    ⟨1, hc 0, rfl⟩ ?_ ?_ ?_ f.2
  · obtain ⟨g, hg, he⟩ := hW
    rwa [show f = g from Subtype.ext he.symm]
  · rintro _ ⟨g, hg, rfl⟩
    refine ⟨boxPoly * g, mapS boxPoly (fun i => ?_) g hg, rfl⟩
    refine (show π _ ∈ Submodule.span ℂ (Set.range cls) → _ from fun h => h) ?_
    fin_cases i
    · exact (mul_one boxPoly).symm ▸ hc 1
    · exact eq1.symm ▸ hc 2
    · rw [show poly ((fun i => i) ⟨2, by norm_num⟩) = colPoly from rfl, mul_comm, eq2]
      exact hneg 0
  · rintro _ ⟨g, hg, rfl⟩
    refine ⟨colPoly * g, mapS colPoly (fun i => ?_) g hg, rfl⟩
    refine (show π _ ∈ Submodule.span ℂ (Set.range cls) → _ from fun h => h) ?_
    fin_cases i
    · exact (mul_one colPoly).symm ▸ hc 2
    · exact eq2.symm ▸ hneg 0
    · exact eq3.symm ▸ hneg 1
  · rintro _ ⟨g, hg, rfl⟩
    refine ⟨m * g, mapS m (fun i => ?_) g hg, rfl⟩
    refine (show π _ ∈ Submodule.span ℂ (Set.range cls) → _ from fun h => h) ?_
    fin_cases i
    · exact eq4.symm ▸ hneg 1
    · exact eq5.symm ▸ hneg 2
    · rw [show poly ((fun i => i) ⟨2, by norm_num⟩) = colPoly from rfl, hm]
      exact hc 0

/-- The basis of the space of the torus. -/
def classBasis : Module.Basis (Fin 3) ℂ (TorusSpace 1 root₃ root₃) :=
  Module.Basis.mk cls_linearIndependent cls_span

/-- The partitions `∅`, `(1)` and `(1, 1)`. -/
def levelPartition : Fin 3 ↪ YoungDiagram :=
  ⟨![⊥, box, twoRows], fun i j h => by
    have h0 : ∀ j, (⊥ : YoungDiagram).rowLen j = 0 := fun j => by
      by_contra h
      exact YoungDiagram.notMem_bot (j, 0)
        (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
    have e0 := congrArg (YoungDiagram.rowLen · 0) h
    have e1 := congrArg (YoungDiagram.rowLen · 1) h
    fin_cases i <;> fin_cases j <;> simp [h0, box_rowLen, twoRows_rowLen] at e0 e1 ⊢⟩

/-- The three partitions. -/
theorem levelPartition_apply (i : Fin 3) : levelPartition i = ![⊥, box, twoRows] i := rfl

/-- The numbering of a set of three partitions given by an injection. -/
def numbering (e : Fin 3 ↪ YoungDiagram) : Fin 3 ≃ (Finset.univ.map e : Finset YoungDiagram) :=
  Equiv.ofBijective (fun i => ⟨e i, by simp⟩)
    ⟨fun i j h => e.injective (congrArg Subtype.val h), fun ⟨μ, hμ⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hμ
      exact ⟨i, rfl⟩⟩

/-- The basis indexed by three partitions. -/
def indexedBasis (e : Fin 3 ↪ YoungDiagram) :
    Module.Basis (Finset.univ.map e : Finset YoungDiagram) ℂ (TorusSpace 1 root₃ root₃) :=
  classBasis.reindex (numbering e)

/-- The polynomials of three partitions. -/
def indexedPoly (e : Fin 3 ↪ YoungDiagram) (μ : (Finset.univ.map e : Finset YoungDiagram)) :
    Laurent ℂ 1 :=
  poly ((numbering e).symm μ)

/-- The numbering sends a number to its partition. -/
theorem numbering_apply (e : Fin 3 ↪ YoungDiagram) (i : Fin 3) :
    ((numbering e i : (Finset.univ.map e : Finset YoungDiagram)) : YoungDiagram) = e i := rfl

/-- The basis consists of the classes of the polynomials. -/
theorem indexedBasis_apply (e : Fin 3 ↪ YoungDiagram) (i : Fin 3) :
    indexedBasis e (numbering e i) = cls i ∧
      indexedPoly e (numbering e i) = (poly i : Laurent ℂ 1) := by
  simp [indexedBasis, indexedPoly, classBasis]

/-- The partitions `∅`, `(1)`, `(1, 1)` have at most two parts and differ by at most `1` in them,
and the three polynomials are the values of their generic Macdonald polynomials. -/
theorem levelPartition_spec (i : Fin 3) :
    (levelPartition i).colLen 0 ≤ 2 ∧
      (levelPartition i).rowLen 0 ≤ (levelPartition i).rowLen 1 + 1 ∧
      ∃ (R V : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ)
        (G : Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) 1),
        (R : FractionRing (MvPolynomial (Fin 2) ℚ)) =
            algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0) ∧
          (V : FractionRing (MvPolynomial (Fin 2) ℚ)) =
            algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1) ∧
          IsMacdonaldPolynomial (R ^ 2) V (levelPartition i) G ∧
          ∀ a, MvPolynomial.IsRationalValue ![(root₃ : ℂ), (root₃ : ℂ)] (G.coeff a)
            ((poly i : Laurent ℂ 1).coeff a) := by
  classical
  have hne : ∀ j : Fin 2, algebraMap (MvPolynomial (Fin 2) ℚ)
      (FractionRing (MvPolynomial (Fin 2) ℚ)) (MvPolynomial.X j) ≠ 0 := fun j =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero j)
  have hcol : ∀ μ : YoungDiagram, μ.rowLen 2 = 0 → μ.colLen 0 ≤ 2 := fun μ h => by
    by_contra hc
    have hm := YoungDiagram.mem_iff_lt_rowLen.1
      (YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 hc) : (2, 0) ∈ μ)
    omega
  have h0 : ∀ j, (⊥ : YoungDiagram).rowLen j = 0 := fun j => by
    by_contra h
    exact YoungDiagram.notMem_bot (j, 0) (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
  have h2 : twoRows.rowLen 2 = 0 := by
    by_contra h
    have hm : (2, 0) ∈ twoRows := YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h)
    exact absurd (YoungDiagram.mem_ofRowLens.1 hm).1 (by simp)
  rw [levelPartition_apply]
  refine ⟨hcol _ ?_, ?_, Units.mk0 _ (hne 0), Units.mk0 _ (hne 1), ?_⟩
  · fin_cases i <;> simp [h0, box_rowLen, h2]
  · fin_cases i <;> simp [h0, box_rowLen, twoRows_rowLen]
  · fin_cases i
    · refine ⟨1, rfl, rfl, isMacdonald_empty _ _, fun a => ?_⟩
      simp only [poly, Matrix.cons_val_zero, Fin.zero_eta, OneMemClass.coe_one,
        AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact ⟨1, 1, by simp, by simp, by simp⟩
      · exact ⟨0, 1, by simp, by simp, by simp⟩
    · have hcol1 : box.colLen 0 = 1 := by
        refine le_antisymm ?_ (YoungDiagram.mem_iff_lt_colLen.1
          (YoungDiagram.mem_iff_lt_rowLen.2 (by simp [box_rowLen])))
        by_contra h
        have hm : (1, 0) ∈ box := YoungDiagram.mem_iff_lt_colLen.2 (by omega)
        simp [YoungDiagram.mem_iff_lt_rowLen, box_rowLen] at hm
      refine ⟨_, rfl, rfl, (isMacdonaldPolynomial_box_iff (n := 1) _ _ box hcol1
        (by simp [box_rowLen]) (fun j hj => by simp [box_rowLen, hj.ne']) _).2 rfl, fun a => ?_⟩
      show MvPolynomial.IsRationalValue _ _ ((mon ![1, 0] + mon ![0, 1] : Laurent ℂ 1).coeff a)
      rw [← variableSum_two, coeff_variableSum, coeff_variableSum]
      split_ifs
      · exact ⟨1, 1, by simp, by simp, by simp⟩
      · exact ⟨0, 1, by simp, by simp, by simp⟩
    · refine ⟨mon ![1, 1], rfl, rfl, isMacdonald_twoRows _ _
        (independentParameters_sq_variables rfl rfl), fun a => ?_⟩
      show MvPolynomial.IsRationalValue _ _ ((mon ![1, 1] : Laurent ℂ 1).coeff a)
      simp only [mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact ⟨1, 1, by simp, by simp, by simp⟩
      · exact ⟨0, 1, by simp, by simp, by simp⟩

/-- The three partitions are all those with at most two parts, none longer than one. -/
theorem mem_levelPartition {μ : YoungDiagram} (h2 : μ.colLen 0 ≤ 1 + 1) (h1 : μ.rowLen 0 ≤ 1) :
    μ ∈ Finset.univ.map levelPartition := by
  have h01 := μ.rowLen_anti 0 1 zero_le_one
  have hrow : ∀ i, (levelPartition i).rowLen 0 = ![0, 1, 1] i ∧
      (levelPartition i).rowLen 1 = ![0, 0, 1] i := fun i => by
    rw [levelPartition_apply]
    fin_cases i <;> simp [rowLen_bot, box_rowLen, twoRows_rowLen]
  obtain ⟨i, hi0, hi1⟩ : ∃ i, (levelPartition i).rowLen 0 = μ.rowLen 0 ∧
      (levelPartition i).rowLen 1 = μ.rowLen 1 := by
    simp only [hrow]
    generalize μ.rowLen 0 = a at *
    generalize μ.rowLen 1 = c at *
    clear h2 hrow
    revert a c
    decide
  refine Finset.mem_map.2 ⟨i, Finset.mem_univ i, YoungDiagram.ext_rowLen fun j => ?_⟩
  match j with
  | 0 => exact hi0
  | 1 => exact hi1
  | j + 2 =>
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_zero_le (h2.trans (by omega))]
    exact YoungDiagram.rowLen_eq_zero_of_colLen_zero_le
      ((levelPartition_spec i).1.trans (by omega))

end DAHA.TypeA.LevelOne

end
