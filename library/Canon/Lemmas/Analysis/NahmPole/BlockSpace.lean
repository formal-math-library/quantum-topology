/-
The model system at a Nahm pole on the Hilbert space of the blocks.
-/
import Canon.Lemmas.Analysis.NahmPole.LinearisedModel
import Canon.Lemmas.Analysis.NahmPole.CollarEstimate
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The model system on the blocks

The pairs of blocks with the sum of the eight inner products are a Hilbert space, on which the
pole and the symbols of covectors of the coframe are bounded operators.  The symbols are of Dirac
type for the Euclidean form, so the symbols of the rows of a matrix `F` are so for `F Fᵀ`, and
where the last entries of the tangential rows vanish they give the data of a system with a pole.

## Main definitions

* `NahmPole.Blocks V`: the space.
* `NahmPole.poleMap c`: the pole.
* `NahmPole.symbolMap ξ`: the symbol of a covector, the identity on the normal one.

## Main results

* `NahmPole.modelSystem_eq_sum_symbolMap`: the model system in the coordinate derivatives.
* `NahmPole.inner_symbolMap_add`: the relations of a system of Dirac type.
* `NahmPole.poleData_blocks`: the data of the pole.
* `NahmPole.exists_form_bound`: the form `F Fᵀ` is uniformly positive on compact sets.
-/

open scoped RealInnerProductSpace ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace NahmPole

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The pairs of blocks of four components, with the sum of the eight inner products. -/
abbrev Blocks : Type _ := PiLp 2 fun _ : Fin 4 ⊕ Fin 4 => V

/-- The two blocks of an element. -/
def blockEquiv : Blocks V ≃ₗ[ℝ] (Fin 4 → V) × (Fin 4 → V) :=
  (WithLp.linearEquiv 2 ℝ _).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ V)

variable {V}

/-- The inner product is that of the model. -/
theorem inner_eq_modelInner (x y : Blocks V) :
    ⟪x, y⟫ = modelInner (blockEquiv V x) (blockEquiv V y) := by
  simp [modelInner, blockInner, PiLp.inner_apply, Fintype.sum_sum_type, blockEquiv]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
/-- The blocks of the blocks are the pair. -/
theorem blocks_blocks (a p : Fin 4 → V) :
    blocks (blocks a p).1 (blocks a p).2 = (a, p) := by
  refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> rfl

/-- The model symbol in the covector and the value. -/
def symbolLinear : (Fin 3 → ℝ) →ₗ[ℝ]
    ((Fin 4 → V) × (Fin 4 → V)) →ₗ[ℝ] (Fin 4 → V) × (Fin 4 → V) :=
  LinearMap.mk₂ ℝ modelSymbol
    (fun ξ η z => by
      refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
        simp [modelSymbol, blockSymbol] <;> module)
    (fun r ξ z => by
      refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
        simp [modelSymbol, blockSymbol] <;> module)
    (fun ξ z w => by
      refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
        simp [modelSymbol, blockSymbol] <;> module)
    (fun r ξ z => by
      refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
        simp [modelSymbol, blockSymbol] <;> module)

variable [FiniteDimensional ℝ V]

/-- The pole on the blocks. -/
def poleMap (c : Fin 3 → V →ₗ[ℝ] V) : Blocks V →L[ℝ] Blocks V :=
  LinearMap.toContinuousLinearMap ((blockEquiv V).symm.toLinearMap ∘ₗ
    ({  toFun := modelPole c
        map_add' := fun z w => by
          refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
            simp [modelPole, blockPole, map_add] <;> abel
        map_smul' := fun r z => by
          refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
            simp [modelPole, blockPole] <;> module } :
      ((Fin 4 → V) × (Fin 4 → V)) →ₗ[ℝ] (Fin 4 → V) × (Fin 4 → V)) ∘ₗ
    (blockEquiv V).toLinearMap)

theorem blockEquiv_poleMap (c : Fin 3 → V →ₗ[ℝ] V) (x : Blocks V) :
    blockEquiv V (poleMap c x) = modelPole c (blockEquiv V x) :=
  (blockEquiv V).apply_symm_apply _

/-- The symbol of a covector of the coframe, the identity on the normal one. -/
def symbolMap : (Fin 4 → ℝ) →ₗ[ℝ] Blocks V →L[ℝ] Blocks V where
  toFun ξ := ξ 3 • ContinuousLinearMap.id ℝ (Blocks V) +
    LinearMap.toContinuousLinearMap ((blockEquiv V).symm.toLinearMap ∘ₗ
      symbolLinear (Fin.init ξ) ∘ₗ (blockEquiv V).toLinearMap)
  map_add' ξ η := by
    ext1 x
    simp [show Fin.init (ξ + η) = Fin.init ξ + Fin.init η from rfl, add_smul]
    abel
  map_smul' r ξ := by
    ext1 x
    simp [show Fin.init (r • ξ) = r • Fin.init ξ from rfl, mul_smul, smul_add]

theorem blockEquiv_symbolMap (ξ : Fin 4 → ℝ) (x : Blocks V) :
    blockEquiv V (symbolMap ξ x) =
      ξ 3 • blockEquiv V x + modelSymbol (Fin.init ξ) (blockEquiv V x) := by
  simp [symbolMap, symbolLinear]

/-- The symbol of the normal covector is the identity. -/
theorem symbolMap_normal :
    symbolMap (V := V) (Pi.single 3 1) = ContinuousLinearMap.id ℝ (Blocks V) := by
  have h : Fin.init (Pi.single 3 1 : Fin 4 → ℝ) = 0 := funext fun j => by
    have hj : j.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last j).ne
    simp [Fin.init, Pi.single_eq_of_ne hj]
  ext1 x
  simp [symbolMap, h]

/-- The model system in coordinate derivatives, when `F` turns these into the derivatives along
the frame: the symbols of the rows of `F`. -/
theorem modelSystem_eq_sum_symbolMap (c : Fin 3 → V →ₗ[ℝ] V) (r : ℝ)
    (F : Matrix (Fin 4) (Fin 4) ℝ) (w : Blocks V) (d : Fin 4 → Blocks V) :
    modelSystem c r (blockEquiv V w) (fun b => ∑ μ, F μ b • blockEquiv V (d μ)) =
      blockEquiv V (r • poleMap c w + ∑ μ, symbolMap (F μ) (d μ)) := by
  have h3 : (Fin.last 3 : Fin 4) = 3 := rfl
  have hl : ∀ (ξ : Fin 3 → ℝ) z, modelSymbol ξ z = symbolLinear (V := V) ξ z := fun _ _ => rfl
  have hsym : ∀ μ, modelSymbol (Fin.init (F μ)) (blockEquiv V (d μ)) =
      ∑ j : Fin 3, modelSymbol (Pi.single j 1) (F μ j.castSucc • blockEquiv V (d μ)) := by
    intro μ
    rw [hl, show Fin.init (F μ) = fun j => F μ j.castSucc from rfl]
    conv_lhs => rw [pi_eq_sum_univ' (fun j : Fin 3 => F μ j.castSucc), map_sum, LinearMap.sum_apply]
    simp only [hl, map_smul, LinearMap.smul_apply]
  simp only [modelSystem, map_add, map_smul, map_sum, blockEquiv_poleMap, blockEquiv_symbolMap,
    Finset.sum_add_distrib, hsym]
  rw [Finset.sum_comm (f := fun μ j => modelSymbol _ _)]
  simp only [hl, map_sum]
  abel

omit [FiniteDimensional ℝ V] in
theorem dot_eq (ξ η : Fin 4 → ℝ) :
    ξ ⬝ᵥ η = ξ 3 * η 3 + ∑ a, Fin.init ξ a * Fin.init η a := by
  simp [dotProduct, Fin.sum_univ_castSucc (n := 3), Fin.init, add_comm]

/-- The symbols satisfy the relations of a system of Dirac type. -/
theorem inner_symbolMap_add (ξ η : Fin 4 → ℝ) (x y : Blocks V) :
    ⟪symbolMap ξ x, symbolMap η y⟫ + ⟪symbolMap η x, symbolMap ξ y⟫ =
      2 * ξ ⬝ᵥ η * ⟪x, y⟫ := by
  simp only [inner_eq_modelInner, blockEquiv_symbolMap, modelSymbol_dirac, dot_eq]

/-- The pole is symmetric. -/
theorem poleMap_symm {c : Fin 3 → V →ₗ[ℝ] V} (hc : ∀ a p q, ⟪c a p, q⟫ = -⟪p, c a q⟫)
    (x y : Blocks V) : ⟪poleMap c x, y⟫ = ⟪x, poleMap c y⟫ := by
  simp only [inner_eq_modelInner, blockEquiv_poleMap, modelPole_symm hc]

/-- The symbol of a tangential covector is skew. -/
theorem symbolMap_skew {ξ : Fin 4 → ℝ} (hξ : ξ 3 = 0) (x y : Blocks V) :
    ⟪symbolMap ξ x, y⟫ = -⟪x, symbolMap ξ y⟫ := by
  simp only [inner_eq_modelInner, blockEquiv_symbolMap, hξ, zero_smul, zero_add, modelSymbol_skew]

/-- The symbols of tangential covectors satisfy the Clifford relations. -/
theorem symbolMap_clifford {ξ η : Fin 4 → ℝ} (hξ : ξ 3 = 0) (hη : η 3 = 0) (x : Blocks V) :
    symbolMap ξ (symbolMap η x) + symbolMap η (symbolMap ξ x) = (-2 * ξ ⬝ᵥ η) • x := by
  refine ext_inner_left ℝ fun y => ?_
  have h := inner_symbolMap_add ξ η y x
  rw [inner_add_right, real_inner_smul_right]
  have h1 := symbolMap_skew hξ y (symbolMap η x)
  have h2 := symbolMap_skew hη y (symbolMap ξ x)
  linarith

/-- The symbol of a tangential covector anticommutes with the pole. -/
theorem poleMap_symbolMap (c : Fin 3 → V →ₗ[ℝ] V) {ξ : Fin 4 → ℝ} (hξ : ξ 3 = 0) (x : Blocks V) :
    poleMap c (symbolMap ξ x) = -symbolMap ξ (poleMap c x) := by
  refine (blockEquiv V).injective ?_
  simp only [map_neg, blockEquiv_poleMap, blockEquiv_symbolMap, hξ, zero_smul, zero_add,
    modelPole_modelSymbol]

/-- The pole is bounded below by one where the Casimir is at least two. -/
theorem norm_le_poleMap {c : Fin 3 → V →ₗ[ℝ] V} (hc : ∀ a p q, ⟪c a p, q⟫ = -⟪p, c a q⟫)
    (hb : IsTriple c) (hC : ∀ p, 2 * ⟪p, p⟫ ≤ ⟪p, casimir c p⟫) (x : Blocks V) :
    ‖x‖ ≤ ‖poleMap c x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq_modelInner,
    inner_eq_modelInner, blockEquiv_poleMap]
  exact norm_le_modelPole hc hb hC _

/-- The symbols of the rows of a smooth matrix depend smoothly on the point. -/
theorem contDiffOn_symbolMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {s : Set E} {ξ : E → Fin 4 → ℝ} (hξ : ContDiffOn ℝ k ξ s) :
    ContDiffOn ℝ k (fun x => symbolMap (V := V) (ξ x)) s := by
  have h : ∀ x, symbolMap (V := V) (ξ x) =
      ∑ a, ξ x a • symbolMap (V := V) (Pi.single a 1) := fun x => by
    conv_lhs => rw [pi_eq_sum_univ' (ξ x), map_sum]
    simp only [map_smul]
  simp only [h]
  exact ContDiffOn.sum fun a _ => (contDiffOn_pi.1 hξ a).smul contDiffOn_const

/-- **The data of the pole**: the symbols of the rows of a smooth field of matrices whose
tangential rows have vanishing last entry. -/
theorem poleData_blocks {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {t : E →L[ℝ] ℝ} {e : E} {v : Fin 3 → E} (ht : t e = 1)
    (hv : ∀ i, t (v i) = 0) {c : Fin 3 → V →ₗ[ℝ] V} (hc : ∀ a p q, ⟪c a p, q⟫ = -⟪p, c a q⟫)
    (hb : IsTriple c) (hC : ∀ p, 2 * ⟪p, p⟫ ≤ ⟪p, casimir c p⟫)
    {F : E → Matrix (Fin 4) (Fin 4) ℝ}
    (hF : ∀ (i : Fin 3) a, ContDiff ℝ 1 fun x => F x i.castSucc a)
    (h3 : ∀ x (i : Fin 3), F x i.castSucc 3 = 0) :
    PoleData t e v (poleMap c) (fun i x => symbolMap (F x i.castSucc))
      (fun i j x => F x i.castSucc ⬝ᵥ F x j.castSucc) 1 where
  normal := ht
  tangential := hv
  symm := poleMap_symm hc
  le_pole p := by simpa using norm_le_poleMap hc hb hC p
  contDiff_symbol i := contDiffOn_univ.1
    (contDiffOn_symbolMap (contDiff_pi.2 (hF i)).contDiffOn)
  contDiff_form i j := by
    simp only [dotProduct]
    exact ContDiff.sum fun a _ => (hF i a).mul (hF j a)
  skew i x := symbolMap_skew (h3 x i)
  anticomm i x := poleMap_symbolMap c (h3 x i)
  clifford i j x := symbolMap_clifford (h3 x i) (h3 x j)

omit [FiniteDimensional ℝ V] in
/-- The form of a continuous field of invertible matrices is uniformly positive on a compact
set. -/
theorem exists_form_bound {E : Type*} [TopologicalSpace E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Set E} (hK : IsCompact K) {F : E → Matrix ι ι ℝ} (hF : ContinuousOn F K)
    (hd : ∀ x ∈ K, (F x).det ≠ 0) :
    ∃ c > (0 : ℝ), ∀ x ∈ K, ∀ p : ι → V,
      c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, F x i ⬝ᵥ F x j * ⟪p i, p j⟫ := by
  have hcont : ContinuousOn (fun x => ∑ i, ∑ a, (F x)⁻¹ a i ^ 2) K := by
    have h : ContinuousOn (fun x => (F x)⁻¹) K := fun x hx => by
      refine ((continuousAt_matrix_inv _ ?_).comp_continuousWithinAt (hF x hx))
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hd x hx)
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun a _ =>
      (((continuous_apply i).comp (continuous_apply a)).comp_continuousOn h).pow 2
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨1 / (|M| + 1), by positivity, fun x hx p => ?_⟩
  set q : ι → V := fun a => ∑ i, F x i a • p i
  have hq : ∑ i, ∑ j, F x i ⬝ᵥ F x j * ⟪p i, p j⟫ = ∑ a, ‖q a‖ ^ 2 := by
    simp only [q, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm_cycle]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [real_inner_comm (p j), mul_assoc]
  have hp : ∀ i, p i = ∑ a, (F x)⁻¹ a i • q a := fun i => by
    have h1 : ∀ k, ∑ a, (F x)⁻¹ a i * F x k a = (1 : Matrix ι ι ℝ) k i := fun k => by
      rw [← Matrix.mul_nonsing_inv (F x) (isUnit_iff_ne_zero.2 (hd x hx)), Matrix.mul_apply]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    simp only [q, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, h1, Matrix.one_apply]
  have hle : ∀ i, ‖p i‖ ^ 2 ≤ (∑ a, (F x)⁻¹ a i ^ 2) * ∑ a, ‖q a‖ ^ 2 := fun i => by
    calc ‖p i‖ ^ 2 ≤ (∑ a, abs ((F x)⁻¹ a i) * ‖q a‖) ^ 2 := by
          gcongr
          rw [hp i]
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp [norm_smul]
      _ ≤ _ := by
          simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun a => abs ((F x)⁻¹ a i)) (fun a => ‖q a‖)
  rw [hq, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  calc ∑ i, ‖p i‖ ^ 2 ≤ (∑ i, ∑ a, (F x)⁻¹ a i ^ 2) * ∑ a, ‖q a‖ ^ 2 :=
        (Finset.sum_le_sum fun i _ => hle i).trans_eq (Finset.sum_mul _ _ _).symm
    _ ≤ (|M| + 1) * ∑ a, ‖q a‖ ^ 2 := by
        gcongr
        exact (Real.le_norm_self _).trans ((hM x hx).trans (by linarith [le_abs_self M]))
    _ = _ := mul_comm _ _

end NahmPole

end
