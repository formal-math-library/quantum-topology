/-
The differential of a function with integral values on the boundary, integrated over relative
cycles.
-/
import Canon.Lemmas.AlgebraicTopology.CoboundaryClass
import Canon.Lemmas.Geometry.Manifold.ChainStokesTop
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.RelativeCohomology.Basic.Basic
import Canon.Lemmas.RelativeCohomology.EvalChain
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Functions with integral values on the boundary

Let `f` be a smooth function on a manifold `M` with boundary, with integral values on `∂M`.  The
integral of `df` over a smooth singular chain with boundary in `∂M` is the value on this chain of a
class of `H^1(M, ∂M; ℤ)`: the class of the coboundary of an integral function equal to `f` on `∂M`.
For the coordinate of the unit interval the class has the value `1` on a path from `0` to `1`.

## Main definitions and results

* `ComparisonTheorems.FramingNumber.integralClass`: the class of a continuous function with integral
  values on a subset.
* `ComparisonTheorems.FramingNumber.chainIntegral_differential`: the integrals of the differential are the
  values of this class.
* `ComparisonTheorems.FramingNumber.intervalSimplex`: a smooth path from `0` to `1` in the unit interval.
-/

open AlgebraicTopology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.FramingNumber

section Class

variable {X : Type*} [TopologicalSpace X] {S : Set X} {f : X → ℝ} {n : X → ℤ}

/-- The coboundary of an integral function that agrees on `S` with a continuous real function is a
relative cocycle of the pair `(X, S)`. -/
theorem singularCoboundary_functionCochain_mem_of_continuous (hf : Continuous f)
    (hn : ∀ x ∈ S, f x = n x) :
    singularCoboundary ℤ X ℤ 0 (functionCochain ℤ n) ∈ relativeCocycles ℤ X ℤ S 1 := by
  refine mem_relativeCocycles_iff.2
    ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, singularCoboundary_sq_apply ℤ X ℤ 0 _⟩
  rw [← SingularSimplex.ofPath_edgePath σ, singularCoboundary_zero_ofPath, functionCochain_vertexAt,
    functionCochain_vertexAt, sub_eq_zero]
  have hc : Continuous fun s => n (SingularSimplex.toMap σ s) :=
    Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 <|
      (hf.comp (SingularSimplex.toMap σ).continuous).congr fun s => hn _ (hσ s)
  exact PreconnectedSpace.constant inferInstance hc

/-- The class in `H^1(X, S; ℤ)` of a continuous real function with the integral values `n` on `S`:
it is represented by the coboundary of `n`. -/
def integralClass (hf : Continuous f) (hn : ∀ x ∈ S, f x = n x) : relativeCohomology ℤ X ℤ S 1 :=
  Submodule.Quotient.mk ⟨_, singularCoboundary_functionCochain_mem_of_continuous hf hn⟩

/-- On a chain of `S` of dimension zero the real function and the integral function have the same
value. -/
theorem linearCombination_functionCochain_eq (hn : ∀ x ∈ S, f x = n x) {c : singularChain X 0}
    (hc : c ∈ singularChainsIn X S 0) :
    Finsupp.linearCombination ℤ (functionCochain ℝ f) c =
      (Finsupp.linearCombination ℤ (functionCochain ℤ n) c : ℝ) := by
  obtain ⟨d, rfl⟩ := hc
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => simp only [map_add, hd, he, Int.cast_add]
  | single σ m =>
    simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.linearCombination_single, zsmul_eq_mul, smul_eq_mul, Int.cast_mul]
    exact congrArg _ (hn _ (Subtype.property _))

end Class

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {f : M → ℝ} {n : M → ℤ}

omit [IsManifold I ∞ M] in
/-- The integral of a function over a smooth chain of dimension zero is the value of its cochain. -/
theorem chainIntegral_functionForm (f : M → ℝ) (c : SmoothSimplex I M 0 →₀ ℤ) :
    chainIntegral I (functionForm I f) c =
      Finsupp.linearCombination ℤ (functionCochain ℝ f) (toSingularChain 0 c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, hc, hd]
  | single σ m =>
    rw [toSingularChain_single, Finsupp.linearCombination_single, chainIntegral_single,
      SmoothSimplex.integral_zero_form, zsmul_eq_mul]
    have h : σ.affine I 0 = σ.1 default := by
      rw [SmoothSimplex.affine, dif_pos ⟨fun j => j.elim0, by simp⟩]
      exact congrArg σ.1 (Subsingleton.elim _ _)
    refine congrArg ((m : ℝ) * ·) ?_
    change f (σ.affine I 0) = f _
    rw [h]
    exact congrArg f (σ.toSingular_apply default).symm

/-- **The integral of `df` over a smooth chain with boundary in `∂M`** is the value on it of the
class of `f`, for a smooth function `f` with integral values on `∂M`. -/
theorem chainIntegral_differential (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hn : ∀ x ∈ I.boundary M, f x = n x) (z : SmoothSimplex I M 1 →₀ ℤ)
    (hz : singularChainBoundary M 1 (toSingularChain 1 z) ∈
      singularChainsIn M (I.boundary M) (1 - 1)) :
    chainIntegral I (differential I f) z = relativeCohomology.evalChain ℤ ℤ
      (toSingularChain 1 z) hz (integralClass hf.continuous hn) := by
  rw [differential, chainIntegral_extDeriv (isSmoothForm_functionForm hf),
    chainIntegral_functionForm, ← singularChainBoundary_toSingularChain,
    linearCombination_functionCochain_eq hn hz, integralClass, relativeCohomology.evalChain_mk,
    linearCombination_singularCoboundary_eq]

/-! ### The unit interval -/

/-- A smooth singular simplex of the unit interval that goes from `0` to `1`. -/
def intervalSimplex : SmoothSimplex (𝓡∂ 1) unitInterval 1 :=
  ⟨fun t => ⟨Real.smoothTransition (t.1 1), Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩, Set.univ,
    fun t => ⟨Real.smoothTransition (t 1), Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩, isOpen_univ, Set.subset_univ _, by
      have h : ContDiff ℝ ∞ fun t : Fin 2 → ℝ => Real.smoothTransition (t 1) :=
        Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 1)
      exact (contMDiff_iff_comp_subtypeVal_Icc.2
        ⟨h.continuous.subtype_mk _, h.contMDiff⟩).contMDiffOn, fun _ => rfl⟩

/-- The faces of the simplex from `0` to `1` are the two ends of the interval. -/
theorem intervalSimplex_comap_apply (i : Fin 2) (t : stdSimplex ℝ (Fin 1)) :
    (intervalSimplex.comap i.succAbove).1 t = if i = 0 then 1 else 0 := by
  have ht : t.1 0 = 1 := by simpa using t.2.2
  have h : (stdSimplex.map i.succAbove t).1 1 = if i = 0 then 1 else 0 := by
    show FunOnFinite.linearMap ℝ ℝ i.succAbove t.1 1 = _
    fin_cases i
    · simp [FunOnFinite.linearMap_apply_apply, ht, Finset.filter_singleton]
    · simp [FunOnFinite.linearMap_apply_apply]
  refine Subtype.ext ?_
  change Real.smoothTransition ((stdSimplex.map i.succAbove t).1 1) = _
  rw [h]
  split_ifs <;> simp

/-- The boundary of the simplex from `0` to `1` lies in the boundary of the interval. -/
theorem boundary_intervalSimplex_mem :
    singularChainBoundary unitInterval 1 (toSingularChain 1 (Finsupp.single intervalSimplex 1)) ∈
      singularChainsIn unitInterval ((𝓡∂ 1).boundary unitInterval) (1 - 1) := by
  rw [singularChainBoundary_toSingularChain, chainBoundary_single, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul, toSingularChain_single]
  refine Submodule.smul_mem _ _ (single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) _)
  rw [boundary_Icc]
  have h : SingularSimplex.toMap (intervalSimplex.comap i.succAbove).toSingular t =
      if i = 0 then 1 else 0 :=
    (SmoothSimplex.toSingular_apply _ t).trans (intervalSimplex_comap_apply i t)
  rw [h]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The coordinate of the unit interval is integral on the boundary. -/
theorem coe_eq_of_mem_boundary :
    ∀ x ∈ (𝓡∂ 1).boundary unitInterval, (x : ℝ) = (if x = 1 then 1 else 0 : ℤ) := by
  rw [boundary_Icc]
  rintro x (rfl | rfl)
  · rw [if_neg (show (⊥ : unitInterval) ≠ 1 from zero_ne_one), Int.cast_zero]
    rfl
  · rw [if_pos (show (⊤ : unitInterval) = 1 from rfl), Int.cast_one]
    rfl

/-- The integral of `dt` over the simplex from `0` to `1` is one. -/
theorem chainIntegral_intervalSimplex :
    chainIntegral (𝓡∂ 1) (differential (𝓡∂ 1) ((↑) : unitInterval → ℝ))
      (Finsupp.single intervalSimplex 1) = 1 := by
  rw [differential, chainIntegral_extDeriv (isSmoothForm_functionForm contMDiff_subtypeVal_Icc),
    chainIntegral_functionForm, chainBoundary_single, map_sum, map_sum, Fin.sum_univ_two]
  simp only [map_smul, toSingularChain_single, Finsupp.linearCombination_single]
  have h (i : Fin 2) : functionCochain ℝ ((↑) : unitInterval → ℝ)
      (intervalSimplex.comap i.succAbove).toSingular = if i = 0 then 1 else 0 := by
    refine (congrArg Subtype.val ((SmoothSimplex.toSingular_apply _ default).trans
      (intervalSimplex_comap_apply i default))).trans ?_
    split_ifs <;> rfl
  rw [h, h]
  simp

end ComparisonTheorems.FramingNumber
