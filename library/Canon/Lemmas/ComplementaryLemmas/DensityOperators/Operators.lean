/-
Functions and constant vector fields, as differential operators acting on densities.
-/
import Canon.Lemmas.ComplementaryLemmas.DensityOperators.Transposition

/-!
# Functions and constant vector fields act on densities

Real analytic functions and the constant vector fields of a chart, as differential operators, with
their action on densities.
-/

universe u

open scoped Manifold Topology ContDiff
open TopologicalSpace Set Module MulOpposite

noncomputable section

namespace ComplementaryLemmas.DensityOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ω M] [I.Boundaryless]

/-- The multiplication by a real analytic function, as a differential operator. -/
def functionOperator (U : Opens M) :
    realAnalyticSubalgebra I M U →ₐ[ℂ] differentialOperatorSections I M U :=
  (mulEndo I U).codRestrict _ fun a _ hx =>
    ⟨U, hx, fun _ _ hU =>
      Algebra.subset_adjoin (Or.inl ⟨realAnalyticRestrict hU a, fun _ _ => rfl⟩)⟩

/-- The derivative in a constant direction of a chart, as a differential operator. -/
def constantField (p : M) {U : Opens M} (hU : (U : Set M) ⊆ (chartAt H p).source) (v : E) :
    differentialOperatorSections I M U :=
  ⟨⟨fun V => (partialDeriv I p ((SetLike.coe_subset_coe.2 V.2).trans hU) v).toLinearMap,
    fun V _ h f => partialDeriv_restrict I p ((SetLike.coe_subset_coe.2 V.2).trans hU) h v f⟩,
    fun _ hx => ⟨U, hx, fun W _ hW => Algebra.subset_adjoin (Or.inr fun V f g => by
      change partialDeriv I p ((SetLike.coe_subset_coe.2 (V.2.trans hW)).trans hU) v (f * g) =
        f * partialDeriv I p ((SetLike.coe_subset_coe.2 (V.2.trans hW)).trans hU) v g +
          partialDeriv I p ((SetLike.coe_subset_coe.2 (V.2.trans hW)).trans hU) v f * g
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g])⟩⟩

/-- A function acts on densities by multiplication. -/
theorem transpose_functionOperator {U : Opens M} (a : realAnalyticSubalgebra I M U)
    (s : densitySections I M U) :
    (transpose I U (functionOperator I U a)).unop.1 ⟨U, le_rfl⟩ s = a • s :=
  transpose_apply_of_eq_mul I (P := functionOperator I U a) (a := a) rfl ⟨U, le_rfl⟩ s

/-- A directional derivative is a combination of the partial derivatives. -/
theorem partialDeriv_eq_sum (p : M) {V : Opens M} (hV : (V : Set M) ⊆ (chartAt H p).source) (v : E)
    (f : realAnalyticSubalgebra I M V) :
    partialDeriv I p hV v f = ∑ i, (((finBasis ℝ E).repr v i : ℝ) : ℂ) • coordDeriv I p hV i f :=
  Subtype.ext (funext fun y => by
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    conv_lhs => rw [partialDeriv_apply, ← (finBasis ℝ E).sum_repr v, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (Complex.real_smul.trans rfl))

/-- A constant vector field of a chart acts on a density by minus the derivative of its
coefficient. -/
theorem chartCoeff_transpose_constantField (p : M) {U : Opens M}
    (hU : (U : Set M) ⊆ (chartAt H p).source) (v : E) (s : densitySections I M U) :
    chartCoeff I p hU ((transpose I U (constantField I p hU v)).unop.1 ⟨U, le_rfl⟩ s) =
      -partialDeriv I p hU v (chartCoeff I p hU s) := by
  let c (i : Fin (finrank ℝ E)) : ℂ := ((finBasis ℝ E).repr v i : ℝ)
  have h1 : ((constantField I p hU v).1, ∑ i, c i • derivDensity I p hU i) =
      ∑ i, c i • (derivEndo I p hU i, derivDensity I p hU i) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      refine Subtype.ext (funext fun V => LinearMap.ext fun f => ?_)
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, LinearMap.sum_apply]
      exact partialDeriv_eq_sum I p ((SetLike.coe_subset_coe.2 V.2).trans hU) v f
    · rw [Prod.snd_sum]
      rfl
  have h2 : IsTransposed I ((constantField I p hU v).1, ∑ i, c i • derivDensity I p hU i) := by
    rw [h1]
    exact isTransposed_of_mem I hU (sum_mem fun i _ => (chartPairs I p hU).smul_mem
      (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)) (c i))
  have h3 : (∑ i, c i • derivDensity I p hU i).unop.1 ⟨U, le_rfl⟩ s =
      ∑ i, c i • transposeDeriv I p hU i s := by
    rw [Finset.unop_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, LinearMap.sum_apply]
    rfl
  have h4 (b : ℂ) (t : densitySections I M U) :
      chartCoeff I p hU (b • t) = b • chartCoeff I p hU t :=
    ((chartCoeff I p hU).toLinearMap.restrictScalars ℂ).map_smul b t
  rw [transpose_eq I h2, h3, map_sum, partialDeriv_eq_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [h4, chartCoeff_transposeDeriv, smul_neg]

end ComplementaryLemmas.DensityOperators
