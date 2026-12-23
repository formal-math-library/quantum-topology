/-
The state without bulk vertices on lists without boundary vertices.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights

/-!
# The state without bulk vertices and without boundary vertices

Without vertices there are no insertions: on no variables the only graph is the empty one, and on
residual variables there is none.

## Main results

* `FieldTheoryResults.BVBFV.graphWeight_empty`: the weight of the empty graph is one.
* `FieldTheoryResults.BVBFV.coeff_zero_feynmanState_empty`: the value on no variables is one.
* `FieldTheoryResults.BVBFV.coeff_zero_eq_zero_of_residual`: residual variables alone have the value zero.
-/

open MeasureTheory Set
open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

/-- An integral over the configurations of no points is a value of the integrand. -/
theorem configurationIntegral_empty
    (F : (Fin 0 → M) → (Fin 0 → N) →
      (Fin (0 * (n + 1) + 0 * n) → ConfigurationVector n 0 0) → ℂ) :
    configurationIntegral oM oN F = F Fin.elim0 Fin.elim0 fun i => absurd i.2 (by simp) := by
  rw [Supplements.configurationIntegral_eq_finsum
      (Supplements.isConfigurationIntegrable_of_eq_zero (by simp) F),
    finsum_eq_single _ (Fin.elim0, Fin.elim0) fun b hb => absurd (Subsingleton.elim _ _) hb]
  have hT : configurationTarget (n := n) (M := M) (N := N) Fin.elim0 Fin.elim0 = univ :=
    eq_univ_of_forall fun u => ⟨fun v => v.elim0, fun v => v.elim0,
      Function.injective_of_subsingleton _, Function.injective_of_subsingleton _⟩
  have hF : ∀ u, configurationIntegrand oM oN F Fin.elim0 Fin.elim0 u =
      F Fin.elim0 Fin.elim0 fun i => absurd i.2 (by simp) := fun u => by
    simp only [configurationIntegrand, configurationSign, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, Complex.ofReal_one, one_mul]
    congr 1 <;> funext i
    · exact i.elim0
    · exact i.elim0
    · exact absurd i.2 (by simp)
  simp [hT, hF, Measure.real, Measure.volume_eq_prod, Measure.prod_apply, volume_pi]

variable {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- Without vertices there are no insertions. -/
theorem isEmpty_halfEdge_nil (τ : Fin 0 → V.Monomial) : IsEmpty (HalfEdge V G τ []) := ⟨by
  rintro (⟨v, -⟩ | ⟨b, -⟩)
  · exact v.elim0
  · exact Fin.elim0 (show Fin 0 from b)⟩

/-- **The weight of the empty graph is one.** -/
theorem graphWeight_empty (τ : Fin 0 → V.Monomial)
    (Γ : HalfEdge V G τ [] → HalfEdge V G τ [] ⊕ Fin ([] : List (G.variables ι).Point).length) :
    graphWeight V G oM oN τ [] Γ = 1 := by
  have hI : configurationIntegral oM oN (graphIntegrand V G τ [] Γ) = 1 := by
    refine (configurationIntegral_empty oM oN _).trans ?_
    unfold graphIntegrand
    rw [show graphFactors V G τ [] Γ Fin.elim0 Fin.elim0 = [] from rfl,
      show actionOrder V G τ [] (HalfEdge.rank Γ) = [] from rfl, List.map_nil]
    unfold wedgeValue
    rw [dif_pos (by simp [degreeSum, boundaryCount, boundaryPositions])]
    simp [sortingSign, sortingParity, parameterSign, parameterParity, wedgeList]
    rfl
  have := isEmpty_halfEdge_nil (G := G) τ
  have hb : IsEmpty (Fin (boundaryCount G ([] : List (G.variables ι).Point))) :=
    inferInstanceAs (IsEmpty (Fin 0))
  unfold graphWeight
  rw [hI]
  simp [edgeCount, hbarMonomial]

/-- **The value on no variables is one.** -/
theorem coeff_zero_feynmanState_empty :
    PowerSeries.coeff 0 (feynmanState V G oM oN []) = 1 := by
  classical
  let τ : Fin 0 → V.Monomial := Fin.elim0
  have hH := isEmpty_halfEdge_nil (G := G) τ
  rw [coeff_feynmanState, Fintype.sum_subsingleton _ τ]
  let P₀ : HalfEdge V G τ [] → HalfEdge V G τ [] ⊕ Fin ([] : List (G.variables ι).Point).length :=
    fun h => (hH.false h).elim
  have hP₀ : IsGraph V G τ [] P₀ :=
    ⟨fun h => (hH.false h).elim, fun h => (hH.false h).elim, fun a => a.elim0⟩
  rw [Finset.sum_eq_single P₀ (fun P _ hP => absurd (funext fun h => (hH.false h).elim) hP)
    fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hP₀⟩) h, graphWeight_empty]
  simp

/-- **Residual variables alone have the value zero.** -/
theorem coeff_zero_eq_zero_of_residual {l : List (G.variables ι).Point} (hl : l ≠ [])
    (hres : ∀ x ∈ l, CompositeIndex.block? x.1 = none) :
    PowerSeries.coeff 0 (feynmanState V G oM oN l) = 0 := by
  classical
  rw [coeff_feynmanState]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun P hP => ?_)
  obtain ⟨h, -, -⟩ := (Finset.mem_filter.1 hP).2.2.2 ⟨0, List.length_pos_iff.2 hl⟩
    (hres _ (List.get_mem _ _))
  rcases h with ⟨v, -⟩ | ⟨b, -⟩
  · exact v.elim0
  · have hmem : (boundaryPositions G l).get b ∈ boundaryPositions G l := List.get_mem _ b
    have hsome := (List.mem_filter.1 hmem).2
    rw [hres _ (List.get_mem _ _)] at hsome
    exact absurd hsome (by simp)

end FieldTheoryResults.BVBFV
