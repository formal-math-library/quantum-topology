/-
The theory without interaction on manifolds of dimension one.
-/
import Canon.FieldTheoryResults.BVBFV.FibreIntegral
import Canon.FieldTheoryResults.BVBFV.VertexSum
import Canon.FieldTheory.BVBFV.Collapse
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.FieldTheory.BVBFV.Product
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptyGraph
import Canon.Lemmas.FieldTheoryResults.BVBFV.FinitePoints
import Canon.Lemmas.FieldTheoryResults.BVBFV.StateFormal

/-!
# The theory without interaction

Its hidden faces vanish, its state has only the order zero in the vertices, so that it has a
value at one, and in dimension one its integrals converge.  An average over no lines restricts to
the parameters.

## Main definitions

* `FieldTheoryResults.BVBFV.FreeModel.freeFamily`: the interaction without monomials.
* `FieldTheoryResults.BVBFV.FreeModel.orderZero`: the order zero of a series functional as Laurent series.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.FreeModel

open _root_.BVBFV

/-- The theory with no monomials. -/
def freeFamily (n : ℕ) (ι : Type) (P : PolarisedManifold n) : Interaction n P.M ι where
  Monomial := Empty
  arity t := t.elim
  field t := t.elim
  coeffDegree t := t.elim
  coeff t := t.elim
  degree_eq t := t.elim
  isSmooth t := t.elim
  closed t := t.elim

instance {n : ℕ} {ι : Type} {P : PolarisedManifold n} : IsEmpty (freeFamily n ι P).Monomial :=
  inferInstanceAs (IsEmpty Empty)

section

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N)
  [IsEmpty V.Monomial]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Without monomials there are no hidden faces. -/
theorem hiddenFacesVanish [Fintype ι] [DecidableEq ι] : HiddenFacesVanish V G :=
  fun _ _ _ _ _ _ => Finset.sum_eq_zero fun τ _ => isEmptyElim (τ 0)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Without monomials there is no perturbation of the boundary operator. -/
theorem perturbative_eq_zero [Fintype ι] [T2Space N] [CompactSpace N]
    (oN : Manifold.Orientation (𝓡 n) N) (F : List (G.variables ι).Point → StateRing)
    (l : List (G.variables ι).Point) : perturbativeBoundaryOperator V G oN F l = 0 := by
  classical
  refine PowerSeries.ext fun K => ?_
  rw [perturbativeBoundaryOperator, PowerSeries.coeff_mk, map_zero]
  refine Finset.sum_eq_zero fun k' _ => ?_
  rw [show collapseTerm V G oN k' F l = 0 from Finset.sum_eq_zero fun _ _ =>
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun τ _ => isEmptyElim (τ 0), map_zero]

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

/-- Without monomials only the order zero in the vertices occurs. -/
theorem coeff_feynmanState_succ (l : List (G.variables ι).Point) (k : ℕ) :
    PowerSeries.coeff (k + 1) (feynmanState V G oM oN l) = 0 := by
  classical
  rw [coeff_feynmanState]
  exact smul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ => isEmptyElim (τ 0))

end

/-- In dimension one the integrals of the theory without interaction converge. -/
theorem feynmanStateConverges {ι : Type} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (0 + 1)) M] [IsManifold (𝓡∂ (0 + 1)) ∞ M] [T2Space M]
    [CompactSpace M] {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N]
    [IsManifold (𝓡 0) ∞ N] [T2Space N] [CompactSpace N] (V : Interaction 0 M ι)
    [IsEmpty V.Monomial] (G : GaugeData 0 M N) (oM : Manifold.Orientation (𝓡∂ (0 + 1)) M)
    (oN : Manifold.Orientation (𝓡 0) N) : FeynmanStateConverges V G oM oN := by
  intro k τ l P _
  cases k with
  | zero => exact isConfigurationIntegrable_of_dim_zero (oM := oM) (oN := oN) _
  | succ k => exact isEmptyElim (τ 0)

/-- The coefficient of no vertices, as a Laurent series. -/
def orderZero {W : GradedSpace} (F : List W.Point → StateRing) (l : List W.Point) :
    LaurentSeries ℂ :=
  ∑ e ∈ (PowerSeries.coeff 0 (F l)).coeff.support,
    HahnSeries.single e ((PowerSeries.coeff 0 (F l)).coeff e)

/-- Its coefficients are those of the coefficient of no vertices. -/
theorem coeff_orderZero {W : GradedSpace} (F : List W.Point → StateRing) (l : List W.Point)
    (e : ℤ) : (orderZero F l).coeff e = (PowerSeries.coeff 0 (F l)).coeff e := by
  rw [orderZero, HahnSeries.coeff_sum,
    Finset.sum_eq_single e (fun b _ hb => HahnSeries.coeff_single_of_ne (Ne.symm hb))
      (fun h => by simpa using Finsupp.notMem_support_iff.1 h)]
  exact HahnSeries.coeff_single_same _ _

/-- A series with only this coefficient has it as value at one. -/
theorem isValueAtOne_orderZero {W : GradedSpace.{0}} {F : List W.Point → StateRing}
    (hF : ∀ l k, PowerSeries.coeff (k + 1) (F l) = 0) : IsValueAtOne F (orderZero F) := by
  intro l e
  have hz : ∀ K, K ≠ 0 → (PowerSeries.coeff K (F l)).coeff e = 0 := fun K hK => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
    rw [hF]; rfl
  refine ⟨(Set.finite_singleton 0).subset fun K hK => by_contra fun h => hK (hz K h), ?_⟩
  rw [finsum_eq_single _ 0 hz]
  exact coeff_orderZero F l e

/-- A value at one is determined. -/
theorem isValueAtOne_unique {W : GradedSpace.{0}} {F : List W.Point → StateRing}
    {f f' : List W.Point → LaurentSeries ℂ} (h : IsValueAtOne F f) (h' : IsValueAtOne F f') :
    f = f' :=
  funext fun l => HahnSeries.ext (funext fun e => (h l e).2.trans (h' l e).2.symm)

/-- The value at one of a series starting with one and nothing else is one. -/
theorem orderZero_eq_one {W : GradedSpace.{0}} {F : List W.Point → StateRing}
    {l : List W.Point} (h : PowerSeries.coeff 0 (F l) = 1) : orderZero F l = 1 := by
  ext e
  rw [coeff_orderZero, h, HahnSeries.coeff_one]
  exact Finsupp.single_apply.trans (by simp [eq_comm])

/-- Substituting keeps a series at the order zero. -/
theorem coeff_comap_succ {W W' : GradedSpace.{0}} (L : GradedMap W' W 0)
    {F : List W.Point → StateRing} (hF : ∀ l k, PowerSeries.coeff (k + 1) (F l) = 0)
    (l : List W'.Point) (k : ℕ) : PowerSeries.coeff (k + 1) (comap L F l) = 0 := by
  rw [comap, map_list_sum, List.map_map]
  exact List.sum_eq_zero fun v hv => by
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hv
    exact hF r k

/-- The average over no lines is the restriction to the parameters. -/
theorem isSeriesExpectation_noLines (de : Fin 0 → ℤ) (q : Matrix (Fin 0) (Fin 0) ℝ)
    (W : GradedSpace.{0}) (g : List (W.prod (lineSpace de)).Point → StateRing) :
    IsSeriesExpectation de q W g fun l => g (l.map fun x => ⟨Sum.inl x.1, x.2⟩) := by
  have hc : ∀ f, seriesContraction de q W f = 0 := fun f => funext fun l => by
    simp [seriesContraction]
  have hi : ∀ {j : ℕ}, j ≠ 0 → (seriesContraction de q W)^[j] g = 0 := fun {j} hj => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [Function.iterate_succ_apply', hc]
  refine fun l K => ⟨(Set.finite_singleton 0).subset fun j hj => ?_, ?_⟩
  · by_contra h
    exact hj (by simp [hi h])
  · rw [finsum_eq_single _ 0 fun j hj => by simp [hi hj]]
    simp [hbarMonomial]

end FieldTheoryResults.BVBFV.FreeModel
