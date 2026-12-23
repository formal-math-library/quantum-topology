/-
Configurations of points of a finite boundary of dimension zero.
-/
import Canon.FieldTheory.BVBFV.CompositeFields
import Canon.Lemmas.FieldTheory.BVBFV.ConfigurationForm
import Canon.Lemmas.FieldTheory.BVBFV.PointPowerIntegral

/-!
# Fields and configurations on finitely many points

On a finite manifold of dimension zero the integral over configurations of distinct points is the
signed sum of the values, and a field is the combination of the fields supported on one point.

## Main definitions

* `FieldTheoryResults.BVBFV.pointField`: the function that is one at a point.

## Main results

* `FieldTheoryResults.BVBFV.configurationIntegral_eq_sum_injective`: the sum formula.
* `FieldTheoryResults.BVBFV.isConfigurationIntegrable_of_dim_zero`: every form is integrable.
* `FieldTheoryResults.BVBFV.sum_pointField`: the expansion of a field.
-/

open MeasureTheory Module Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (0 + 1)) M]
  [IsManifold (𝓡∂ (0 + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N]
  [IsManifold (𝓡 0) ∞ N] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (0 + 1)) M) (oN : Manifold.Orientation (𝓡 0) N)

omit [IsManifold (𝓡 0) ∞ N] [T2Space N] [CompactSpace N] in
/-- The inverse of the chart at a point of a manifold of dimension zero has only that value. -/
theorem extChartAt_symm_of_dim_zero (c : N) (z : EuclideanSpace ℝ (Fin 0)) :
    (extChartAt (𝓡 0) c).symm z = c := by
  rw [Subsingleton.elim z (extChartAt (𝓡 0) c c)]
  exact (extChartAt (𝓡 0) c).left_inv (mem_extChartAt_source c)

/-- On a manifold of dimension zero every form on configurations is integrable. -/
theorem isConfigurationIntegrable_of_dim_zero {m : ℕ}
    (F : (Fin 0 → M) → (Fin m → N) →
      (Fin (0 * (0 + 1) + m * 0) → ConfigurationVector 0 0 m) → ℂ) :
    IsConfigurationIntegrable oM oN F :=
  Supplements.isConfigurationIntegrable_of_eq_zero (by simp) F

/-- The integral over configurations of distinct points of a finite manifold of dimension zero is
the signed sum over injective tuples. -/
theorem configurationIntegral_eq_sum_injective [Fintype N] [DecidableEq N] {m : ℕ}
    (F : (Fin 0 → M) → (Fin m → N) →
      (Fin (0 * (0 + 1) + m * 0) → ConfigurationVector 0 0 m) → ℂ) :
    configurationIntegral oM oN F =
      ∑ e : Fin m → N, if Function.Injective e then
        ((∏ v, pointSign oN (e v) : ℝ) : ℂ) * F Fin.elim0 e 0 else 0 := by
  have key := finsum_setIntegral_powers_of_dim_zero oM oN
    (fun x y w => if Function.Injective y then F x y w else 0)
  simp only [mul_ite, mul_zero] at key
  rw [← key, Supplements.configurationIntegral_eq_finsum
    (isConfigurationIntegrable_of_dim_zero oM oN F)]
  refine finsum_congr fun ce => ?_
  have hinj : ∀ u : (Fin 0 → EuclideanSpace ℝ (Fin (0 + 1))) × (Fin m → EuclideanSpace ℝ (Fin 0)),
      (fun v => (extChartAt (𝓡 0) (ce.2 v)).symm (u.2 v)) = ce.2 :=
    fun u => funext fun v => extChartAt_symm_of_dim_zero _ _
  by_cases he : Function.Injective ce.2
  · rw [show configurationTarget (n := 0) ce.1 ce.2 =
      {u | ∀ v, u.2 v ∈ (extChartAt (𝓡 0) (ce.2 v)).target} from
        Set.ext fun u => ⟨fun h => h.2.1, fun h => ⟨fun v => v.elim0, h,
          Function.injective_of_subsingleton _, by rw [hinj]; exact he⟩⟩]
    refine setIntegral_congr_fun ?_ fun u _ => ?_
    · exact MeasurableSet.congr MeasurableSet.univ (Set.ext fun u => iff_of_true (mem_univ _)
        fun v => Subsingleton.elim (extChartAt (𝓡 0) (ce.2 v) (ce.2 v)) (u.2 v) ▸
          mem_extChartAt_target (ce.2 v))
    · simp only [configurationIntegrand, hinj, he, if_true]
  · rw [show configurationTarget (n := 0) ce.1 ce.2 = ∅ from
      eq_empty_of_forall_notMem fun u hu => he (hinj u ▸ hu.2.2.2)]
    simp only [configurationIntegrand, hinj, he, if_false, mul_zero, integral_zero,
      setIntegral_empty]

/-- A product of forms without vectors starts with the value of its first factor. -/
theorem wedgeValue_cons_no_vectors {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℕ}
    (g : V [⋀^Fin p]→L[ℝ] ℝ) (l : List (HomForm V)) (w : Fin 0 → V) :
    wedgeValue (⟨p, g⟩ :: l) w = g (fun _ => 0) * wedgeValue l w := by
  rcases p with _ | p
  · rw [wedgeValue_cons_scalar]
    exact congrArg (· * _) (congrArg g (funext fun a => a.elim0))
  · rw [wedgeValue_of_degreeSum_ne (by simp [degreeSum]),
      g.map_coord_zero (0 : Fin (p + 1)) rfl, zero_mul]

/-- The empty product of forms is one. -/
theorem wedgeValue_nil_no_vectors {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : Fin 0 → V) : wedgeValue ([] : List (HomForm V)) w = 1 :=
  rfl

open Classical in
/-- The function that is one at `z` and zero elsewhere, as a field of degree zero on a part `s` of
the points, zero if `z` is not in `s`. -/
def pointField [DiscreteTopology N] (s : Set N) (z : N) : sideForms 0 N s 0 :=
  ⟨fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 0) y) (Fin 0)
      (if y = z ∧ z ∈ s then 1 else 0),
    fun x => contDiffOn_const.congr fun u _ => congrArg _ (Subsingleton.elim u 0),
    fun y hy => by
      ext v
      exact (if_neg fun h : y = z ∧ z ∈ s => hy (h.1 ▸ h.2)).trans rfl⟩

/-- The value of a field of degree zero at a point. -/
def pointValue {s : Set N} (z : N) : sideForms 0 N s 0 →ₗ[ℝ] ℝ where
  toFun β := β.1 z fun _ => 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [T2Space N] [CompactSpace N] in
/-- The point field at `z` is one at `z` if this lies in the part, and zero at the other points. -/
theorem pointValue_pointField [DiscreteTopology N] (s : Set N) (y z : N)
    [Decidable (y = z ∧ z ∈ s)] :
    pointValue y (pointField s z) = if y = z ∧ z ∈ s then 1 else 0 := by
  rw [pointValue, LinearMap.coe_mk, AddHom.coe_mk, pointField]
  simp only [ContinuousAlternatingMap.constOfIsEmpty_apply]
  congr

omit [T2Space N] [CompactSpace N] in
/-- A field off the part vanishes. -/
theorem pointValue_eq_zero {s : Set N} {z : N} (hz : z ∉ s) (β : sideForms 0 N s 0) :
    pointValue z β = 0 := by
  show β.1 z (fun _ => 0) = 0
  rw [β.2.2 z hz]
  rfl

omit [T2Space N] [CompactSpace N] in
/-- A field is the combination of the point fields with its values. -/
theorem sum_pointField [DiscreteTopology N] [Fintype N] {s : Set N} (β : sideForms 0 N s 0) :
    β = ∑ z, pointValue z β • pointField s z := by
  classical
  refine Subtype.ext (funext fun y => ContinuousAlternatingMap.ext fun w => ?_)
  obtain rfl : w = fun _ => 0 := funext fun a => a.elim0
  show pointValue y β = pointValue y (∑ z, pointValue z β • pointField s z)
  simp only [map_sum, map_smul, smul_eq_mul, pointValue_pointField]
  rw [Finset.sum_eq_single y (fun z _ hz => by simp [Ne.symm hz]) (fun h => absurd (Finset.mem_univ y) h)]
  by_cases hy : y ∈ s
  · simp [hy]
  · simp [hy, pointValue_eq_zero hy β]

end FieldTheoryResults.BVBFV

end
