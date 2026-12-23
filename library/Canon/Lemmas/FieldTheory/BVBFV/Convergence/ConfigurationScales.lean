/-
The scales of configurations of points of a half space and of its boundary.
-/
import Canon.FieldTheory.BVBFV.ConfigurationIntegral
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.LinearScales
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Scales of configurations

Configurations of `k` points of a half space and `m` points of its boundary hyperplane are given
by their coordinates, a boundary point by the horizontal ones, and are divided into clusters.
The functionals which carry the scales are the coordinates, with weight one, the heights of the
bulk points, and the coordinates of the differences inside each cluster, with the separation as
weight.  A form of top degree bounded on velocities which are tame for all pairs of a cluster is
bounded by a locally integrable function.

* `BVBFV.configurationPosition`: the position of a point as a linear map.
* `BVBFV.configurationBasis`: the standard basis.
* `BVBFV.exists_configurationBound`: the bound.
-/

open MeasureTheory Module Set Function
open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

variable {n k m : ℕ}

/-- The position of a point of a configuration, a boundary point lying in the hyperplane. -/
def configurationPosition :
    Fin k ⊕ Fin m → ConfigurationVector n k m →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))
  | Sum.inl v => (ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _)
  | Sum.inr b => (horizontalLift n).comp
      ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _))

theorem configurationPosition_inl (v : Fin k) (w : ConfigurationVector n k m) :
    configurationPosition (Sum.inl v) w = w.1 v :=
  rfl

theorem configurationPosition_inr (b : Fin m) (w : ConfigurationVector n k m) :
    configurationPosition (Sum.inr b) w = horizontalLift n (w.2 b) :=
  rfl

variable (n k m) in
/-- The standard basis of the coordinates of configurations, numbered factor by factor. -/
def configurationBasis : Basis (Fin (k * (n + 1) + m * n)) ℝ (ConfigurationVector n k m) :=
  (((Pi.basis fun _ : Fin k => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis).reindex
        (Equiv.sigmaEquivProd _ _)).prod
      ((Pi.basis fun _ : Fin m => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).reindex
        (Equiv.sigmaEquivProd _ _))).reindex (coordinateIndex n k m).symm

theorem configurationBasis_apply (i : Fin (k * (n + 1) + m * n)) :
    configurationBasis n k m i =
      match coordinateIndex n k m i with
      | Sum.inl (v, a) => (Pi.single v (EuclideanSpace.single a 1), 0)
      | Sum.inr (v, a) => (0, Pi.single v (EuclideanSpace.single a 1)) := by
  rw [configurationBasis, Basis.reindex_apply, Equiv.symm_symm]
  rcases coordinateIndex n k m i with ⟨v, a⟩ | ⟨v, a⟩ <;>
    simp [Basis.prod_apply]

/-- Lebesgue measure on configurations is a Haar measure. -/
theorem isAddHaarMeasure_volume_configurationVector :
    (volume : Measure (ConfigurationVector n k m)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin k → EuclideanSpace ℝ (Fin (n + 1))))
    (volume : Measure (Fin m → EuclideanSpace ℝ (Fin n)))

variable {α : Type*} (cl : Fin k ⊕ Fin m → α)

/-- The pairs of distinct points of one cluster. -/
abbrev ClusterPair : Type :=
  {pq : (Fin k ⊕ Fin m) × (Fin k ⊕ Fin m) // cl pq.1 = cl pq.2 ∧ pq.1 ≠ pq.2}

/-- The height of a bulk point. -/
def bulkHeight (v : Fin k) : ConfigurationVector n k m →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin (n + 1))).comp (configurationPosition (Sum.inl v))

/-- The separation of a pair of a cluster. -/
def clusterSeparation (pq : ClusterPair cl) :
    ConfigurationVector n k m →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  configurationPosition pq.1.2 - configurationPosition pq.1.1

/-- The configurations of positive heights and distinct points in each cluster. -/
def IsSeparated (w : ConfigurationVector n k m) : Prop :=
  (∀ v, 0 < w.1 v 0) ∧ ∀ p q, cl p = cl q → p ≠ q →
    configurationPosition p w ≠ configurationPosition q w

variable {cl}

/-- A vector respecting the heights and separations is tame for every pair of a cluster. -/
theorem exists_tame_of_isLinearScaleTame (C : ℝ) :
    ∃ C' : ℝ, ∀ w : ConfigurationVector n k m, IsSeparated cl w → ∀ x,
      IsLinearScaleTame bulkHeight (clusterSeparation cl) C w x →
      ‖x‖ ≤ C' ∧ ∀ p q, cl p = cl q → p ≠ q →
        IsPairTame C' (configurationPosition p w) (configurationPosition q w)
          (configurationPosition p x, configurationPosition q x) := by
  let K : ℝ := 1 + ∑ p : Fin k ⊕ Fin m, ‖configurationPosition (n := n) p‖
  have hK : ∀ p : Fin k ⊕ Fin m, ‖configurationPosition (n := n) p‖ ≤ K := fun p =>
    (Finset.single_le_sum (fun q _ => norm_nonneg (configurationPosition (n := n) q))
      (Finset.mem_univ p)).trans (le_add_of_nonneg_left zero_le_one)
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨K * C, fun w hw x hx => ?_⟩
  obtain ⟨hn, σ, lam, hlam, hlamσ, hH, hD⟩ := hx
  have hC : 0 ≤ C := (norm_nonneg _).trans hn
  have hCK : C ≤ K * C := le_mul_of_one_le_left hC hK1
  refine ⟨hn.trans hCK, fun p q hpq hne => ⟨((configurationPosition p).le_opNorm x).trans
    (mul_le_mul (hK p) hn (norm_nonneg _) (zero_le_one.trans hK1)), σ, lam, hlam,
    hlamσ.trans hCK, fun h => ?_, fun h => ?_,
    (hD ⟨(p, q), hpq, hne⟩).1, fun h => ?_⟩⟩
  · dsimp only
    rcases p with v | b
    · exact (hH v).1 h
    · simp [configurationPosition_inr, horizontalLift_apply_zero]
  · dsimp only
    rcases p with v | b
    · have hle := mul_le_mul_of_nonneg_right hCK (hw.1 v).le
      exact ⟨((hH v).2 h).1.trans hle, ((hH v).2 h).2.trans hle⟩
    · simp only [configurationPosition_inr, horizontalLift_apply_zero, abs_zero, mul_zero,
        le_refl, true_and] at h ⊢
      exact mul_nonpos_of_nonneg_of_nonpos hlam h.le
  · dsimp only
    have h1 := (hD ⟨(p, q), hpq, hne⟩).2 h
    have hle := mul_le_mul_of_nonneg_right hCK
      (norm_nonneg (EuclideanSpace.equiv (Fin (n + 1)) ℝ
        (configurationPosition q w - configurationPosition p w)))
    exact ⟨h1.1.trans hle, h1.2.trans hle⟩

variable (cl)

/-- A form of top degree bounded on tame velocities is bounded by a locally integrable
function. -/
theorem exists_configurationBound :
    ∃ (C : ℝ) (g : ConfigurationVector n k m → ℝ),
      (∀ S : Set (ConfigurationVector n k m), Bornology.IsBounded S → IntegrableOn g S) ∧
      ∀ w, IsSeparated cl w →
        ∀ (Ω : ConfigurationVector n k m [⋀^Fin (k * (n + 1) + m * n)]→ₗ[ℝ] ℝ) (M : ℝ),
          (∀ x : Fin (k * (n + 1) + m * n) → ConfigurationVector n k m,
            (∀ i, ‖x i‖ ≤ C ∧ ∀ p q, cl p = cl q → p ≠ q →
              IsPairTame C (configurationPosition p w) (configurationPosition q w)
                (configurationPosition p (x i), configurationPosition q (x i))) → |Ω x| ≤ M) →
          |Ω (configurationBasis n k m)| ≤ M * g w := by
  classical
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k) (m := m)
  obtain ⟨C₀, g, hg, hbound⟩ := exists_linearScaleBound (bulkHeight (n := n) (k := k) (m := m))
    (clusterSeparation cl) volume (configurationBasis n k m)
  obtain ⟨C, hC⟩ := exists_tame_of_isLinearScaleTame (n := n) (cl := cl) C₀
  exact ⟨C, g, hg, fun w hw Ω M hΩ => hbound w hw.1
    (fun pq => sub_ne_zero.2 (hw.2 _ _ pq.2.1 pq.2.2).symm) Ω M
    fun x hx => hΩ x fun i => hC w hw (x i) (hx i)⟩

end BVBFV
