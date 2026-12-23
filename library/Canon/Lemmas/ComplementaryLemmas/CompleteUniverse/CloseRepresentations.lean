import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Orthogonal representations of a compact group that are close are isomorphic

Two continuous orthogonal representations of a compact group on `ℝⁿ` whose operators differ by less
than `1` in norm are conjugate: the average of `ρ(g) σ(g)⁻¹` intertwines them and is close to the
identity. So a compact second countable group has only countably many orthogonal representations
up to isomorphism.
-/

universe u

open MeasureTheory TopologicalSpace

noncomputable section

namespace ComplementaryLemmas.CompleteUniverse

/-- Euclidean `n`-space. -/
abbrev Coord (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

variable {G : Type u} [Group G] [TopologicalSpace G] {n : ℕ}

/-- A continuous orthogonal representation of `G` on `ℝⁿ`. -/
structure OrthogonalRep (G : Type u) [Group G] [TopologicalSpace G] (n : ℕ) where
  /-- The operators. -/
  act : G →* (Coord n ≃ₗᵢ[ℝ] Coord n)
  /-- The action is continuous. -/
  continuous_act : ∀ v, Continuous fun g => act g v

/-- The operators of a representation, as a continuous map for the operator norm. -/
def OrthogonalRep.toEnd (ρ : OrthogonalRep G n) : C(G, Coord n →L[ℝ] Coord n) :=
  ⟨fun g => (ρ.act g).toContinuousLinearEquiv.toContinuousLinearMap,
    continuous_clm_apply.2 ρ.continuous_act⟩

theorem OrthogonalRep.toEnd_mul (ρ : OrthogonalRep G n) (g h : G) :
    ρ.toEnd (g * h) = ρ.toEnd g * ρ.toEnd h := by
  ext1 v
  change ρ.act (g * h) v = ρ.act g (ρ.act h v)
  rw [map_mul]
  rfl

theorem OrthogonalRep.toEnd_one (ρ : OrthogonalRep G n) : ρ.toEnd 1 = 1 := by
  ext1 v
  change ρ.act 1 v = v
  rw [map_one]
  rfl

theorem OrthogonalRep.norm_toEnd_le (ρ : OrthogonalRep G n) (g : G) : ‖ρ.toEnd g‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    exact ((ρ.act g).norm_map v).le

/-- Two orthogonal representations of a compact group whose operators differ by less than `1` are
isomorphic: the average of `ρ(g) σ(g)⁻¹` is an invertible intertwiner. -/
theorem OrthogonalRep.exists_intertwiner [IsTopologicalGroup G] [CompactSpace G]
    (ρ σ : OrthogonalRep G n) (h : dist ρ.toEnd σ.toEnd < 1) :
    ∃ A : (Coord n →L[ℝ] Coord n)ˣ, ∀ g, ρ.toEnd g * A = A * σ.toEnd g := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haarMeasure ⊤
  have hμ : IsProbabilityMeasure μ := ⟨by
    have := Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts G))
    simpa only [PositiveCompacts.coe_top] using this⟩
  -- the averaged operator
  let F : G → (Coord n →L[ℝ] Coord n) := fun g => ρ.toEnd g * σ.toEnd g⁻¹
  have hF : Continuous F := ρ.toEnd.continuous.mul (σ.toEnd.continuous.comp continuous_inv)
  have hFi : Integrable F μ := hF.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace F)
  let A : Coord n →L[ℝ] Coord n := ∫ g, F g ∂μ
  have hA : ‖1 - A‖ < 1 := by
    have h1 : (1 : Coord n →L[ℝ] Coord n) - A = ∫ g, (1 - F g) ∂μ := by
      rw [integral_sub (integrable_const _) hFi, integral_const, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_smul]
    rw [h1]
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C := dist ρ.toEnd σ.toEnd)
      (.of_forall fun g => ?_)) ?_
    · have h2 : 1 - F g = (σ.toEnd g - ρ.toEnd g) * σ.toEnd g⁻¹ := by
        rw [sub_mul, ← σ.toEnd_mul, mul_inv_cancel, σ.toEnd_one]
      rw [h2]
      calc ‖(σ.toEnd g - ρ.toEnd g) * σ.toEnd g⁻¹‖
          ≤ ‖σ.toEnd g - ρ.toEnd g‖ * ‖σ.toEnd g⁻¹‖ := norm_mul_le _ _
        _ ≤ dist ρ.toEnd σ.toEnd * 1 := by
          refine mul_le_mul ?_ (σ.norm_toEnd_le _) (norm_nonneg _) dist_nonneg
          rw [← dist_eq_norm, dist_comm]
          exact ContinuousMap.dist_apply_le_dist g
        _ = _ := mul_one _
    · rwa [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one]
  let B : (Coord n →L[ℝ] Coord n)ˣ := Units.oneSub (1 - A) hA
  have hB : (B : Coord n →L[ℝ] Coord n) = A := by
    change 1 - (1 - A) = A
    rw [sub_sub_cancel]
  refine ⟨B, fun k => ?_⟩
  rw [hB]
  have h3 : ρ.toEnd k * A * σ.toEnd k⁻¹ = A := by
    let L : (Coord n →L[ℝ] Coord n) →L[ℝ] (Coord n →L[ℝ] Coord n) :=
      ((ContinuousLinearMap.compL ℝ (Coord n) (Coord n) (Coord n)).flip (σ.toEnd k⁻¹)).comp
        (ContinuousLinearMap.compL ℝ (Coord n) (Coord n) (Coord n) (ρ.toEnd k))
    change L (∫ g, F g ∂μ) = ∫ g, F g ∂μ
    rw [← L.integral_comp_comm hFi, ← integral_mul_left_eq_self F k]
    refine integral_congr_ae (.of_forall fun g => ?_)
    change ρ.toEnd k * (ρ.toEnd g * σ.toEnd g⁻¹) * σ.toEnd k⁻¹ =
      ρ.toEnd (k * g) * σ.toEnd (k * g)⁻¹
    rw [ρ.toEnd_mul, mul_inv_rev, σ.toEnd_mul]
    simp only [mul_assoc]
  calc ρ.toEnd k * A = ρ.toEnd k * A * (σ.toEnd k⁻¹ * σ.toEnd k) := by
        rw [← σ.toEnd_mul, inv_mul_cancel, σ.toEnd_one, mul_one]
    _ = A * σ.toEnd k := by rw [← mul_assoc, h3]

/-- A compact second countable group has, for each `n`, countably many orthogonal representations
on `ℝⁿ` such that every other one is isomorphic to one of them. -/
theorem OrthogonalRep.exists_countable [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] (n : ℕ) :
    ∃ S : Set (OrthogonalRep G n), S.Countable ∧ ∀ ρ : OrthogonalRep G n, ∃ σ ∈ S,
      ∃ A : (Coord n →L[ℝ] Coord n)ˣ, ∀ g, ρ.toEnd g * A = A * σ.toEnd g := by
  obtain ⟨D, hDc, hD⟩ := exists_countable_dense (Set.range (OrthogonalRep.toEnd (G := G) (n := n)))
  refine ⟨(fun x => x.2.choose) '' D, hDc.image _, fun ρ => ?_⟩
  obtain ⟨x, hx, hd⟩ := hD.exists_mem_open
    (U := {x | dist ρ.toEnd x.1 < 1})
    (isOpen_lt (continuous_const.dist continuous_subtype_val) continuous_const)
    ⟨⟨ρ.toEnd, ρ, rfl⟩, by rw [Set.mem_ofPred_eq, dist_self]; exact one_pos⟩
  refine ⟨x.2.choose, ⟨x, hx, rfl⟩, ρ.exists_intertwiner x.2.choose ?_⟩
  rw [x.2.choose_spec]
  exact hd

end ComplementaryLemmas.CompleteUniverse
