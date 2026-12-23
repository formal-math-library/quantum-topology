/-
Bounds of factors in straight coordinates on velocities respecting the scales of their clusters.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterExtension
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ScaledDomination

/-!
# Factors in straight coordinates on tame velocities

On a compact set of straight coordinates on which points read in different charts stay apart, a
regular factor at configurations of distinct points off the boundary is bounded on the velocities
which respect the scales of the points read in one chart.

* `BVBFV.exists_straightValue_bound`: the bound of one factor.
* `BVBFV.exists_straightValue_uniform_bound`: one bound for finitely many factors.
-/

open Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} {P : PolarisedManifold n} {x₀ : Fin k → P.M} {y₀ : Fin m → P.N}
  {G : GaugeData n P.M P.N} {K : Set (ConfigurationVector n k m)}

/-- **A regular factor is bounded on tame velocities**, over the configurations of distinct points
off the boundary in a compact set on which points read in different charts stay apart. -/
theorem exists_straightValue_bound (hK : IsCompact K) (hKs : K ⊆ straightRegion P x₀ y₀)
    (hsep : ∀ v ∈ K, ∀ p p', straightCentre P x₀ y₀ p ≠ straightCentre P x₀ y₀ p' →
      configurationPoint P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) p ≠
        configurationPoint P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) p')
    (heta : IsSmoothOnTwoPoints P G.eta) {j : PointFactor n k m P.M P.N} (hj : j.IsRegular)
    (C : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ v ∈ K ∩ straightInterior P x₀ y₀,
      ∀ x : Fin j.degree → ConfigurationVector n k m,
        (∀ i, IsClusterTame (straightCentre P x₀ y₀) C v (x i)) →
        |straightValue P x₀ y₀ G v j x| ≤ R := by
  by_cases hc : ∃ p p', j.pointPair = some (p, p') ∧
      straightCentre P x₀ y₀ p = straightCentre P x₀ y₀ p'
  · obtain ⟨p, p', hpp, hc⟩ := hc
    have hne : p ≠ p' := PointFactor.ne_of_pointPair hj hpp
    have hT : IsCompact (configurationPosition p '' K ∪ configurationPosition p' '' K) :=
      (hK.image (configurationPosition p).continuous).union
        (hK.image (configurationPosition p').continuous)
    have hTt : configurationPosition p '' K ∪ configurationPosition p' '' K ⊆
        (extChartAt (𝓡∂ (n + 1)) (straightCentre P x₀ y₀ p)).target := by
      rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact configurationPosition_mem_target (hKs hv) p
      · exact hc ▸ configurationPosition_mem_target (hKs hv) p'
    have key : ∀ (q : ℕ) (η : P.PairForm q), IsSmoothOnTwoPoints P η →
        ∃ R : ℝ, 0 ≤ R ∧ ∀ v ∈ K ∩ straightInterior P x₀ y₀,
          ∀ x : Fin q → ConfigurationVector n k m,
            (∀ i, IsClusterTame (straightCentre P x₀ y₀) C v (x i)) →
              |Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
                (straightCentre P x₀ y₀ p, straightCentre P x₀ y₀ p') η
                (configurationPosition p v, configurationPosition p' v)
                fun i => (configurationPosition p (x i), configurationPosition p' (x i))| ≤ R := by
      intro q η hη
      obtain ⟨R, hR0, hR⟩ := exists_nearbyPair_bound hη (straightCentre P x₀ y₀ p) hT hTt C
      refine ⟨R, hR0, fun v hv x hx => ?_⟩
      have hab : configurationPosition p v ≠ configurationPosition p' v := fun h =>
        hne (injective_configurationPoint hv.2 (by
          rw [straightPoint_eq (hKs hv.1), straightPoint_eq (hKs hv.1), hc, h]))
      rw [← hc]
      exact hR _ (Or.inl ⟨v, hv.1, rfl⟩) _ (Or.inr ⟨v, hv.1, rfl⟩) hab _
        fun i => (hx i).2 p p' hc hne
    cases j with
    | point => simp [PointFactor.pointPair] at hpp
    | boundary => simp [PointFactor.pointPair] at hpp
    | edge a b =>
      simp only [PointFactor.pointPair, Option.some.injEq, Prod.mk.injEq] at hpp
      obtain ⟨rfl, rfl⟩ := hpp
      exact key n G.eta heta
    | pair a b q f =>
      simp only [PointFactor.pointPair, Option.some.injEq, Prod.mk.injEq] at hpp
      obtain ⟨rfl, rfl⟩ := hpp
      exact key q f hj.2
  · push Not at hc
    have hcont := continuousOn_straightValue_comp (R := K) (Bl := fun v => v) heta contDiff_id
      (fun v hv => hKs hv) hj fun p p' h v hv => hsep v hv p p' (hc p p' h)
    obtain ⟨R, hR0, hR⟩ := exists_bound_apply hK hcont C
    refine ⟨R, hR0, fun v hv x hx => ?_⟩
    have h := hR v hv.1 x fun i => (hx i).1
    rwa [ContinuousAlternatingMap.compContinuousLinearMap_apply, fderiv_fun_id] at h

/-- One bound serves for finitely many regular factors. -/
theorem exists_straightValue_uniform_bound (hK : IsCompact K)
    (hKs : K ⊆ straightRegion P x₀ y₀)
    (hsep : ∀ v ∈ K, ∀ p p', straightCentre P x₀ y₀ p ≠ straightCentre P x₀ y₀ p' →
      configurationPoint P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) p ≠
        configurationPoint P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) p')
    (heta : IsSmoothOnTwoPoints P G.eta) (C : ℝ) (S : List (PointFactor n k m P.M P.N))
    (hS : ∀ j ∈ S, j.IsRegular) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ j ∈ S, ∀ v ∈ K ∩ straightInterior P x₀ y₀,
      ∀ x : Fin j.degree → ConfigurationVector n k m,
        (∀ i, IsClusterTame (straightCentre P x₀ y₀) C v (x i)) →
        |straightValue P x₀ y₀ G v j x| ≤ R := by
  induction S with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons j S ih =>
    obtain ⟨R, hR0, hR⟩ := ih fun i hi => hS i (List.mem_cons_of_mem j hi)
    obtain ⟨R', -, hR'⟩ := exists_straightValue_bound hK hKs hsep heta
      (hS j (List.mem_cons_self ..)) C
    refine ⟨max R R', le_max_of_le_left hR0, fun i hi v hv x hx => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact (hR' v hv x hx).trans (le_max_right _ _)
    · exact (hR i hi v hv x hx).trans (le_max_left _ _)

end BVBFV
