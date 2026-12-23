/-
Quantitative bounds for forced measurement: statement.
-/
import Canon.Anyon.MeasurementOnly.Teleportation
import Canon.FurtherTheorems.ForcedMeasurement

/-!
# Quantitative bounds for forced measurement: statement

* `FurtherTheorems.ForcedMeasurement.bounds`: the probability that an attempt of a forced measurement
  succeeds, the mean number of attempts and the probability that many attempts fail.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat Anyon

namespace FurtherTheorems.ForcedMeasurement

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

/-- **Quantitative bounds for forced measurement.** Let all fusion multiplicities be `0` or `1`,
and let `a` be a simple charge with quantum dimension `d`. The anyons `1`, `2`, `3` have the charges
`a`, `a*`, `a`; the pair `1 2` is in the vacuum at the start, and the pair `2 3` and the pair `1 2`
are measured in turn until `2 3` is found in the vacuum.

Let `e` be the last outcome of `1 2`, the vacuum for the first attempt. Given all outcomes so far,
the next measurement of `2 3` finds the vacuum with probability `|[F^{a a* a}_a]_{e0}|² = d_e / d²`,
which is at least `1 / d²`. The mean number of attempts is at most `d²`. The first `N` attempts all
fail with probability at most `(1 - 1 / d²) ^ N`, where `0 ≤ 1 - 1 / d² < 1`.

Catalogue: qt-thm-w-part-measurement-only-tqc-1

See more: bfn-measurement-only-topological p.4 -/
theorem bounds [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
    (hN : ∀ x y z : C, Simple x → Simple y → Simple z → fusionCoeff ℂ x y z ≤ 1)
    (a : C) [Simple a] :
    Nonempty (UnitaryDual a) ∧ Nonempty (PairBasis C) ∧
    ∀ (p : UnitaryDual a) (y t : C) [Simple t] (ψ : t ⟶ y ⊗ a), IsUnitState ψ →
      let φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a)) := teleportState p true ψ
      let measure : Bool → SimpleClass C → (t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) →
          (t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) := fun target => teleportPairProj p (!target)
      (∀ h : List (SimpleClass C), (forcedMeasurement C).next h = some true →
        0 < (forcedMeasurement C).probability stateInner measure h φ →
          let e : SimpleClass C := h.getLast?.getD (SimpleClass.unit ℂ C)
          let success : ℝ := outcomeProbability stateInner (measure true (SimpleClass.unit ℂ C))
            ((forcedMeasurement C).finalState stateInner measure h φ)
          (∀ B : PairBasis C, success = ‖B.fSymbol a p.dual a a e.out (𝟙_ C)‖ ^ 2) ∧
          (∀ q : UnitaryDual e.out, success = q.dim / p.dim ^ 2) ∧ 1 / p.dim ^ 2 ≤ success) ∧
      (forcedMeasurement C).expectedSteps stateInner measure φ (· = true) ≤
        ENNReal.ofReal (p.dim ^ 2) ∧
      (0 ≤ 1 - 1 / p.dim ^ 2 ∧ 1 - 1 / p.dim ^ 2 < 1) ∧
      ∀ N : ℕ, (forcedMeasurement C).notHaltedProbability stateInner measure (2 * N) φ ≤
        (1 - 1 / p.dim ^ 2) ^ N :=
  sorry

end FurtherTheorems.ForcedMeasurement
