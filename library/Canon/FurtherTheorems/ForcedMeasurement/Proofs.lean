/-
Quantitative bounds for forced measurement: proof.
-/
import Canon.Lemmas.FurtherTheorems.ForcedMeasurement.Basis
import Canon.FurtherTheorems.ForcedMeasurement.Statements

/-!
# Quantitative bounds for forced measurement: proof

* `FurtherTheorems.ForcedMeasurement.bounds_proved`: the probability that an attempt of a forced
  measurement succeeds, the mean number of attempts and the probability that many attempts fail.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat Anyon

namespace FurtherTheorems.ForcedMeasurement

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

/-- The proof of `FurtherTheorems.ForcedMeasurement.bounds`.

Route: the source quotes the value `d_e / d²` of the F-symbol; it is derived here from the trace of
a charge projection (`FurtherTheorems.ForcedMeasurement.norm_daggerInner_vacuumBehind_sq`). The tail
bound is `FurtherTheorems.ForcedMeasurement.notHaltedProbability_le`, and the mean number of attempts
is the sum of the probabilities of failure, bounded by a geometric series
(`FurtherTheorems.ForcedMeasurement.expectedSteps_le`). -/
theorem bounds_proved [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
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
        (1 - 1 / p.dim ^ 2) ^ N := by
  refine ⟨nonempty_unitaryDual a, nonempty_pairBasis hN, fun p y t _ ψ hψ => ?_⟩
  have : Simple p.dual :=
    letI := p.exactPairing
    IsMultitensor.simple_of_exactPairing ℂ a p.dual (h := inferInstance)
  have hm : ∀ e : SimpleClass C, Module.finrank ℂ (e.out ⟶ a ⊗ p.dual) ≤ 1 := fun e =>
    hN a p.dual e.out inferInstance inferInstance inferInstance
  have hd : 0 < p.dim ^ 2 := pow_pos p.dim_pos 2
  refine ⟨fun h hn hp => ?_, expectedSteps_le hm hψ,
    ⟨sub_nonneg.2 ((div_le_one hd).2 (one_le_pow₀ p.one_le_dim)), sub_lt_self _ (by positivity)⟩,
    notHaltedProbability_le hm hψ⟩
  obtain ⟨hr, hu⟩ := reached_teleportState hψ h hn hp
  have hs := hr.outcomeProbability_vacuum (hm _) hu
  refine ⟨fun B => hs.trans (norm_fSymbol_sq p B ((hm _).antisymm
      (Nat.one_le_iff_ne_zero.2 (hr.finrank_ne_zero hu)))).symm,
    fun q => by rw [q.dim_eq_fpDim]; exact hs, ?_⟩
  refine le_of_le_of_eq (div_le_div_of_nonneg_right ?_ hd.le) hs.symm
  exact FrobeniusPerron.one_le_FPdim ℂ _ (Simple.not_isZero _)

end FurtherTheorems.ForcedMeasurement
