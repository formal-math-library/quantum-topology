import Canon.Lemmas.Anyon.TeleportAttempt

/-!
# The state in which forced measurement halts

From the state before teleportation every halting record of forced measurement leaves a unit
multiple of the state after it: the state before the last measurement carries `ψ` by a morphism
of the three anyons, and the vacuum projection of `A B` takes every such state to a multiple of
`φ_out`.

## Main results

* `Anyon.AdaptiveProtocol.probability_finalState_concat`: one more outcome.
* `Anyon.forcedMeasurement_finalState_halts`: the state at a halt.
-/

universe v u u₁ u₂ u₃

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open TensorCat.Measurement (atFirst pairFirst)

namespace Anyon

/-- One more outcome after a possible record: its probability multiplies that of the record and
the state is measured once more. -/
theorem AdaptiveProtocol.probability_finalState_concat {V : Type u₁} [AddCommGroup V] [Module ℂ V]
    {M : Type u₂} {O : Type u₃} (ip : V → V → ℂ) (act : M → O → V → V) :
    ∀ (h : List O) (p : AdaptiveProtocol M O) (v : V) (o : O) (m : M), p.next h = some m →
      p.probability ip act (h ++ [o]) v = p.probability ip act h v *
          outcomeProbability ip (act m o) (p.finalState ip act h v) ∧
        (p.probability ip act h v ≠ 0 → p.finalState ip act (h ++ [o]) v =
          postMeasurement ip (act m o) (p.finalState ip act h v))
  | [], p, v, o, m, hm => by simp [probability, finalState, hm]
  | x :: h, p, v, o, m, hm => by
    simp only [List.cons_append, probability, finalState]
    cases h0 : p.next [] with
    | none => simp
    | some m' =>
      obtain ⟨h1, h2⟩ := probability_finalState_concat ip act h (p.afterFirst x)
        (postMeasurement ip (act m' x) v) o m hm
      simp only [Option.elim_some, h1, mul_assoc, true_and]
      exact fun hne => h2 (right_ne_zero_of_mul hne)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a]

/-- From `φ_in` every halting record of forced measurement leaves a unit multiple of `φ_out`. -/
theorem forcedMeasurement_finalState_halts (p : UnitaryDual a) {t y : C} [Simple t]
    {ψ : t ⟶ y ⊗ a} (hψ : IsUnitState ψ) (h : List (SimpleClass C))
    (hh : (forcedMeasurement C).HaltsWith stateInner (teleportPairProj p) h
      (teleportState p false ψ)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      (forcedMeasurement C).finalState stateInner (teleportPairProj p) h
        (teleportState p false ψ) = c • teleportState p true ψ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨hn, hpos⟩ := hh
  obtain rfl | ⟨h, o, rfl⟩ := List.eq_nil_or_concat' h
  · simp [forcedMeasurement] at hn
  have heven : h.length % 2 = 0 := by
    by_contra he
    simp [forcedMeasurement, List.length_append, show (h.length + 1) % 2 = 0 by omega] at hn
  have hodd : (h.length + 1) % 2 ≠ 0 := by omega
  have ho : o = SimpleClass.unit ℂ C := by
    by_contra ho
    simp [forcedMeasurement, List.length_append, hodd, ho] at hn
  have hnext : (forcedMeasurement C).next h = some true := by simp [forcedMeasurement, heven]
  obtain ⟨h1, h2⟩ := AdaptiveProtocol.probability_finalState_concat stateInner
    (teleportPairProj p) h (forcedMeasurement C) (teleportState p false ψ) o true hnext
  set φ := (forcedMeasurement C).finalState stateInner (teleportPairProj p) h
    (teleportState p false ψ) with hφ
  have hne : (forcedMeasurement C).probability stateInner (teleportPairProj p) h
      (teleportState p false ψ) ≠ 0 := fun h0 => by simp [h1, h0] at hpos
  have hact : ∀ (m : Bool) (c : SimpleClass C) (z : ℂ) (w : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))),
      teleportPairProj p m c (z • w) = z • teleportPairProj p m c w := fun m c z w => by
    cases m <;> exact Linear.smul_comp _ _ _ z w _
  have hp0 : 0 < (forcedMeasurement C).probability stateInner (teleportPairProj p) h
      (teleportState p false ψ) := by
    refine lt_of_le_of_ne ?_ hne.symm
    rw [AdaptiveProtocol.probability_eq stateNormSq_nonneg stateNormSq_eq_zero_iff
      stateNormSq_smul hact (re_stateInner_teleportPairProj p) h _ _
      (isUnitState_teleportState_false p hψ)]
    exact stateNormSq_nonneg _
  obtain ⟨⟨g, -, hg⟩, -⟩ := settled_finalState p h _ _ (settled_teleportState_false p ψ)
    (isUnitState_teleportState_false p hψ) hnext hp0
  rw [← hφ] at hg
  rw [h1] at hpos
  have hout : 0 < stateNormSq (teleportPairProj p true o φ) := by
    rw [← re_stateInner_teleportPairProj]
    exact pos_of_mul_pos_right hpos hp0.le
  set z := daggerInner g (pairFirst p.unitPair a) with hz
  have hproj : teleportPairProj p true o φ = z • teleportState p true ψ := by
    subst ho
    rw [hg]
    change (ψ ≫ y ◁ g) ≫ y ◁ atFirst (chargeProj (SimpleClass.unit ℂ C) (a ⊗ p.dual)) a =
      z • (ψ ≫ y ◁ pairFirst p.unitPair a)
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, atFirst_chargeProj_unit p,
      ← Category.assoc g, comp_dagger_eq_daggerInner_smul, Linear.smul_comp, Category.id_comp,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
  rw [h2 hne, postMeasurement, outcomeProbability, re_stateInner_teleportPairProj, hproj,
    smul_smul]
  refine ⟨_, ?_, rfl⟩
  rw [hproj, stateNormSq_smul, isUnitState_teleportState_true p hψ, mul_one] at hout
  rw [stateNormSq_smul, isUnitState_teleportState_true p hψ, mul_one,
    Real.sqrt_sq (norm_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_norm, inv_mul_cancel₀]
  intro h0
  simp [h0] at hout

end Anyon
