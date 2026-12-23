/-
The phase of a forced measurement depends on its outcomes alone.
-/
import Canon.Lemmas.Anyon.TeleportHalt

/-!
# The operator of a halting record of the forced measurement

A forced measurement that halts with the outcomes `M` acts on every state, entangled with whatever
other anyons, as the transport of the encoded state times one number.  This number depends on the
outcomes alone, so that its phase is the phase `φ_M` of the source and the probability of the
record is the same for all encoded states.

## Main results

* `Checks.Anyon.exists_applyHistory_eq`: the operator of a record acts on the three anyons alone.
* `Checks.Anyon.exists_applyHistory_halts`: the operator of a halting record.
* `Checks.Anyon.exists_phase_halts`: the probability and the phase of a halting record.
-/

universe v u u₁ u₂ u₃

open CategoryTheory MonoidalCategory TensorCat DaggerCategory Anyon
open TensorCat.Measurement (atFirst pairFirst)

namespace Checks.Anyon

/-- The last outcome of a record acts last. -/
theorem applyHistory_concat {V : Type u₁} [AddCommGroup V] [Module ℂ V] {M : Type u₂}
    {O : Type u₃} {act : M → O → V → V} {o : O} {m : M} (h0 : act m o 0 = 0) :
    ∀ (h : List O) (P : AdaptiveProtocol M O) (w : V), P.next h = some m →
      P.applyHistory act (h ++ [o]) w = act m o (P.applyHistory act h w)
  | [], P, w, hm => by simp [AdaptiveProtocol.applyHistory, hm]
  | x :: h, P, w, hm => by
    rw [List.cons_append, AdaptiveProtocol.applyHistory, AdaptiveProtocol.applyHistory]
    cases P.next [] with
    | none => exact h0.symm
    | some m' => exact applyHistory_concat h0 h (P.afterFirst x) _ hm

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a]

/-- Whatever the outcomes, the operator of a record of measurements of the two pairs acts on the
three anyons alone. -/
theorem exists_applyHistory_eq (p : UnitaryDual a) :
    ∀ (h : List (SimpleClass C)) (P : AdaptiveProtocol Bool (SimpleClass C)),
      ∃ X : a ⊗ (p.dual ⊗ a) ⟶ a ⊗ (p.dual ⊗ a), ∀ {t y : C} (φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))),
        P.applyHistory (teleportPairProj p) h φ = φ ≫ y ◁ X
  | [], P => ⟨𝟙 _, fun φ => by simp [AdaptiveProtocol.applyHistory]⟩
  | o :: h, P => by
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    cases hm : P.next [] with
    | none => exact ⟨0, fun φ => by simp [AdaptiveProtocol.applyHistory, hm]⟩
    | some m =>
      obtain ⟨X, hX⟩ := exists_applyHistory_eq p h (P.afterFirst o)
      cases m with
      | true =>
        exact ⟨((α_ a p.dual a).inv ≫ chargeProj o (a ⊗ p.dual) ▷ a ≫ (α_ a p.dual a).hom) ≫ X,
          fun φ => by
            simp only [AdaptiveProtocol.applyHistory, hm, Option.elim_some, hX, teleportPairProj,
              MonoidalCategory.whiskerLeft_comp, Category.assoc]⟩
      | false =>
        exact ⟨(a ◁ chargeProj o (p.dual ⊗ a)) ≫ X, fun φ => by
          simp only [AdaptiveProtocol.applyHistory, hm, Option.elim_some, hX, teleportPairProj,
            MonoidalCategory.whiskerLeft_comp, Category.assoc]⟩

/-- The operator of a record at which the forced measurement halts is one number times the
transport of the encoded state, for all states of all anyons. -/
theorem exists_applyHistory_halts (p : UnitaryDual a) {h : List (SimpleClass C)}
    (hh : (forcedMeasurement C).next h = none) :
    ∃ z : ℂ, ∀ {t y : C} (ψ : t ⟶ y ⊗ a),
      (forcedMeasurement C).applyHistory (teleportPairProj p) h (teleportState p false ψ) =
        z • teleportState p true ψ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain rfl | ⟨h, o, rfl⟩ := List.eq_nil_or_concat' h
  · simp [forcedMeasurement] at hh
  have heven : h.length % 2 = 0 := by
    by_contra he
    simp [forcedMeasurement, List.length_append, show (h.length + 1) % 2 = 0 by omega] at hh
  have ho : o = SimpleClass.unit ℂ C := by
    by_contra ho
    simp [forcedMeasurement, List.length_append, show (h.length + 1) % 2 ≠ 0 by omega, ho] at hh
  obtain ⟨X, hX⟩ := exists_applyHistory_eq p h (forcedMeasurement C)
  set g : a ⟶ a ⊗ (p.dual ⊗ a) :=
    ((ρ_ a).inv ≫ a ◁ ((((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev')) ≫ X with hg
  refine ⟨daggerInner g (pairFirst p.unitPair a), fun {t y} ψ => ?_⟩
  rw [applyHistory_concat (m := true) (by simp [teleportPairProj]) h _ _
    (by simp [forcedMeasurement, heven]), hX, ho]
  change ((ψ ≫ _) ≫ y ◁ X) ≫ y ◁ atFirst (chargeProj (SimpleClass.unit ℂ C) (a ⊗ p.dual)) a =
    _ • (ψ ≫ y ◁ pairFirst p.unitPair a)
  rw [Category.assoc ψ, ← MonoidalCategory.whiskerLeft_comp, ← hg, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, atFirst_chargeProj_unit p, ← Category.assoc g,
    comp_dagger_eq_daggerInner_smul, Linear.smul_comp, Category.id_comp,
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-- The outcomes of a forced measurement that halts determine their probability and the phase that
the encoded state gets, whatever this state is and with whatever anyons it is entangled. -/
theorem exists_phase_halts (p : UnitaryDual a) {h : List (SimpleClass C)}
    (hh : (forcedMeasurement C).next h = none) :
    ∃ (q : ℝ) (c : ℂ), ‖c‖ = 1 ∧ ∀ {t y : C} [Simple t] {ψ : t ⟶ y ⊗ a}, IsUnitState ψ →
      (forcedMeasurement C).probability stateInner (teleportPairProj p) h
          (teleportState p false ψ) = q ∧
        (0 < q → (forcedMeasurement C).finalState stateInner (teleportPairProj p) h
          (teleportState p false ψ) = c • teleportState p true ψ) := by
  obtain ⟨z, hz⟩ := exists_applyHistory_halts p hh
  have hact : ∀ {t y : C} (m : Bool) (c : SimpleClass C) (z : ℂ)
      (w : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))),
      teleportPairProj p m c (z • w) = z • teleportPairProj p m c w := fun m c z w => by
    cases m <;> exact Linear.smul_comp _ _ _ z w _
  refine ⟨‖z‖ ^ 2, if z = 0 then 1 else ((‖z‖⁻¹ : ℝ) : ℂ) * z, ?_, fun {t y} _ ψ hψ => ?_⟩
  · split_ifs with h0
    · exact norm_one
    · rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  · have hn : stateNormSq ((forcedMeasurement C).applyHistory (teleportPairProj p) h
        (teleportState p false ψ)) = ‖z‖ ^ 2 := by
      rw [hz, stateNormSq_smul, isUnitState_teleportState_true p hψ, mul_one]
    refine ⟨?_, fun hq => ?_⟩
    · rw [AdaptiveProtocol.probability_eq stateNormSq_nonneg stateNormSq_eq_zero_iff
        stateNormSq_smul hact (re_stateInner_teleportPairProj p) h _ _
        (isUnitState_teleportState_false p hψ), hn]
    · rw [AdaptiveProtocol.finalState_eq stateNormSq_nonneg stateNormSq_eq_zero_iff
        stateNormSq_smul hact (re_stateInner_teleportPairProj p) h _ _
        (isUnitState_teleportState_false p hψ) (by rwa [hn]), hn, hz, smul_smul,
        Real.sqrt_sq (norm_nonneg z), if_neg (norm_ne_zero_iff.1 (pow_ne_zero_iff two_ne_zero |>.1
          hq.ne'))]

end Checks.Anyon
