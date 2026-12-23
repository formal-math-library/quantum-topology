import Canon.Anyon.MeasurementOnly.Charge.Sanity
import Canon.Anyon.MeasurementOnly.Teleportation
import Canon.Lemmas.Anyon.ChargeProjection
import Canon.Lemmas.Anyon.DualDimension
import Canon.Lemmas.Anyon.MeasurementOnly.Records
import Canon.Lemmas.Anyon.ProtocolProbability
import Canon.Lemmas.Anyon.TeleportAttempt
import Canon.Lemmas.Anyon.TeleportHalt
import Canon.Lemmas.Anyon.TeleportValues
import Canon.Lemmas.FusionMat.PositiveDagger
import Canon.Lemmas.TensorCat.FusionRules

/-!
# Tests for teleportation by forced measurement

The pair `B C` is in the vacuum in `φ_in` and the pair `A B` in `φ_out`: the vacuum projections of
these pairs fix the two states and those of other charges kill them. Both states are unit states,
and in `φ_in` the vacuum outcome of `A B` has probability `1/d²` and leaves `φ_out`; every later
attempt succeeds with probability `d_e/d²` and a halt always leaves a unit multiple of `φ_out`;
for the Fibonacci anyon, where `d ≠ 1`, the two states differ and some other outcome of `A B`
occurs. For either pair the outcomes are repeatable and add up to the state. The protocol starts
with `A B`, halts exactly at a vacuum outcome of `A B`, and goes on to `B C` after any other outcome
of `A B` and to `A B` after every outcome of `B C`.
-/

namespace Anyon.TeleportationSanity

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a]

/-- A pair created from the vacuum has trivial total charge. -/
theorem creation_comp_chargeProj {X : C} (f : 𝟙_ C ⟶ X) :
    f ≫ chargeProj (SimpleClass.unit ℂ C) X = f ∧
      ∀ c, c ≠ SimpleClass.unit ℂ C → f ≫ chargeProj c X = 0 := by
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := C)
  refine ⟨(cancel_epi e.hom).1 ?_, fun c hc => (cancel_epi e.hom).1 ?_⟩
  · rw [← Category.assoc, comp_chargeProj]
  · rw [← Category.assoc, comp_chargeProj_of_ne hc.symm, Limits.comp_zero]

/-- In `φ_in` the pair `B C` is in the vacuum. -/
theorem input_ancilla (p : UnitaryDual a) {t y : C} (ψ : t ⟶ y ⊗ a) :
    teleportPairProj p false (SimpleClass.unit ℂ C) (teleportState p false ψ) =
      teleportState p false ψ ∧
      ∀ c, c ≠ SimpleClass.unit ℂ C → teleportPairProj p false c (teleportState p false ψ) = 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  constructor
  · simp only [teleportPairProj, teleportState, rightVacuumPairState, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp,
      Linear.smul_comp, (creation_comp_chargeProj p.coev').1]
  · intro c hc
    simp only [teleportPairProj, teleportState, rightVacuumPairState, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp,
      Linear.smul_comp, (creation_comp_chargeProj p.coev').2 c hc, smul_zero,
      MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]

/-- In `φ_out` the pair `A B` is in the vacuum. -/
theorem output_target (p : UnitaryDual a) {t y : C} (ψ : t ⟶ y ⊗ a) :
    teleportPairProj p true (SimpleClass.unit ℂ C) (teleportState p true ψ) =
      teleportState p true ψ ∧
      ∀ c, c ≠ SimpleClass.unit ℂ C → teleportPairProj p true c (teleportState p true ψ) = 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  constructor
  · simp only [teleportPairProj, teleportState, leftVacuumPairState, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
      Linear.smul_comp, (creation_comp_chargeProj p.coev).1]
  · intro c hc
    simp only [teleportPairProj, teleportState, leftVacuumPairState, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
      Linear.smul_comp, (creation_comp_chargeProj p.coev).2 c hc, smul_zero,
      MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero,
      MonoidalPreadditive.whiskerLeft_zero]

/-- The outcome `c` of a pair is its total charge `c`: a state whose pair `A B`, or `B C`, has
charge `c` keeps the outcome `c` and has no other. -/
theorem pairProj_label (p : UnitaryDual a) {t y : C} (c d : SimpleClass C)
    (g : t ⟶ y ⊗ (c.out ⊗ a)) (g' : t ⟶ y ⊗ (a ⊗ c.out))
    (f : c.out ⟶ a ⊗ p.dual) (f' : c.out ⟶ p.dual ⊗ a) :
    (teleportPairProj p true c (g ≫ y ◁ (f ▷ a ≫ (α_ a p.dual a).hom)) =
        g ≫ y ◁ (f ▷ a ≫ (α_ a p.dual a).hom) ∧
      teleportPairProj p false c (g' ≫ y ◁ (a ◁ f')) = g' ≫ y ◁ (a ◁ f')) ∧
      (d ≠ c → teleportPairProj p true d (g ≫ y ◁ (f ▷ a ≫ (α_ a p.dual a).hom)) = 0 ∧
        teleportPairProj p false d (g' ≫ y ◁ (a ◁ f')) = 0) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  refine ⟨⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · simp only [teleportPairProj, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, comp_chargeProj]
  · simp only [teleportPairProj, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      comp_chargeProj]
  · simp only [teleportPairProj, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, comp_chargeProj_of_ne h.symm,
      MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero,
      MonoidalPreadditive.whiskerLeft_zero]
  · simp only [teleportPairProj, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      comp_chargeProj_of_ne h.symm, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]

/-- Both states of a unit state are unit states. -/
theorem input_output_unit (p : UnitaryDual a) {t y : C} [Simple t] {ψ : t ⟶ y ⊗ a}
    (hψ : IsUnitState ψ) :
    IsUnitState (teleportState p false ψ) ∧ IsUnitState (teleportState p true ψ) :=
  ⟨isUnitState_teleportState_false p hψ, isUnitState_teleportState_true p hψ⟩

/-- In `φ_in` the vacuum outcome of `A B` has probability `1/d²` and leaves `φ_out`. -/
theorem input_vacuum_outcome (p : UnitaryDual a) {t y : C} [Simple t] {ψ : t ⟶ y ⊗ a}
    (hψ : IsUnitState ψ) :
    outcomeProbability stateInner (teleportPairProj p true (SimpleClass.unit ℂ C))
        (teleportState p false ψ) = 1 / p.dim ^ 2 ∧
      postMeasurement stateInner (teleportPairProj p true (SimpleClass.unit ℂ C))
        (teleportState p false ψ) = teleportState p true ψ :=
  ⟨outcomeProbability_teleportState_false p hψ, postMeasurement_teleportState_false p hψ⟩

/-- For either pair a measurement repeats its outcome and the outcomes add up to the state. -/
theorem pairProj_laws [Fintype (SimpleClass C)] (p : UnitaryDual a) {t y : C} (b : Bool)
    (c : SimpleClass C) (φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) :
    teleportPairProj p b c (teleportPairProj p b c φ) = teleportPairProj p b c φ ∧
      ∑ d, teleportPairProj p b d φ = φ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  cases b
  · constructor
    · simp only [teleportPairProj, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        chargeProj_comp_self]
    · simp only [teleportPairProj, ← Preadditive.comp_sum, ← CategoryTheory.whiskerLeft_sum,
        sum_chargeProj, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  · constructor
    · simp only [teleportPairProj, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, chargeProj_comp_self]
    · simp only [teleportPairProj, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
        ← CategoryTheory.whiskerLeft_sum, ← CategoryTheory.sum_whiskerRight,
        sum_chargeProj, id_whiskerRight, Category.id_comp, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- When `d ≠ 1`, a measurement of `A B` in `φ_in` has an outcome other than the vacuum. -/
theorem input_other_outcome (p : UnitaryDual a) {t y : C} [Simple t] {ψ : t ⟶ y ⊗ a}
    (hψ : IsUnitState ψ) (hd : p.dim ≠ 1) :
    ∃ c, c ≠ SimpleClass.unit ℂ C ∧ teleportPairProj p true c (teleportState p false ψ) ≠ 0 := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  by_contra! h
  have hs := (pairProj_laws p true (SimpleClass.unit ℂ C) (teleportState p false ψ)).2
  rw [Finset.sum_eq_single (SimpleClass.unit ℂ C) (fun c _ hc => h c hc) (by simp)] at hs
  have h1 := outcomeProbability_teleportState_false p hψ
  rw [outcomeProbability, hs, ← stateNormSq, isUnitState_teleportState_false p hψ, eq_comm,
    div_eq_one_iff_eq (pow_ne_zero 2 p.dim_pos.ne'), eq_comm] at h1
  exact hd ((pow_left_inj₀ p.dim_pos.le zero_le_one two_ne_zero).1 (by rw [one_pow]; exact h1))

/-- The operator of forced measurement: the record of a first attempt that fails with `f`, an
outcome `e` of `B C` and a second attempt that succeeds applies the product of the projections
`Π₀^{AB} Π_e^{BC} Π_f^{AB}`, the first acting first. -/
theorem forcedMeasurement_operator (p : UnitaryDual a) {t y : C} (f e : SimpleClass C)
    (hf : f ≠ SimpleClass.unit ℂ C) (φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) :
    (forcedMeasurement C).applyHistory (teleportPairProj p) [SimpleClass.unit ℂ C] φ =
        teleportPairProj p true (SimpleClass.unit ℂ C) φ ∧
      (forcedMeasurement C).applyHistory (teleportPairProj p) [f, e, SimpleClass.unit ℂ C] φ =
        teleportPairProj p true (SimpleClass.unit ℂ C)
          (teleportPairProj p false e (teleportPairProj p true f φ)) := by
  refine ⟨by simp [AdaptiveProtocol.applyHistory, forcedMeasurement], ?_⟩
  simp [AdaptiveProtocol.applyHistory, AdaptiveProtocol.afterFirst, forcedMeasurement, hf]

/-- A record of the forced measurement of positive probability has as probability the squared
norm of the product of its projections, and leaves that product divided by the norm `A`. -/
theorem forcedMeasurement_finalState (p : UnitaryDual a) {t y : C} [Simple t]
    (h : List (SimpleClass C)) (φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) (hφ : IsUnitState φ)
    (hpos : 0 < (forcedMeasurement C).probability stateInner (teleportPairProj p) h φ) :
    (forcedMeasurement C).probability stateInner (teleportPairProj p) h φ =
        stateNormSq ((forcedMeasurement C).applyHistory (teleportPairProj p) h φ) ∧
      (forcedMeasurement C).finalState stateInner (teleportPairProj p) h φ =
        (((Real.sqrt (stateNormSq
          ((forcedMeasurement C).applyHistory (teleportPairProj p) h φ)))⁻¹ : ℝ) : ℂ) •
            (forcedMeasurement C).applyHistory (teleportPairProj p) h φ := by
  have hact : ∀ (m : Bool) o (c : ℂ) (v : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))),
      teleportPairProj p m o (c • v) = c • teleportPairProj p m o v := fun m o c v => by
    cases m <;> exact Linear.smul_comp _ _ _ c v _
  have hpr := AdaptiveProtocol.probability_eq stateNormSq_nonneg stateNormSq_eq_zero_iff
    stateNormSq_smul hact (re_stateInner_teleportPairProj p) h (forcedMeasurement C) φ hφ
  rw [hpr] at hpos
  exact ⟨hpr, AdaptiveProtocol.finalState_eq stateNormSq_nonneg stateNormSq_eq_zero_iff
    stateNormSq_smul hact (re_stateInner_teleportPairProj p) h (forcedMeasurement C) φ hφ hpos⟩

/-- The source's operator of a forced measurement, the renormalising factor `A` included: on a
possible run `A⁻¹ Π_{fₙ} ⋯ Π_{e₁}` takes a unit state to the state that the run leaves. -/
theorem forcedMeasurement_operator_renormalized (p : UnitaryDual a) {t y : C} [Simple t]
    (h : List (SimpleClass C)) (φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) (hφ : IsUnitState φ)
    (hpos : 0 < (forcedMeasurement C).probability stateInner (teleportPairProj p) h φ) :
    (Real.sqrt (stateNormSq ((forcedMeasurement C).applyHistory (teleportPairProj p) h φ)) : ℂ)⁻¹ •
        (forcedMeasurement C).applyHistory (teleportPairProj p) h φ =
      (forcedMeasurement C).finalState stateInner (teleportPairProj p) h φ := by
  rw [(forcedMeasurement_finalState p h φ hφ hpos).2, Complex.ofReal_inv]

/-- The operator of a record with any number of failed rounds: after failures `f` with outcomes
`e` of the other pair, one round after another, the successful projection acts last. -/
theorem forcedMeasurement_operator_rounds (p : UnitaryDual a) {t y : C} :
    ∀ (rs : List (SimpleClass C × SimpleClass C)), (∀ r ∈ rs, r.1 ≠ SimpleClass.unit ℂ C) →
      ∀ φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a)),
        (forcedMeasurement C).applyHistory (teleportPairProj p)
            (rs.flatMap (fun r => [r.1, r.2]) ++ [SimpleClass.unit ℂ C]) φ =
          teleportPairProj p true (SimpleClass.unit ℂ C)
            (rs.foldl (fun χ r => teleportPairProj p false r.2 (teleportPairProj p true r.1 χ)) φ)
  | [], _, φ => by simp [AdaptiveProtocol.applyHistory, forcedMeasurement]
  | (f, e) :: rs, h, φ => by
    have hf : f ≠ SimpleClass.unit ℂ C := h (f, e) List.mem_cons_self
    have hagain : ((forcedMeasurement C).afterFirst f).afterFirst e = forcedMeasurement C := by
      refine congrArg AdaptiveProtocol.mk (funext fun l => ?_)
      rcases l with _ | ⟨x, l⟩
      · simp [AdaptiveProtocol.afterFirst, forcedMeasurement]
      · simp [AdaptiveProtocol.afterFirst, forcedMeasurement,
          show (l.length + 1 + 1 + 1) % 2 = (l.length + 1) % 2 by omega]
        rw [List.getLast?_cons_cons, List.getLast?_cons_cons]
    have h0 : (forcedMeasurement C).next [] = some true := by simp [forcedMeasurement]
    have h1 : ((forcedMeasurement C).afterFirst f).next [] = some false := by
      simp [AdaptiveProtocol.afterFirst, forcedMeasurement, hf]
    rw [show ((f, e) :: rs).flatMap (fun r => [r.1, r.2]) ++ [SimpleClass.unit ℂ C] =
        f :: e :: (rs.flatMap (fun r => [r.1, r.2]) ++ [SimpleClass.unit ℂ C]) from rfl,
      AdaptiveProtocol.applyHistory, h0, Option.elim_some, AdaptiveProtocol.applyHistory, h1,
      Option.elim_some, hagain,
      forcedMeasurement_operator_rounds p rs (fun r hr => h r (List.mem_cons_of_mem _ hr))]
    rfl

/-- The source's direction `Π^(23←12)`: with the pair that starts in the vacuum on the left and
the desired pair on the right, so `true` the pair `B C` and `false` the pair `A B`, the same series
takes the state with the left pair in the vacuum to `1/d` times that with the right one. -/
theorem forcedMeasurement_leftToRight (p : UnitaryDual a) {t y : C} (ψ : t ⟶ y ⊗ a) :
    (forcedMeasurement C).applyHistory (fun b c => teleportPairProj p (!b) c)
        [SimpleClass.unit ℂ C] (teleportState p true ψ) =
      ((p.dim⁻¹ : ℝ) : ℂ) • teleportState p false ψ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hdual : Simple p.dual :=
    letI := p.exactPairing
    IsMultitensor.simple_of_exactPairing ℂ a p.dual (h := inferInstance)
  have hBC : chargeProj (SimpleClass.unit ℂ C) (p.dual ⊗ a) =
      dagger p.unitPair' ≫ p.unitPair' :=
    chargeProj_unit_eq (letI := p.exactPairing; daggerExactPairing a p.dual)
      p.unitPair'_isometry
  have hsnake := (TensorCat.pairFirst_comp_dagger_pairBehind p.unitPair p.unitPair').trans
    p.unitPair_snake
  have hP : a ◁ chargeProj (SimpleClass.unit ℂ C) (p.dual ⊗ a) =
      dagger ((ρ_ a).inv ≫ a ◁ p.unitPair') ≫ ((ρ_ a).inv ≫ a ◁ p.unitPair') := by
    simp only [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
      IsUnitaryFusion.dagger_rightUnitor_inv, Category.assoc, Iso.hom_inv_id_assoc, hBC,
      MonoidalCategory.whiskerLeft_comp]
  simp only [AdaptiveProtocol.applyHistory, forcedMeasurement, List.length_nil, Nat.zero_mod,
    if_true, Option.elim_some, Bool.not_true]
  change (ψ ≫ y ◁ TensorCat.Measurement.pairFirst p.unitPair a) ≫
      y ◁ (a ◁ chargeProj (SimpleClass.unit ℂ C) (p.dual ⊗ a)) =
    ((p.dim⁻¹ : ℝ) : ℂ) • (ψ ≫ y ◁ ((ρ_ a).inv ≫ a ◁ p.unitPair'))
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hP,
    ← Category.assoc (TensorCat.Measurement.pairFirst p.unitPair a),
    hsnake, Linear.smul_comp, Category.id_comp, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-- The source's equation for teleportation by one measurement: in the state with the pair `A B`
in the vacuum the vacuum projection of `B C`, times the renormalising factor `d`, gives the state
with `ψ` on `A` and the pair `B C` in the vacuum, with no further phase. -/
theorem posterior_state (p : UnitaryDual a) {t y : C} (ψ : t ⟶ y ⊗ a) :
    (p.dim : ℂ) • teleportPairProj p false (SimpleClass.unit ℂ C) (leftVacuumPairState p ψ) =
      rightVacuumPairState p ψ := by
  have h := forcedMeasurement_leftToRight p ψ
  simp only [AdaptiveProtocol.applyHistory, forcedMeasurement, List.length_nil, Nat.zero_mod,
    if_true, Option.elim_some, Bool.not_true] at h
  rw [show teleportPairProj p false (SimpleClass.unit ℂ C) (leftVacuumPairState p ψ) =
      ((p.dim⁻¹ : ℝ) : ℂ) • rightVacuumPairState p ψ from h, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ p.dim_pos.ne', Complex.ofReal_one, one_smul]

/-- A measurement of `B C` in the state with the pair `A B` in the vacuum gives the vacuum with
probability `1/d²` and then leaves exactly the teleported state. -/
theorem posterior_measurement (p : UnitaryDual a) {t y : C} [Simple t] {ψ : t ⟶ y ⊗ a}
    (hψ : IsUnitState ψ) :
    outcomeProbability stateInner (teleportPairProj p false (SimpleClass.unit ℂ C))
        (leftVacuumPairState p ψ) = 1 / p.dim ^ 2 ∧
      postMeasurement stateInner (teleportPairProj p false (SimpleClass.unit ℂ C))
        (leftVacuumPairState p ψ) = rightVacuumPairState p ψ := by
  have hd := p.dim_pos
  have h : teleportPairProj p false (SimpleClass.unit ℂ C) (leftVacuumPairState p ψ) =
      ((p.dim⁻¹ : ℝ) : ℂ) • rightVacuumPairState p ψ := by
    rw [← posterior_state p ψ, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hd.ne',
      Complex.ofReal_one, one_smul]
  have hu : stateNormSq (rightVacuumPairState p ψ) = 1 := isUnitState_teleportState_false p hψ
  have hpr : outcomeProbability stateInner (teleportPairProj p false (SimpleClass.unit ℂ C))
      (leftVacuumPairState p ψ) = 1 / p.dim ^ 2 := by
    rw [outcomeProbability, re_stateInner_teleportPairProj, h, stateNormSq_smul, hu, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, one_div]
  refine ⟨hpr, ?_⟩
  rw [postMeasurement, hpr, h, smul_smul, one_div, Real.sqrt_inv, Real.sqrt_sq hd.le, inv_inv,
    ← Complex.ofReal_mul, mul_inv_cancel₀ hd.ne', Complex.ofReal_one, one_smul]

/-- Neither state disturbs the encoded information, entanglement with the other anyons included:
both keep every inner product of two states `ψ`, `χ`. -/
theorem encoded_information (p : UnitaryDual a) {t y : C} (ψ χ : t ⟶ y ⊗ a) :
    stateInner (leftVacuumPairState p ψ) (leftVacuumPairState p χ) = stateInner ψ χ ∧
      stateInner (rightVacuumPairState p ψ) (rightVacuumPairState p χ) = stateInner ψ χ := by
  have hL := whiskerLeft_isometry (pairFirst_isometry p.unitPair_isometry a) y
  have hR := whiskerLeft_isometry (pairBehind_isometry p.unitPair'_isometry a) y
  constructor
  · change stateInner (ψ ≫ y ◁ TensorCat.Measurement.pairFirst p.unitPair a)
      (χ ≫ y ◁ TensorCat.Measurement.pairFirst p.unitPair a) = _
    simp only [stateInner, daggerInner, dagger_comp, Category.assoc, reassoc_of% hL]
  · change stateInner (ψ ≫ y ◁ ((ρ_ a).inv ≫ a ◁ p.unitPair'))
      (χ ≫ y ◁ ((ρ_ a).inv ≫ a ◁ p.unitPair')) = _
    simp only [stateInner, daggerInner, dagger_comp, Category.assoc] at hR ⊢
    rw [reassoc_of% hR]

/-- The entry `[F]₀₀`: the overlap of the two states of a unit state is `1/d`, real and positive. -/
theorem overlap (p : UnitaryDual a) {t y : C} [Simple t] {ψ : t ⟶ y ⊗ a} (hψ : IsUnitState ψ) :
    stateInner (rightVacuumPairState p ψ) (leftVacuumPairState p ψ) = (p.dim⁻¹ : ℝ) := by
  have hsnake := (TensorCat.pairFirst_comp_dagger_pairBehind p.unitPair p.unitPair').trans
    p.unitPair_snake
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have h1 : ψ ≫ dagger ψ = 𝟙 t := by
    rw [comp_dagger_self_eq_stateNormSq ψ, show stateNormSq ψ = 1 from hψ,
      Complex.ofReal_one, one_smul]
  change stateInner (ψ ≫ y ◁ ((ρ_ a).inv ≫ a ◁ p.unitPair'))
    (ψ ≫ y ◁ TensorCat.Measurement.pairFirst p.unitPair a) = _
  rw [stateInner, daggerInner, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hsnake, MonoidalLinear.whiskerLeft_smul,
    MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul, h1,
    endScalar_smul_id (k := ℂ) (id_nonzero _)]

/-- The phase `ϰ_a = d_a [F]₀₀`: whatever unit ket `u` is chosen for the pair `B C`, its overlap
with the pair `A B` is `κ/d` for a phase `κ`, and the vacuum projection of `B C` takes the state
with `A B` in the vacuum to `κ/d` times the state with the ket `u` at `B C`. -/
theorem phase_of_independent_ket (p : UnitaryDual a) {u : 𝟙_ C ⟶ p.dual ⊗ a}
    (hu : u ≫ dagger u = 𝟙 _) {t y : C} (ψ : t ⟶ y ⊗ a) :
    ∃ κ : ℂ, ‖κ‖ = 1 ∧
      TensorCat.Measurement.pairFirst p.unitPair a ≫ dagger ((ρ_ a).inv ≫ a ◁ u) =
        ((p.dim⁻¹ : ℝ) * κ) • 𝟙 a ∧
      teleportPairProj p false (SimpleClass.unit ℂ C) (teleportState p true ψ) =
        ((p.dim⁻¹ : ℝ) * κ) • (ψ ≫ y ◁ ((ρ_ a).inv ≫ a ◁ u)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsFusion.simple_unit ℂ C
  have : Simple p.dual :=
    letI := p.exactPairing
    IsMultitensor.simple_of_exactPairing ℂ a p.dual (h := inferInstance)
  obtain ⟨κ, hκ⟩ := TensorCat.Measurement.exists_eq_smul_of_ne_zero p.dualPairing
    (TensorCat.Measurement.ne_zero_of_isometry hu) p.unitPair'
  have hκ1 : κ * starRingEnd ℂ κ = 1 := by
    have h := p.unitPair'_isometry
    rw [hκ, dagger_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, hu] at h
    exact smul_left_injective ℂ (id_nonzero (𝟙_ C)) (h.trans (one_smul ℂ _).symm)
  have hu' : u = starRingEnd ℂ κ • p.unitPair' := by
    rw [hκ, smul_smul, mul_comm, hκ1, one_smul]
  refine ⟨κ, ?_, ?_, ?_⟩
  · have h : ‖κ‖ * ‖κ‖ = 1 := by
      simpa using congrArg (fun z : ℂ => ‖z‖) hκ1
    nlinarith [norm_nonneg κ]
  · rw [hu', MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, dagger_smul, Linear.comp_smul,
      (TensorCat.pairFirst_comp_dagger_pairBehind p.unitPair p.unitPair').trans p.unitPair_snake,
      smul_smul, Complex.conj_conj, mul_comm κ]
  · have h := forcedMeasurement_leftToRight p ψ
    simp only [AdaptiveProtocol.applyHistory, forcedMeasurement, List.length_nil, Nat.zero_mod,
      if_true, Option.elim_some, Bool.not_true] at h
    rw [h, ← smul_smul]
    congr 1
    change ψ ≫ y ◁ ((ρ_ a).inv ≫ a ◁ p.unitPair') = _
    rw [hκ, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul]

omit [Simple a] in
/-- For a ket `u` of two anyons of one charge the zigzag from the left and the one from the right,
adjoint to each other, close to the same scalar, so that the scalar is real. -/
theorem zigzag_close (u : 𝟙_ C ⟶ a ⊗ a) :
    u ≫ a ◁ (TensorCat.Measurement.pairFirst u a ≫ dagger ((ρ_ a).inv ≫ a ◁ u)) ≫ dagger u =
      u ≫ dagger (TensorCat.Measurement.pairFirst u a ≫ dagger ((ρ_ a).inv ≫ a ◁ u)) ▷ a ≫
        dagger u := by
  rw [dagger_comp (TensorCat.Measurement.pairFirst u a), dagger_dagger]
  simp only [TensorCat.Measurement.pairFirst, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
    IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_associator,
    IsUnitaryFusion.dagger_rightUnitor_inv, IsUnitaryFusion.dagger_leftUnitor_inv]
  generalize dagger u = g
  have ex : (a ⊗ a) ◁ g ≫ g ▷ 𝟙_ C = g ▷ (a ⊗ a) ≫ 𝟙_ C ◁ g := whisker_exchange g g
  calc _ = u ≫ a ◁ ((λ_ a).inv ≫ u ▷ a ≫ (α_ a a a).hom) ≫ (α_ a a (a ⊗ a)).inv ≫
        ((a ⊗ a) ◁ g ≫ g ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by monoidal
    _ = u ≫ a ◁ ((λ_ a).inv ≫ u ▷ a ≫ (α_ a a a).hom) ≫ (α_ a a (a ⊗ a)).inv ≫
        (g ▷ (a ⊗ a) ≫ 𝟙_ C ◁ g) ≫ (λ_ (𝟙_ C)).hom := by rw [ex]
    _ = _ := by monoidal

/-- The source's Frobenius–Schur sign: for a self-dual charge, `e : a* ≅ a` unitary, with one ket
`u` of `a a` taken for both orders, the phase is `ϰ_a = ±1`: the teleported state is `±` the one
with `u` at `B C`. -/
theorem phase_of_self_dual (p : UnitaryDual a) (e : p.dual ≅ a) (he : dagger e.hom = e.inv)
    {t y : C} (ψ : t ⟶ y ⊗ a) :
    ∃ κ : ℂ, (κ = 1 ∨ κ = -1) ∧ rightVacuumPairState p ψ =
      κ • (ψ ≫ y ◁ ((ρ_ a).inv ≫ a ◁ ((p.unitPair ≫ a ◁ e.hom) ≫ e.inv ▷ a))) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsFusion.simple_unit ℂ C
  have hei : dagger e.inv = e.hom := by rw [← he, dagger_dagger]
  set u : 𝟙_ C ⟶ a ⊗ a := p.unitPair ≫ a ◁ e.hom with hu
  have hu1 : u ≫ dagger u = 𝟙 _ := by
    simp only [hu, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, Category.assoc, he,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, p.unitPair_isometry]
  have hv : (u ≫ e.inv ▷ a) ≫ dagger (u ≫ e.inv ▷ a) = 𝟙 _ := by
    simp only [dagger_comp, IsUnitaryFusion.dagger_whiskerRight, hei, Category.assoc,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp, hu1]
  obtain ⟨κ, hκ, hover, hproj⟩ := phase_of_independent_ket p hv ψ
  set z : ℂ := (p.dim⁻¹ : ℝ) * κ with hz
  have hX : TensorCat.Measurement.pairFirst u a ≫ dagger ((ρ_ a).inv ≫ a ◁ u) = z • 𝟙 a := by
    rw [← hover]
    simp only [TensorCat.Measurement.pairFirst, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
      IsUnitaryFusion.dagger_whiskerRight, hei]
    generalize dagger u = g
    rw [hu]
    monoidal
  have h := zigzag_close u
  simp only [hX, dagger_smul, dagger_id, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight, MonoidalCategory.whiskerLeft_id, id_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, hu1] at h
  have hreal : z = starRingEnd ℂ z := smul_left_injective ℂ (id_nonzero (𝟙_ C)) h
  have hκreal : starRingEnd ℂ κ = κ := by
    have hd : ((p.dim⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero p.dim_pos.ne')
    rw [hz, map_mul, Complex.conj_ofReal] at hreal
    exact (mul_left_cancel₀ hd hreal).symm
  refine ⟨κ, ?_, ?_⟩
  · have hsq : κ * κ = 1 := by
      have := Complex.mul_conj κ
      rw [hκreal, Complex.normSq_eq_norm_sq, hκ] at this
      simpa using this
    exact mul_self_eq_one_iff.1 hsq
  · have hproj' : teleportPairProj p false (SimpleClass.unit ℂ C) (leftVacuumPairState p ψ) =
        z • (ψ ≫ y ◁ ((ρ_ a).inv ≫ a ◁ (u ≫ e.inv ▷ a))) := hproj
    rw [← posterior_state p ψ, hproj', smul_smul, hz, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ p.dim_pos.ne', Complex.ofReal_one, one_mul]

/-- The first attempt of forced measurement succeeds with probability `d₀/d² = 1/d²`. -/
theorem forcedMeasurement_probability (p : UnitaryDual a) {t y : C} [Simple t] {ψ : t ⟶ y ⊗ a}
    (hψ : IsUnitState ψ) :
    (forcedMeasurement C).probability stateInner (teleportPairProj p) [SimpleClass.unit ℂ C]
      (teleportState p false ψ) = 1 / p.dim ^ 2 := by
  simp [AdaptiveProtocol.probability, forcedMeasurement,
    outcomeProbability_teleportState_false p hψ]

/-- Without multiplicities the first `N` attempts all fail with probability at most
`(1 - 1/d²)^N`. -/
theorem forcedMeasurement_failure_bound (p : UnitaryDual a)
    (hm : ∀ e : SimpleClass C, Module.finrank ℂ (e.out ⟶ p.dual ⊗ a) ≤ 1) {t y : C} [Simple t]
    {ψ : t ⟶ y ⊗ a} (hψ : IsUnitState ψ) (N : ℕ) :
    (forcedMeasurement C).notHaltedProbability stateInner (teleportPairProj p) (2 * N)
      (teleportState p false ψ) ≤ (1 - 1 / p.dim ^ 2) ^ N := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  have hu := isUnitState_teleportState_false p hψ
  rw [AdaptiveProtocol.notHaltedProbability_eq stateNormSq_nonneg stateNormSq_eq_zero_iff
    stateNormSq_smul (fun m o z w => by cases m <;> exact Linear.smul_comp _ _ _ z w _)
    (re_stateInner_teleportPairProj p) _ _ hu]
  have h := notHaltedWeight_forcedMeasurement_le p hm N _ _ (settled_teleportState_false p ψ)
  rwa [show stateNormSq (teleportState p false ψ) = 1 from hu, mul_one] at h

/-- The probability that forced measurement needs more than `N` attempts is that of the records
of `2N` outcomes whose `N` outcomes at `A B` all differ from the vacuum. -/
theorem forcedMeasurement_attempts (p : UnitaryDual a) {t y : C} [Simple t] (N : ℕ)
    (φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) :
    (forcedMeasurement C).notHaltedProbability stateInner (teleportPairProj p) (2 * N) φ =
      ∑ᶠ h ∈ {h : List (SimpleClass C) | h.length = 2 * N ∧
          ∀ k < N, h[2 * k]? ≠ some (SimpleClass.unit ℂ C)},
        (forcedMeasurement C).probability stateInner (teleportPairProj p) h φ :=
  forcedMeasurement_notHaltedProbability_two_mul _ _ N φ

/-- The projections of one pair are orthogonal to each other and symmetric for the inner product
of states. -/
theorem pairProj_orthogonal (p : UnitaryDual a) {t y : C} [Simple t] (b : Bool)
    {c c' : SimpleClass C} (hc : c ≠ c') (φ χ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) :
    teleportPairProj p b c (teleportPairProj p b c' φ) = 0 ∧
      stateInner φ (teleportPairProj p b c χ) = stateInner (teleportPairProj p b c φ) χ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  cases b
  · refine ⟨?_, ?_⟩
    · simp only [teleportPairProj, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        ChargeSanity.chargeProj_comp_of_ne _ hc.symm, MonoidalPreadditive.whiskerLeft_zero,
        Limits.comp_zero]
    · simp only [teleportPairProj, stateInner, daggerInner, dagger_comp,
        IsUnitaryFusion.dagger_whiskerLeft, dagger_chargeProj, Category.assoc]
  · refine ⟨?_, ?_⟩
    · simp only [teleportPairProj, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
        ChargeSanity.chargeProj_comp_of_ne _ hc.symm,
        MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero,
        MonoidalPreadditive.whiskerLeft_zero]
    · simp only [teleportPairProj, stateInner, daggerInner, dagger_comp,
        IsUnitaryFusion.dagger_whiskerLeft, IsUnitaryFusion.dagger_whiskerRight,
        IsUnitaryFusion.dagger_associator, IsUnitaryFusion.dagger_associator_inv,
        dagger_chargeProj, Category.assoc]

/-- Without multiplicities, after an outcome `f` of `A B` and an outcome `e` of `B C` the next
measurement of `A B` finds the vacuum with probability `d_e/d²`, whatever `f` was. -/
theorem pairProj_next_attempt (p : UnitaryDual a)
    (hm : ∀ e : SimpleClass C, Module.finrank ℂ (e.out ⟶ p.dual ⊗ a) ≤ 1) {t y : C} [Simple t]
    (ψ : t ⟶ y ⊗ a) (f e : SimpleClass C) (q : UnitaryDual e.out) (k : ℂ)
    (hu : IsUnitState
      (k • teleportPairProj p false e (teleportPairProj p true f (teleportState p false ψ)))) :
    outcomeProbability stateInner (teleportPairProj p true (SimpleClass.unit ℂ C))
        (k • teleportPairProj p false e (teleportPairProj p true f (teleportState p false ψ))) =
      q.dim / p.dim ^ 2 := by
  rw [((settled_teleportState_false p ψ).step p k f e).outcomeProbability_vacuum p hm hu,
    q.dim_eq_fpDim]

/-- Every attempt of forced measurement succeeds with probability `d_e/d²`, for the last outcome
`e` of `B C` on record, the vacuum at the start. -/
theorem forcedMeasurement_attempt (p : UnitaryDual a)
    (hm : ∀ e : SimpleClass C, Module.finrank ℂ (e.out ⟶ p.dual ⊗ a) ≤ 1) {t y : C} [Simple t]
    {ψ : t ⟶ y ⊗ a} (hψ : IsUnitState ψ) (h : List (SimpleClass C))
    (hn : (forcedMeasurement C).next h = some true)
    (hp : 0 < (forcedMeasurement C).probability stateInner (teleportPairProj p) h
      (teleportState p false ψ))
    (q : UnitaryDual (h.getLast?.getD (SimpleClass.unit ℂ C)).out) :
    outcomeProbability stateInner (teleportPairProj p true (SimpleClass.unit ℂ C))
        ((forcedMeasurement C).finalState stateInner (teleportPairProj p) h
          (teleportState p false ψ)) = q.dim / p.dim ^ 2 ∧
      1 / p.dim ^ 2 ≤ q.dim / p.dim ^ 2 := by
  obtain ⟨hst, hun⟩ := settled_finalState p h _ _ (settled_teleportState_false p ψ)
    (isUnitState_teleportState_false p hψ) hn hp
  exact ⟨by rw [hst.outcomeProbability_vacuum p hm hun, q.dim_eq_fpDim],
    div_le_div_of_nonneg_right q.one_le_dim (pow_nonneg p.dim_pos.le 2)⟩

/-- Without multiplicities the mean number of attempts, the sum of the probabilities that more
than `N` are needed, is at most `d²`. -/
theorem forcedMeasurement_mean_attempts (p : UnitaryDual a)
    (hm : ∀ e : SimpleClass C, Module.finrank ℂ (e.out ⟶ p.dual ⊗ a) ≤ 1) {t y : C} [Simple t]
    {ψ : t ⟶ y ⊗ a} (hψ : IsUnitState ψ) :
    ∑' N : ℕ, ENNReal.ofReal ((forcedMeasurement C).notHaltedProbability stateInner
      (teleportPairProj p) (2 * N) (teleportState p false ψ)) ≤ ENNReal.ofReal (p.dim ^ 2) := by
  have h1 : 1 / p.dim ^ 2 ≤ 1 :=
    (div_le_one (pow_pos p.dim_pos 2)).2 (one_le_pow₀ p.one_le_dim)
  refine (ENNReal.tsum_le_tsum fun N => ENNReal.ofReal_le_ofReal
    (forcedMeasurement_failure_bound p hm hψ N)).trans (le_of_eq ?_)
  have hr : |1 - 1 / p.dim ^ 2| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.2 h1)]
    linarith [div_pos one_pos (pow_pos p.dim_pos 2)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => pow_nonneg (sub_nonneg.2 h1) N)
    (summable_geometric_of_abs_lt_one hr), tsum_geometric_of_abs_lt_one hr, sub_sub_cancel,
    one_div, inv_inv]

/-- The average number of attempts, the measurements of `A B`, is the sum over `N` of the
probabilities that more than `N` are needed. -/
theorem forcedMeasurement_expected_attempts (p : UnitaryDual a) {t y : C} [Simple t]
    (φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) :
    (forcedMeasurement C).expectedSteps stateInner (teleportPairProj p) φ (· = true) =
      ∑' N : ℕ, ENNReal.ofReal ((forcedMeasurement C).notHaltedProbability stateInner
        (teleportPairProj p) (2 * N) φ) := by
  have hset : ∀ n, {h : List (SimpleClass C) | h.length = n ∧
      ∃ m ∈ (forcedMeasurement C).next h, m = true} =
      if Even n then {h | h.length = n ∧ ((forcedMeasurement C).next h).isSome} else ∅ :=
    fun n => by
      ext h
      split_ifs with he <;> rw [Nat.even_iff] at he <;>
        simp +contextual [forcedMeasurement, he]
  rw [AdaptiveProtocol.expectedSteps]
  simp only [hset]
  rw [← (mul_right_injective₀ (two_ne_zero (α := ℕ))).tsum_eq fun n hn => ?_]
  · simp only [even_two_mul, if_true, AdaptiveProtocol.notHaltedProbability]
  · by_contra h
    have hodd : ¬ Even n := fun ⟨k, hk⟩ => h ⟨k, by simp; omega⟩
    simp [hodd] at hn

/-- Without multiplicities the average number of attempts `⟨n⟩` is at most `d²`. -/
theorem forcedMeasurement_expected_attempts_le (p : UnitaryDual a)
    (hm : ∀ e : SimpleClass C, Module.finrank ℂ (e.out ⟶ p.dual ⊗ a) ≤ 1) {t y : C} [Simple t]
    {ψ : t ⟶ y ⊗ a} (hψ : IsUnitState ψ) :
    (forcedMeasurement C).expectedSteps stateInner (teleportPairProj p)
        (teleportState p false ψ) (· = true) ≤ ENNReal.ofReal (p.dim ^ 2) :=
  (forcedMeasurement_expected_attempts p _).trans_le (forcedMeasurement_mean_attempts p hm hψ)

/-- Forced measurement teleports: whenever it halts, after whatever number of attempts, the
state is `φ_out` up to a factor of modulus `1`. -/
theorem forcedMeasurement_teleports (p : UnitaryDual a) {t y : C} [Simple t] {ψ : t ⟶ y ⊗ a}
    (hψ : IsUnitState ψ) (h : List (SimpleClass C))
    (hh : (forcedMeasurement C).HaltsWith stateInner (teleportPairProj p) h
      (teleportState p false ψ)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (forcedMeasurement C).finalState stateInner (teleportPairProj p) h
      (teleportState p false ψ) = c • teleportState p true ψ :=
  forcedMeasurement_finalState_halts p hψ h hh

omit [DaggerCategory C] [IsCStarFusion C] in
/-- The first measurement is of `A B`. -/
theorem forcedMeasurement_start : (forcedMeasurement C).next [] = some true := by
  simp [forcedMeasurement]

omit [DaggerCategory C] [IsCStarFusion C] in
/-- After a vacuum outcome of `A B` the protocol halts, also in a later round. -/
theorem forcedMeasurement_halt (o o' : SimpleClass C) :
    (forcedMeasurement C).next [SimpleClass.unit ℂ C] = none ∧
      (forcedMeasurement C).next [o, o', SimpleClass.unit ℂ C] = none := by
  simp [forcedMeasurement]

omit [DaggerCategory C] [IsCStarFusion C] in
/-- After another outcome of `A B` the pair `B C` is measured, and after every outcome of `B C`,
the vacuum included, the pair `A B` again. -/
theorem forcedMeasurement_continue (o o' : SimpleClass C) (h : o ≠ SimpleClass.unit ℂ C) :
    (forcedMeasurement C).next [o] = some false ∧
      (forcedMeasurement C).next [o, o'] = some true ∧
      (forcedMeasurement C).next [o, SimpleClass.unit ℂ C] = some true := by
  simp [forcedMeasurement, h]

omit [DaggerCategory C] [IsCStarFusion C] in
/-- There is no bound on the number of attempts: after any number of failed rounds the pair `A B`
is measured again, and after one more failure the pair `B C`. -/
theorem forcedMeasurement_retry (o : SimpleClass C) (h : o ≠ SimpleClass.unit ℂ C) (n : ℕ) :
    (forcedMeasurement C).next (List.replicate (2 * n) o) = some true ∧
      (forcedMeasurement C).next (List.replicate (2 * n + 1) o) = some false := by
  refine ⟨by simp [forcedMeasurement], ?_⟩
  simp [forcedMeasurement, List.getLast?_replicate, h]

section Fibonacci

open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion Fib.isCStarFusion Fib.simple_tau

/-- In the Fibonacci category a vacuum outcome of `B C` does not end the protocol and a vacuum
outcome of `A B` after it does. -/
theorem fibonacci_halt :
    (forcedMeasurement (Fib complexDatum)).next
        [SimpleClass.unit ℂ _, SimpleClass.unit ℂ _, SimpleClass.unit ℂ _] = none :=
  (forcedMeasurement_halt (C := Fib complexDatum) (SimpleClass.unit ℂ _)
    (SimpleClass.unit ℂ _)).2

/-- The state of a single anyon is a unit state. -/
theorem fibonacci_single : IsUnitState (λ_ (Fib.obj complexDatum 1)).inv := by
  rw [IsUnitState, stateNormSq, stateInner, daggerInner, IsUnitaryFusion.dagger_leftUnitor_inv,
    Iso.inv_hom_id, ← one_smul ℂ (𝟙 (Fib.obj complexDatum 1)),
    endScalar_smul_id (k := ℂ) (id_nonzero _)]
  rfl

/-- In the Fibonacci category the first vacuum outcome of `A B` has probability `1/d²`, not `1`. -/
theorem fibonacci_first_probability : ∀ p : UnitaryDual (Fib.obj complexDatum 1),
    outcomeProbability stateInner (teleportPairProj p true (SimpleClass.unit ℂ _))
      ((λ_ (Fib.obj complexDatum 1)).inv ≫ 𝟙_ (Fib complexDatum) ◁
        ((ρ_ (Fib.obj complexDatum 1)).inv ≫ Fib.obj complexDatum 1 ◁
          ((((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev'))) = 1 / p.dim ^ 2 :=
  fun p => (input_vacuum_outcome p fibonacci_single).1

/-- These values are not vacuous: `τ` has a unitary dual, and for it the first attempt of forced
measurement succeeds with probability `1/d²`, which is not `1`. -/
theorem fibonacci_forced_first : ∃ p : UnitaryDual (Fib.obj complexDatum 1),
    (forcedMeasurement (Fib complexDatum)).probability stateInner (teleportPairProj p)
        [SimpleClass.unit ℂ _] (teleportState p false (λ_ (Fib.obj complexDatum 1)).inv) =
      1 / p.dim ^ 2 ∧ 1 / p.dim ^ 2 ≠ 1 := by
  obtain ⟨⟨p⟩, hd⟩ := ChargeSanity.fibonacci_dim
  refine ⟨p, forcedMeasurement_probability p fibonacci_single, fun h => hd p ?_⟩
  have h2 : p.dim ^ 2 = 1 := by simpa using h
  exact (pow_left_inj₀ p.dim_pos.le zero_le_one two_ne_zero).1 (by rw [one_pow]; exact h2)

/-- In the Fibonacci category both states of a single anyon beside a pair are unit states. -/
theorem fibonacci_input_output_unit : ∀ (p : UnitaryDual (Fib.obj complexDatum 1)),
    IsUnitState (teleportState p false (λ_ (Fib.obj complexDatum 1)).inv) ∧
      IsUnitState (teleportState p true (λ_ (Fib.obj complexDatum 1)).inv) :=
  fun p => input_output_unit p fibonacci_single

/-- In the Fibonacci category a measurement of `A B` in `φ_in` can fail. -/
theorem fibonacci_other_outcome : ∀ p : UnitaryDual (Fib.obj complexDatum 1),
    ∃ c, c ≠ SimpleClass.unit ℂ _ ∧
      teleportPairProj p true c (teleportState p false (λ_ (Fib.obj complexDatum 1)).inv) ≠ 0 :=
  fun p => input_other_outcome p fibonacci_single p.dim_fibonacci_ne_one

/-- In the Fibonacci category every charge but the vacuum of the pair `B C` annihilates `φ_in`. -/
theorem fibonacci_ancilla : ∀ (p : UnitaryDual (Fib.obj complexDatum 1))
    (c : SimpleClass (Fib complexDatum)),
    c ≠ SimpleClass.unit ℂ _ →
      teleportPairProj p false c (teleportState p false (λ_ (Fib.obj complexDatum 1)).inv) = 0 :=
  fun p c hc => (input_ancilla p _).2 c hc

/-- In the Fibonacci category the two states of a single anyon beside a pair differ. -/
theorem fibonacci_states_differ : ∀ p : UnitaryDual (Fib.obj complexDatum 1),
    teleportState p false (λ_ (Fib.obj complexDatum 1)).inv ≠
      teleportState p true (λ_ (Fib.obj complexDatum 1)).inv := fun p h => by
  obtain ⟨c, hc, hne⟩ := fibonacci_other_outcome p
  rw [h] at hne
  exact hne ((output_target p _).2 c hc)

/-- In the Fibonacci category the pair `A B` is measured first, and again after a vacuum outcome
of `B C`. -/
theorem fibonacci_start :
    (forcedMeasurement (Fib complexDatum)).next [] = some true ∧
      (forcedMeasurement (Fib complexDatum)).next
        [SimpleClass.unit ℂ _, SimpleClass.unit ℂ _] = some true := by
  simp [forcedMeasurement]

/-- In the Fibonacci category a second failure at `A B` is followed by a third attempt. -/
theorem fibonacci_retry : ∀ o : SimpleClass (Fib complexDatum), o ≠ SimpleClass.unit ℂ _ →
    (forcedMeasurement (Fib complexDatum)).next [o, o, o] = some false :=
  fun o h => (forcedMeasurement_retry o h 1).2

/-- In the Fibonacci category `d` is the golden ratio `φ`: the first attempt succeeds with
probability `1/φ²` and fails with the remaining `1/φ`. -/
theorem fibonacci_attempt : ∀ p : UnitaryDual (Fib.obj complexDatum 1),
    p.dim = Real.goldenRatio ∧
      (forcedMeasurement (Fib complexDatum)).probability stateInner (teleportPairProj p)
          [SimpleClass.unit ℂ _] (teleportState p false (λ_ (Fib.obj complexDatum 1)).inv) =
        1 - 1 / Real.goldenRatio := fun p => by
  have hd : p.dim = Real.goldenRatio := by
    rw [p.dim_eq_fpDim]
    exact GrothendieckRing.perronEigenvalue_mk_fib_one complexDatum
  refine ⟨hd, ?_⟩
  rw [forcedMeasurement_probability p fibonacci_single, hd]
  have h : 1 / Real.goldenRatio = Real.goldenRatio - 1 := by
    rw [div_eq_iff Real.goldenRatio_ne_zero]
    linear_combination -Real.goldenRatio_sq
  rw [← one_div_pow, h]
  linear_combination Real.goldenRatio_sq

/-- These values are about an anyon that exists: `τ` has a unitary dual, and with it both states
are unit states and differ, the first attempt has probability `1 - 1/φ` and can fail. -/
theorem fibonacci_values : ∃ p : UnitaryDual (Fib.obj complexDatum 1),
    (IsUnitState (teleportState p false (λ_ (Fib.obj complexDatum 1)).inv) ∧
      IsUnitState (teleportState p true (λ_ (Fib.obj complexDatum 1)).inv) ∧
      teleportState p false (λ_ (Fib.obj complexDatum 1)).inv ≠
        teleportState p true (λ_ (Fib.obj complexDatum 1)).inv) ∧
    outcomeProbability stateInner (teleportPairProj p true (SimpleClass.unit ℂ _))
        (teleportState p false (λ_ (Fib.obj complexDatum 1)).inv) = 1 / p.dim ^ 2 ∧
      p.dim = Real.goldenRatio ∧
      (forcedMeasurement (Fib complexDatum)).probability stateInner (teleportPairProj p)
          [SimpleClass.unit ℂ _] (teleportState p false (λ_ (Fib.obj complexDatum 1)).inv) =
        1 - 1 / Real.goldenRatio ∧
      ∃ c, c ≠ SimpleClass.unit ℂ _ ∧
        teleportPairProj p true c (teleportState p false (λ_ (Fib.obj complexDatum 1)).inv) ≠
          0 := by
  obtain ⟨⟨p⟩, -⟩ := ChargeSanity.fibonacci_dim
  exact ⟨p, ⟨(fibonacci_input_output_unit p).1, (fibonacci_input_output_unit p).2,
      fibonacci_states_differ p⟩, fibonacci_first_probability p, (fibonacci_attempt p).1,
    (fibonacci_attempt p).2, fibonacci_other_outcome p⟩

/-- In the Fibonacci category the overlap of the two states is `1/φ`, the entry `[F]₀₀`, with
sign `+`. -/
theorem fibonacci_overlap : ∀ p : UnitaryDual (Fib.obj complexDatum 1),
    stateInner (rightVacuumPairState p (λ_ (Fib.obj complexDatum 1)).inv)
      (leftVacuumPairState p (λ_ (Fib.obj complexDatum 1)).inv) =
        ((Real.goldenRatio⁻¹ : ℝ) : ℂ) := fun p => by
  rw [overlap p fibonacci_single, (fibonacci_attempt p).1]

/-- In the Fibonacci category the vacuum projection of `B C`, times `d`, teleports a single
anyon. -/
theorem fibonacci_posterior : ∀ p : UnitaryDual (Fib.obj complexDatum 1),
    (p.dim : ℂ) • teleportPairProj p false (SimpleClass.unit ℂ _)
        (leftVacuumPairState p (λ_ (Fib.obj complexDatum 1)).inv) =
      rightVacuumPairState p (λ_ (Fib.obj complexDatum 1)).inv :=
  fun p => posterior_state p _

/-- In the Fibonacci category the state at `true` goes to that at `false` by the vacuum projection
of `B C` times `d`: the teleportation of the source, from anyon `3` to anyon `1`. -/
theorem fibonacci_projected : ∀ p : UnitaryDual (Fib.obj complexDatum 1),
    (p.dim : ℂ) • teleportPairProj p false (SimpleClass.unit ℂ _)
        (teleportState p true (λ_ (Fib.obj complexDatum 1)).inv) =
      teleportState p false (λ_ (Fib.obj complexDatum 1)).inv :=
  fun p => posterior_state p _

end Fibonacci

end Anyon.TeleportationSanity

namespace Anyon.TeleportationSanity

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The renormalised state after an outcome of positive probability of an orthogonal projection
is a unit state. -/
theorem isUnitState_postMeasurement {t X : C} [Simple t] {P : X ⟶ X}
    (hP : dagger P = P ∧ P ≫ P = P) (v : t ⟶ X)
    (h : 0 < outcomeProbability stateInner (· ≫ P) v) :
    IsUnitState (postMeasurement stateInner (· ≫ P) v) := by
  rw [outcomeProbability, re_stateInner_comp_projection v hP] at h
  rw [IsUnitState, postMeasurement, outcomeProbability, re_stateInner_comp_projection v hP,
    ChargeSanity.stateNormSq_smul, Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt h.le,
    inv_mul_cancel₀ h.ne']

end Anyon.TeleportationSanity
