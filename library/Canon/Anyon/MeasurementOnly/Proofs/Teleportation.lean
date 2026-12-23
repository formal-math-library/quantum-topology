import Canon.Anyon.MeasurementOnly.Statements
import Canon.Lemmas.Anyon.ChargeProjection
import Canon.Lemmas.Anyon.ProtocolCongr
import Canon.Lemmas.Anyon.ProtocolProbability
import Canon.Lemmas.Anyon.TeleportAttempt
import Canon.Lemmas.Anyon.TeleportValues
import Canon.Lemmas.Anyon.UnitaryDual
import Canon.Lemmas.TensorCat.Measurement.Loop

/-!
# Proof of anyonic teleportation by forced measurement

The projection onto the vacuum of two neighbouring strands moves the state by the zigzag
identity. On the morphisms `a ⟶ a ⊗ (a* ⊗ a)`, a finite-dimensional space, the state before is
reachable from the wanted one, so the alternating measurement carries it there; with the other
anyons `y` in front this is the forced measurement, which therefore halts with probability one
in a phase times the wanted state.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory Filter Topology

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a]

omit [DaggerCategory C] [IsCStarFusion C] in
open Classical in
/-- Until it halts, the forced measurement is the alternating measurement of `B C` and `A B`
that follows a first measurement of `B C`. -/
theorem forcedMeasurement_agrees (z : SimpleClass C) :
    AdaptiveProtocol.AgreesUntilHalt (forcedMeasurement C)
      ⟨TensorCat.Measurement.after (fun l => (Adaptive.alternate id (SimpleClass.unit ℂ C) l).map
        ![false, true]) z⟩ := by
  intro h
  induction h using List.twoStepInduction generalizing z with
  | nil => intro _; simp [forcedMeasurement, TensorCat.Measurement.after, Adaptive.alternate]
  | singleton w =>
    intro _
    simp only [forcedMeasurement, TensorCat.Measurement.after, Adaptive.alternate]
    by_cases hw : w = SimpleClass.unit ℂ C <;> simp [hw]
  | cons_cons w e h ih _ =>
    intro hl
    have hw : w ≠ SimpleClass.unit ℂ C := fun hw => hl 1 (by simp)
      (by simp [TensorCat.Measurement.after, Adaptive.alternate, hw])
    have hh : ∀ i < h.length, TensorCat.Measurement.after
        (fun l => (Adaptive.alternate id (SimpleClass.unit ℂ C) l).map
          ![false, true]) e (h.take i) ≠ none := fun i hi => by
      have := hl (i + 2) (by simp; omega)
      simpa [TensorCat.Measurement.after, Adaptive.alternate, hw] using this
    have ih' := ih e hh
    simp only [TensorCat.Measurement.after, Adaptive.alternate, hw, ↓reduceIte] at ih' ⊢
    rw [← ih']
    simp only [forcedMeasurement, List.length_cons]
    by_cases hev : h.length % 2 = 0
    · rw [if_pos hev, if_pos (by omega)]
    · rw [if_neg hev, if_neg (by omega)]
      cases h with
      | nil => simp at hev
      | cons x l => simp [List.getLast?_cons_cons]

omit [MonoidalCategory C] [IsFusion ℂ C] [IsCStarFusion C] in
/-- A first measurement that is sure to give `z₀` and changes nothing may be left out. -/
theorem carries_after {Γ Z : Type*} [Fintype Z] {X Y : C} {meas : Γ → Z → (Y ⟶ Y)}
    {next : List Z → Option Γ} {E F : X ⟶ Y} (hp : TensorCat.Measurement.Carries meas next E F)
    {g : Γ} (hg : next [] = some g) {z₀ : Z} (hfix : E ≫ meas g z₀ = E)
    (hkill : ∀ z, z ≠ z₀ → E ≫ meas g z = 0) :
    TensorCat.Measurement.Carries meas (TensorCat.Measurement.after next z₀) E F := by
  obtain ⟨hh, α, B, hα, hB, hal⟩ := hp
  refine ⟨fun h hd => ?_, fun k => α (k + 1), B, fun k => hα _, fun N => ?_, fun k => ?_⟩
  · obtain ⟨c, hc⟩ := hh (z₀ :: h) ⟨by simp [hg], hd⟩
    exact ⟨c, by simpa [TensorCat.Measurement.history, hg, reassoc_of% hfix] using hc⟩
  · refine le_trans ?_ (hB (N + 1))
    rw [Finset.sum_range_succ']
    exact le_add_of_nonneg_right (hα 0)
  · rw [← hal (k + 1)]
    simp only [TensorCat.Measurement.alive, hg, Preadditive.sum_comp, Preadditive.comp_sum]
    rw [Finset.sum_eq_single z₀ (fun z _ hz => ?_) (fun h => absurd (Finset.mem_univ _) h)]
    · have hd : dagger (meas g z₀) ≫ dagger E = dagger E := by rw [← dagger_comp, hfix]
      simp only [Category.assoc, reassoc_of% hfix, hd]
    · simp only [Category.assoc, reassoc_of% (hkill z hz), Limits.zero_comp]

/-- **Anyonic teleportation by forced projective charge measurement.**

Route: the published argument: the zigzag identity gives the overlap `1/d` of the two vacuum
states, and alternating the two measurements gives a new chance of success each time. The
probability `d_e/d²` of an attempt (`Anyon.Settled.outcomeProbability_vacuum`) is here computed from
the trace of the projection onto `e`, not from the F-moves, and gives the page's bounds
(`Anyon.notHaltedWeight_forcedMeasurement_le`).
Departure: halting without the assumption of no multiplicities, where those bounds can fail,
follows from `TensorCat.Measurement.carries_alternate`, since the initial state is in the
reachable subspace of the wanted one (`TensorCat.pairBehind_mem_reachSpace`). -/
theorem anyonic_teleportation_proved {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
    (a : C) [Simple a] :
    Nonempty (UnitaryDual a) ∧
    ∀ (p : UnitaryDual a) (y t : C) [Simple t] (ψ : t ⟶ y ⊗ a), IsUnitState ψ →
      let φin : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a)) := teleportState p false ψ
      let φout : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a)) := teleportState p true ψ
      (0 < p.dim ∧ IsUnitState φin ∧ IsUnitState φout) ∧
      (teleportPairProj p true (SimpleClass.unit ℂ C) φin =
          ((p.dim⁻¹ : ℝ) : ℂ) • φout ∧
        outcomeProbability stateInner (teleportPairProj p true (SimpleClass.unit ℂ C))
          φin = 1 / p.dim ^ 2 ∧
        postMeasurement stateInner (teleportPairProj p true (SimpleClass.unit ℂ C))
          φin = φout) ∧
      (Tendsto (fun n => (forcedMeasurement C).notHaltedProbability stateInner
            (teleportPairProj p) n φin) atTop (𝓝 0) ∧
        ∀ h : List (SimpleClass C),
          (forcedMeasurement C).HaltsWith stateInner (teleportPairProj p) h
              φin →
            ∃ c : ℂ, ‖c‖ = 1 ∧
              (forcedMeasurement C).finalState stateInner (teleportPairProj p) h
                φin = c • φout) ∧
      ((∀ e : SimpleClass C, Module.finrank ℂ (e.out ⟶ p.dual ⊗ a) ≤ 1) →
        (∀ h : List (SimpleClass C), (forcedMeasurement C).next h = some true →
          0 < (forcedMeasurement C).probability stateInner (teleportPairProj p) h φin →
            ∀ q : UnitaryDual (h.getLast?.getD (SimpleClass.unit ℂ C)).out,
              outcomeProbability stateInner (teleportPairProj p true (SimpleClass.unit ℂ C))
                  ((forcedMeasurement C).finalState stateInner (teleportPairProj p) h φin) =
                q.dim / p.dim ^ 2 ∧ 1 / p.dim ^ 2 ≤ q.dim / p.dim ^ 2) ∧
        (∀ N : ℕ, (forcedMeasurement C).notHaltedProbability stateInner (teleportPairProj p)
            (2 * N) φin ≤ (1 - 1 / p.dim ^ 2) ^ N) ∧
        ∑' N : ℕ, ENNReal.ofReal ((forcedMeasurement C).notHaltedProbability stateInner
            (teleportPairProj p) (2 * N) φin) ≤ ENNReal.ofReal (p.dim ^ 2)) := by
  classical
  refine ⟨nonempty_unitaryDual a, fun p y t _ ψ hψ => ?_⟩
  intro φin φout
  rw [show φin = teleportState p false ψ from rfl, show φout = teleportState p true ψ from rfl]
  have := IsFusion.simple_unit ℂ C
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  have hd := p.dim_pos
  set u := p.unitPair
  set w := p.unitPair'
  have hu : u ≫ dagger u = 𝟙 (𝟙_ C) := p.unitPair_isometry
  have hw : w ≫ dagger w = 𝟙 (𝟙_ C) := p.unitPair'_isometry
  have hsnake := p.unitPair_snake
  set k : ℂ := ((p.dim⁻¹ : ℝ) : ℂ) with hk'
  have hk : k ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hd.ne')
  set vin : a ⟶ a ⊗ (p.dual ⊗ a) := (ρ_ a).inv ≫ a ◁ w with hvin
  set vout : a ⟶ a ⊗ (p.dual ⊗ a) := TensorCat.Measurement.pairFirst u a with hvout
  have hin : teleportState p false ψ = ψ ≫ y ◁ vin := rfl
  have hout : teleportState p true ψ = ψ ≫ y ◁ vout := rfl
  have hE := whiskerLeft_isometry (pairBehind_isometry hw a) y
  have hF := whiskerLeft_isometry (pairFirst_isometry hu a) y
  -- the measurements on the three strands
  set z₀ : SimpleClass C := SimpleClass.unit ℂ C with hz₀
  have hAB : chargeProj z₀ (a ⊗ p.dual) = dagger u ≫ u := chargeProj_unit_eq p.exactPairing hu
  have : Simple p.dual :=
    letI := p.exactPairing
    IsMultitensor.simple_of_exactPairing ℂ a p.dual (h := inferInstance)
  have hBC : chargeProj z₀ (p.dual ⊗ a) = dagger w ≫ w :=
    chargeProj_unit_eq (letI := p.exactPairing; daggerExactPairing a p.dual) hw
  let g : Fin 2 → Bool := ![false, true]
  let Q : Fin 2 → SimpleClass C → (a ⊗ (p.dual ⊗ a) ⟶ a ⊗ (p.dual ⊗ a)) :=
    ![fun c => a ◁ chargeProj c (p.dual ⊗ a),
      fun c => TensorCat.Measurement.atFirst (chargeProj c (a ⊗ p.dual)) a]
  let meas : Bool → SimpleClass C →
      (y ⊗ (a ⊗ (p.dual ⊗ a)) ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) := fun m c =>
    match m with
    | true => y ◁ Q 1 c
    | false => y ◁ Q 0 c
  have hact : (teleportPairProj p : Bool → SimpleClass C →
      (t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) → _) = fun m c φ => φ ≫ meas m c := by
    funext m c φ; cases m <;> rfl
  refine ⟨⟨hd, isUnitState_teleportState_false p hψ, isUnitState_teleportState_true p hψ⟩,
    ⟨teleportPairProj_input_vacuum p ψ, outcomeProbability_teleportState_false p hψ,
      postMeasurement_teleportState_false p hψ⟩, ?_⟩
  -- the forced measurement
  have hQ : TensorCat.Measurement.IsMeasurement Q := by
    refine ⟨fun i c => ?_, fun i c => ?_, fun i => ?_⟩ <;> fin_cases i
    · change dagger (a ◁ chargeProj c (p.dual ⊗ a)) = a ◁ chargeProj c (p.dual ⊗ a)
      rw [IsUnitaryFusion.dagger_whiskerLeft, dagger_chargeProj]
    · change dagger (TensorCat.Measurement.atFirst (chargeProj c (a ⊗ p.dual)) a) =
        TensorCat.Measurement.atFirst (chargeProj c (a ⊗ p.dual)) a
      simp only [TensorCat.Measurement.atFirst, dagger_comp, IsUnitaryFusion.dagger_whiskerRight,
        IsUnitaryFusion.dagger_associator, IsUnitaryFusion.dagger_associator_inv,
        dagger_chargeProj, Category.assoc]
    · change a ◁ chargeProj c _ ≫ a ◁ chargeProj c _ = a ◁ chargeProj c _
      rw [← MonoidalCategory.whiskerLeft_comp, chargeProj_comp_self]
    · change TensorCat.Measurement.atFirst (chargeProj c _) a ≫
        TensorCat.Measurement.atFirst (chargeProj c _) a =
          TensorCat.Measurement.atFirst (chargeProj c _) a
      rw [TensorCat.Measurement.atFirst_comp, chargeProj_comp_self]
    · change ∑ c, a ◁ chargeProj c (p.dual ⊗ a) = 𝟙 _
      rw [← whiskerLeft_sum, sum_chargeProj, MonoidalCategory.whiskerLeft_id]
    · change ∑ c, TensorCat.Measurement.atFirst (chargeProj c (a ⊗ p.dual)) a = 𝟙 _
      simp only [TensorCat.Measurement.atFirst]
      rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← sum_whiskerRight, sum_chargeProj]
      simp
  have hmeas : ∀ m c, dagger (meas m c) = meas m c ∧ meas m c ≫ meas m c = meas m c := fun m c => by
    cases m <;>
      exact ⟨by simp only [meas, IsUnitaryFusion.dagger_whiskerLeft, hQ.dagger_eq],
        by simp only [meas, ← MonoidalCategory.whiskerLeft_comp, hQ.comp_self]⟩
  have hblock : TensorCat.Measurement.Carries Q (Adaptive.alternate id z₀) vin vout := by
    refine TensorCat.Measurement.carries_alternate hQ (pairBehind_mem_reachSpace
      (Z := SimpleClass C) (z₀ := z₀) (pFront := fun c => chargeProj c (a ⊗ p.dual))
      (pBehind := fun c => chargeProj c (p.dual ⊗ a)) hu hAB hBC hk hsnake) fun x => ?_
    refine ⟨daggerInner x vout, ?_⟩
    change x ≫ TensorCat.Measurement.atFirst (chargeProj z₀ (a ⊗ p.dual)) a = _
    rw [hAB, ← dagger_pairFirst_comp, comp_dagger_comp_self]
  have hcarries : TensorCat.Measurement.Carries meas
      (fun l => (Adaptive.alternate id z₀ l).map g) (y ◁ vin) (y ◁ vout) := by
    have h := (hblock.functor (tensorLeft y)
      fun f => (IsUnitaryFusion.dagger_whiskerLeft y f).symm).map g (𝟙 _) (meas' := meas)
      (by rw [dagger_id, Category.id_comp]) (fun i c => by fin_cases i <;> simp [g, meas])
    simpa using h
  have hwkill : ∀ c, c ≠ z₀ → w ≫ chargeProj c (p.dual ⊗ a) = 0 := fun c hc => by
    obtain ⟨e⟩ := nonempty_unit_out_iso (C := C)
    have h := comp_chargeProj_of_ne (Ne.symm hc) (e.hom ≫ w)
    rwa [Category.assoc, Preadditive.IsIso.comp_left_eq_zero] at h
  have hafter : TensorCat.Measurement.Carries meas
      (TensorCat.Measurement.after (fun l => (Adaptive.alternate id z₀ l).map g) z₀)
      (y ◁ vin) (y ◁ vout) := by
    refine carries_after hcarries (g := false) rfl ?_ fun c hc => ?_
    · change y ◁ vin ≫ y ◁ (a ◁ chargeProj z₀ (p.dual ⊗ a)) = y ◁ vin
      rw [hBC, ← MonoidalCategory.whiskerLeft_comp, hvin, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, ← Category.assoc w, hw, Category.id_comp]
    · change y ◁ vin ≫ y ◁ (a ◁ chargeProj c (p.dual ⊗ a)) = 0
      rw [← MonoidalCategory.whiskerLeft_comp, hvin, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, hwkill c hc, MonoidalPreadditive.whiskerLeft_zero,
        Limits.comp_zero, MonoidalPreadditive.whiskerLeft_zero]
  obtain ⟨B, θ, hrun⟩ := exists_phase_of_carries
    (p := ⟨TensorCat.Measurement.after (fun l => (Adaptive.alternate id z₀ l).map g) z₀⟩)
    hafter hmeas hE hF
  obtain ⟨hlim, -, hfinal⟩ := hrun t ψ hψ
  have hagree := forcedMeasurement_agrees (C := C) z₀
  refine ⟨⟨?_, fun h hh => ⟨Complex.exp ((θ h : ℂ) * Complex.I),
    Complex.norm_exp_ofReal_mul_I _, ?_⟩⟩, fun hm => ?_⟩
  · rw [hact]
    exact hlim.congr fun n => (AdaptiveProtocol.notHaltedProbability_congr hagree n _).symm
  · rw [hact] at hh ⊢
    rw [(AdaptiveProtocol.probability_finalState_congr h _ _ _ hagree).2]
    exact hfinal h ((AdaptiveProtocol.haltsWith_congr hagree h _).1 hh)
  -- the attempts
  have hu₀ : IsUnitState (teleportState p false ψ) := isUnitState_teleportState_false p hψ
  have hs₀ := settled_teleportState_false p ψ
  have hle : ∀ N : ℕ, (forcedMeasurement C).notHaltedProbability stateInner (teleportPairProj p)
      (2 * N) (teleportState p false ψ) ≤ (1 - 1 / p.dim ^ 2) ^ N := fun N => by
    rw [AdaptiveProtocol.notHaltedProbability_eq stateNormSq_nonneg stateNormSq_eq_zero_iff
      stateNormSq_smul (fun m o z w => by cases m <;> exact Linear.smul_comp _ _ _ z w _)
      (re_stateInner_teleportPairProj p) _ _ hu₀]
    have h := notHaltedWeight_forcedMeasurement_le p hm N _ _ hs₀
    rwa [show stateNormSq (teleportState p false ψ) = 1 from hu₀, mul_one] at h
  refine ⟨fun h hn hp q => ?_, hle, ?_⟩
  · obtain ⟨hst, hun⟩ := settled_finalState p h _ _ hs₀ hu₀ hn hp
    refine ⟨?_, div_le_div_of_nonneg_right q.one_le_dim (pow_nonneg hd.le 2)⟩
    rw [hst.outcomeProbability_vacuum p hm hun, q.dim_eq_fpDim]
  · have h1 : 1 / p.dim ^ 2 ≤ 1 :=
      (div_le_one (pow_pos hd 2)).2 (one_le_pow₀ p.one_le_dim)
    refine (ENNReal.tsum_le_tsum fun N => ENNReal.ofReal_le_ofReal (hle N)).trans (le_of_eq ?_)
    have hr1 : |1 - 1 / p.dim ^ 2| < 1 := by
      rw [abs_of_nonneg (sub_nonneg.2 h1)]
      linarith [div_pos one_pos (pow_pos hd 2)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => pow_nonneg (sub_nonneg.2 h1) N)
      (summable_geometric_of_abs_lt_one hr1), tsum_geometric_of_abs_lt_one hr1, sub_sub_cancel,
      one_div, inv_inv]

end Anyon
