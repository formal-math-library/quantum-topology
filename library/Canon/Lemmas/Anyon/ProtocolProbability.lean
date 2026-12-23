/-
Probabilities and final states of adaptive protocols of charge measurements.
-/
import Canon.Anyon.MeasurementOnly.Measurement
import Canon.Anyon.MeasurementOnly
import Canon.Lemmas.TensorCat.Measurement.Protocol

/-!
# Probabilities of records of outcomes and final states

The probability of a record of outcomes, a product of the probabilities of its steps in the
normalised states, is the squared norm of the unnormalised composite of its projections, and the
final state is that composite normalised. So a protocol that carries an isometry `E` to multiples
of an isometry `F`, in the sense of `TensorCat.Measurement.Carries`, halts with probability one
from every state `E ψ`, after a bounded expected number of steps, in a state `e^{iθ} F ψ`.

## Main results

* `Anyon.AdaptiveProtocol.probability_eq`, `Anyon.AdaptiveProtocol.finalState_eq`.
* `Anyon.arg_phase_of_carries`, `Anyon.exists_phase_of_carries`: the conclusions for one total
  charge.
* `Anyon.exists_phase_of_carries_total`: the conclusions for all total charges at once.
-/

universe v u u₁ u₂ u₃

open CategoryTheory MonoidalCategory TensorCat DaggerCategory Filter Topology

namespace Anyon

namespace AdaptiveProtocol

variable {V : Type u₁} [AddCommGroup V] [Module ℂ V] {M : Type u₂} {O : Type u₃}

variable {normSq : V → ℝ} {ip : V → V → ℂ} {act : M → O → V → V}

/-- The unnormalised final state is homogeneous. -/
theorem applyHistory_smul (hact : ∀ m o (c : ℂ) v, act m o (c • v) = c • act m o v) (c : ℂ) :
    ∀ (h : List O) (p : AdaptiveProtocol M O) (v : V),
      applyHistory act p h (c • v) = c • applyHistory act p h v
  | [], _, _ => by simp [applyHistory]
  | o :: h, p, v => by
    rw [applyHistory, applyHistory]
    cases p.next [] with
    | none => exact (smul_zero c).symm
    | some m => simp only [Option.elim_some, hact, applyHistory_smul hact c h]

variable (hpos : ∀ v, 0 ≤ normSq v) (hdef : ∀ v, normSq v = 0 ↔ v = 0)
  (hsmul : ∀ (c : ℂ) v, normSq (c • v) = ‖c‖ ^ 2 * normSq v)
  (hact : ∀ m o (c : ℂ) v, act m o (c • v) = c • act m o v)
  (hproj : ∀ m o v, (ip v (act m o v)).re = normSq (act m o v))

include hdef hact in
/-- A record that passes through the zero state ends in it. -/
theorem normSq_applyHistory_zero (h : List O) (p : AdaptiveProtocol M O) :
    normSq (applyHistory act p h 0) = 0 := by
  rw [hdef]
  simpa using applyHistory_smul hact (0 : ℂ) h p 0

include hpos hdef hsmul hact hproj in
/-- The probability of a record is the squared norm of the unnormalised final state. -/
theorem probability_eq : ∀ (h : List O) (p : AdaptiveProtocol M O) (v : V), normSq v = 1 →
    p.probability ip act h v = normSq (applyHistory act p h v)
  | [], _, v, hv => by rw [probability, applyHistory, hv]
  | o :: h, p, v, _ => by
    rw [probability, applyHistory]
    cases p.next [] with
    | none => exact ((hdef 0).2 rfl).symm
    | some m =>
      simp only [Option.elim_some, outcomeProbability, postMeasurement, hproj]
      rcases (hpos (act m o v)).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, (hdef _).1 h0.symm, normSq_applyHistory_zero hdef hact]
      · have hs : ‖(((Real.sqrt (normSq (act m o v)))⁻¹ : ℝ) : ℂ)‖ ^ 2 =
            (normSq (act m o v))⁻¹ := by
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt h0.le]
        have hv' : normSq ((((Real.sqrt (normSq (act m o v)))⁻¹ : ℝ) : ℂ) • act m o v) = 1 := by
          rw [hsmul, hs, inv_mul_cancel₀ h0.ne']
        rw [probability_eq h _ _ hv', applyHistory_smul hact, hsmul, hs,
          mul_inv_cancel_left₀ h0.ne']

include hpos hdef hsmul hact hproj in
/-- The state after a possible record is the unnormalised one divided by its norm. -/
theorem finalState_eq : ∀ (h : List O) (p : AdaptiveProtocol M O) (v : V), normSq v = 1 →
    0 < normSq (applyHistory act p h v) →
      p.finalState ip act h v =
        (((Real.sqrt (normSq (applyHistory act p h v)))⁻¹ : ℝ) : ℂ) • applyHistory act p h v
  | [], _, v, hv, _ => by simp [finalState, applyHistory, hv]
  | o :: h, p, v, _, hp => by
    rw [finalState, applyHistory] at *
    cases hn : p.next [] with
    | none => simp [hn, (hdef 0).2 rfl] at hp
    | some m =>
      simp only [hn, Option.elim_some, postMeasurement, outcomeProbability, hproj] at hp ⊢
      have h0 : 0 < normSq (act m o v) := by
        refine (hpos _).lt_of_ne fun h0 => hp.ne' ?_
        rw [(hdef _).1 h0.symm, normSq_applyHistory_zero hdef hact]
      set s : ℝ := (Real.sqrt (normSq (act m o v)))⁻¹
      have hs0 : 0 < s := inv_pos.2 (Real.sqrt_pos.2 h0)
      have hs : ‖(s : ℂ)‖ ^ 2 = s ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hs2 : s ^ 2 = (normSq (act m o v))⁻¹ := by rw [inv_pow, Real.sq_sqrt h0.le]
      have hv' : normSq ((s : ℂ) • act m o v) = 1 := by
        rw [hsmul, hs, hs2, inv_mul_cancel₀ h0.ne']
      rw [finalState_eq h _ _ hv' (by
        rw [applyHistory_smul hact, hsmul, hs]; exact mul_pos (sq_pos_of_pos hs0) hp),
        applyHistory_smul hact, hsmul, hs, smul_smul]
      congr 1
      rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs0.le, ← Complex.ofReal_mul, mul_inv]
      congr 1
      field_simp

/-- The sum over the records of length `n` at which the protocol goes on of the squared norms of
the unnormalised states. -/
noncomputable def notHaltedWeight [Fintype O] (normSq : V → ℝ) (act : M → O → V → V)
    (p : AdaptiveProtocol M O) (n : ℕ) (v : V) : ℝ :=
  ∑ f : Fin n → O,
    if (p.next (List.ofFn f)).isSome then normSq (applyHistory act p (List.ofFn f) v) else 0

variable [Fintype O]

include hpos hdef hsmul hact hproj in
/-- The probability of not having halted, in unnormalised states. -/
theorem notHaltedProbability_eq (p : AdaptiveProtocol M O) (n : ℕ) {v : V} (hv : normSq v = 1) :
    p.notHaltedProbability ip act n v = notHaltedWeight normSq act p n v := by
  have hset : {h : List O | h.length = n ∧ (p.next h).isSome} =
      List.ofFn '' {f : Fin n → O | (p.next (List.ofFn f)).isSome} := by
    ext h
    constructor
    · rintro ⟨rfl, hh⟩
      exact ⟨h.get, by simpa using hh, List.ofFn_get h⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨List.length_ofFn, hf⟩
  rw [notHaltedProbability, hset, finsum_mem_image List.ofFn_injective.injOn,
    finsum_mem_eq_toFinset_sum, notHaltedWeight, ← Finset.sum_filter, Set.toFinset_ofPred]
  exact Finset.sum_congr rfl fun f _ => probability_eq hpos hdef hsmul hact hproj _ p v hv

/-- One step of the weight of not having halted. -/
theorem notHaltedWeight_succ (h0 : normSq 0 = 0) (p : AdaptiveProtocol M O) (n : ℕ) (v : V) :
    notHaltedWeight normSq act p (n + 1) v = (p.next []).elim 0 fun m =>
      ∑ o, notHaltedWeight normSq act (p.afterFirst o) n (act m o v) := by
  simp only [notHaltedWeight]
  rw [← (Fin.consEquiv fun _ => O).sum_comp, Fintype.sum_prod_type]
  cases hn : p.next [] with
  | none =>
    refine Finset.sum_eq_zero fun o _ => Finset.sum_eq_zero fun f _ => ?_
    simp [Fin.consEquiv, applyHistory, hn, h0]
  | some m =>
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun f _ => ?_
    simp [Fin.consEquiv, applyHistory, hn, afterFirst]
    rfl

omit [Fintype O] in
/-- A record with a nonzero state at which the protocol halts is a halted history. -/
theorem halted_of_applyHistory_ne_zero : ∀ (h : List O) (p : AdaptiveProtocol M O) (v : V),
    p.next h = none → applyHistory act p h v ≠ 0 → TensorCat.Measurement.Halted p.next h
  | [], _, _, hn, _ => hn
  | o :: h, p, v, hn, hv => by
    cases hm : p.next [] with
    | none => simp [applyHistory, hm] at hv
    | some m =>
      refine ⟨by simp [hm], halted_of_applyHistory_ne_zero h (p.afterFirst o) (act m o v) hn ?_⟩
      simpa [applyHistory, hm] using hv

end AdaptiveProtocol

open AdaptiveProtocol

section States

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The composite of a state with its adjoint is the square of its norm. -/
theorem comp_dagger_self_eq_stateNormSq {t X : C} [Simple t] (ψ : t ⟶ X) :
    ψ ≫ dagger ψ = (stateNormSq ψ : ℂ) • 𝟙 t := by
  rw [comp_dagger_eq_daggerInner_smul]
  congr 1
  exact Complex.ext rfl (Complex.nonneg_iff.1 (daggerInner_self_nonneg ψ)).2.symm

/-- A state `w` with `w w† = r` has squared norm `r`. -/
theorem stateNormSq_eq_of_comp_dagger {t X : C} [Simple t] {w : t ⟶ X} {r : ℝ}
    (h : w ≫ dagger w = (r : ℂ) • 𝟙 t) : stateNormSq w = r := by
  rw [comp_dagger_self_eq_stateNormSq] at h
  exact_mod_cast smul_id_injective ℂ (id_nonzero t) h

/-- The squared norm of a state is nonnegative. -/
theorem stateNormSq_nonneg {t X : C} [Simple t] (ψ : t ⟶ X) : 0 ≤ stateNormSq ψ :=
  (Complex.nonneg_iff.1 (daggerInner_self_nonneg ψ)).1

/-- Only the zero state has norm zero. -/
theorem stateNormSq_eq_zero_iff {t X : C} [Simple t] (ψ : t ⟶ X) :
    stateNormSq ψ = 0 ↔ ψ = 0 := by
  refine ⟨fun h => IsCStarCat.eq_zero_of_comp_dagger_self ψ ?_, ?_⟩
  · rw [comp_dagger_self_eq_stateNormSq, h, Complex.ofReal_zero, zero_smul]
  · rintro rfl
    exact stateNormSq_eq_of_comp_dagger (by simp)

/-- The squared norm scales as the square of the absolute value. -/
theorem stateNormSq_smul {t X : C} [Simple t] (c : ℂ) (ψ : t ⟶ X) :
    stateNormSq (c • ψ) = ‖c‖ ^ 2 * stateNormSq ψ := by
  refine stateNormSq_eq_of_comp_dagger ?_
  rw [dagger_smul, Linear.smul_comp, Linear.comp_smul, comp_dagger_self_eq_stateNormSq, smul_smul,
    smul_smul, Complex.ofReal_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- An isometry keeps the squared norm. -/
theorem stateNormSq_comp_isometry {t X Y : C} [Simple t] (ψ : t ⟶ X) {E : X ⟶ Y}
    (hE : E ≫ dagger E = 𝟙 X) : stateNormSq (ψ ≫ E) = stateNormSq ψ := by
  refine stateNormSq_eq_of_comp_dagger ?_
  rw [dagger_comp, Category.assoc, ← Category.assoc E, hE, Category.id_comp,
    comp_dagger_self_eq_stateNormSq]

/-- For an orthogonal projection `P` the expectation `⟨ψ|P|ψ⟩` is the squared norm of the
projected state. -/
theorem re_stateInner_comp_projection {t X : C} [Simple t] (ψ : t ⟶ X) {P : X ⟶ X}
    (hP : dagger P = P ∧ P ≫ P = P) : (stateInner ψ (ψ ≫ P)).re = stateNormSq (ψ ≫ P) := by
  rw [stateNormSq, stateInner, stateInner, daggerInner_comp_left, daggerInner_comp_left,
    Category.assoc, hP.1, hP.2]

omit [MonoidalCategory C] [IsFusion ℂ C] [IsCStarFusion C] in
/-- The squared norm on all total charges is that of finitely many summands. -/
theorem totalNormSq_eq_sum [Fintype (SimpleClass C)] {X : C} (Φ : TotalState X) :
    totalNormSq Φ = ∑ c, stateNormSq (Φ c) :=
  finsum_eq_sum_of_fintype _

omit [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] in
/-- Composition with a morphism on one total charge is composition along the history. -/
theorem applyHistory_comp {M O : Type*} {t Y : C} (meas : M → O → (Y ⟶ Y)) :
    ∀ (h : List O) (p : AdaptiveProtocol M O) (Φ : t ⟶ Y),
      applyHistory (fun m o (w : t ⟶ Y) => w ≫ meas m o) p h Φ =
        Φ ≫ TensorCat.Measurement.history meas p.next h
  | [], _, Φ => by
    rw [applyHistory]
    exact (Category.comp_id Φ).symm
  | o :: h, p, Φ => by
    rw [applyHistory, TensorCat.Measurement.history]
    cases p.next [] with
    | none => exact (Limits.comp_zero).symm
    | some m => exact (applyHistory_comp meas h (p.afterFirst o) _).trans (Category.assoc _ _ _)

/-- For an orthogonal projection `P` the expectation `⟨Φ|P|Φ⟩` on all total charges is the
squared norm of the projected state. -/
theorem re_totalInner_applyTotal {X : C} (Φ : TotalState X) {P : X ⟶ X}
    (hP : dagger P = P ∧ P ≫ P = P) :
    (totalInner Φ (applyTotal P Φ)).re = totalNormSq (applyTotal P Φ) := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  rw [totalInner, finsum_eq_sum_of_fintype, Complex.re_sum, totalNormSq_eq_sum]
  exact Finset.sum_congr rfl fun c _ => re_stateInner_comp_projection (Φ c) hP

/-- The weight of not having halted is the compression of the operator `alive`. -/
theorem comp_alive_eq_notHaltedWeight {M O : Type*} [Fintype O] {t Y : C} [Simple t]
    (meas : M → O → (Y ⟶ Y)) : ∀ (n : ℕ) (p : AdaptiveProtocol M O) (Φ : t ⟶ Y),
      Φ ≫ TensorCat.Measurement.alive meas p.next n ≫ dagger Φ =
        (notHaltedWeight stateNormSq (fun m o w => w ≫ meas m o) p n Φ : ℂ) • 𝟙 t
  | 0, p, Φ => by
    cases hn : p.next [] with
    | none => simp [notHaltedWeight, TensorCat.Measurement.alive, hn]
    | some m =>
      simp [notHaltedWeight, TensorCat.Measurement.alive, applyHistory, hn,
        comp_dagger_self_eq_stateNormSq]
  | n + 1, p, Φ => by
    rw [notHaltedWeight_succ ((stateNormSq_eq_zero_iff _).2 rfl)]
    cases hn : p.next [] with
    | none => simp [TensorCat.Measurement.alive, hn]
    | some m =>
      simp only [TensorCat.Measurement.alive, hn, Option.elim_some, Complex.ofReal_sum,
        Finset.sum_smul, Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      refine Eq.trans ?_ (comp_alive_eq_notHaltedWeight meas n (p.afterFirst o) (Φ ≫ meas m o))
      simp only [dagger_comp, Category.assoc]
      rfl

/-- If a protocol compresses along `E` to the scalars `α`, its weight of not having halted on
`ψ E` is `α` times the squared norm of `ψ`. -/
theorem notHaltedWeight_comp {M O : Type*} [Fintype O] {t X Y : C} [Simple t]
    {meas : M → O → (Y ⟶ Y)} {p : AdaptiveProtocol M O} {E : X ⟶ Y} {n : ℕ} {a : ℝ}
    (hal : E ≫ TensorCat.Measurement.alive meas p.next n ≫ dagger E = (a : ℂ) • 𝟙 X)
    (ψ : t ⟶ X) :
    notHaltedWeight stateNormSq (fun m o w => w ≫ meas m o) p n (ψ ≫ E) =
      a * stateNormSq ψ := by
  have h := comp_alive_eq_notHaltedWeight meas n p (ψ ≫ E)
  rw [dagger_comp, show (ψ ≫ E) ≫ TensorCat.Measurement.alive meas p.next n ≫ dagger E ≫
      dagger ψ = ψ ≫ (E ≫ TensorCat.Measurement.alive meas p.next n ≫ dagger E) ≫ dagger ψ by
    simp only [Category.assoc], hal, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    comp_dagger_self_eq_stateNormSq, smul_smul, ← Complex.ofReal_mul] at h
  exact_mod_cast (smul_id_injective ℂ (id_nonzero t) h).symm

/-- A bound on the partial sums bounds the extended sum. -/
theorem tsum_ofReal_le {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) {B : ℝ}
    (hB : ∀ N, ∑ k ∈ Finset.range N, α k ≤ B) :
    ∑' k, ENNReal.ofReal (α k) ≤ (B.toNNReal : ENNReal) := by
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hα k]
  exact ENNReal.ofReal_le_ofReal (hB N)

/-- The normalised multiple of a unit state is the state times the phase of the factor. -/
theorem inv_norm_smul_eq_exp {W : Type*} [AddCommGroup W] [Module ℂ W] {c : ℂ} (hc : c ≠ 0)
    (x : W) : (((Real.sqrt (‖c‖ ^ 2))⁻¹ : ℝ) : ℂ) • c • x =
      Complex.exp ((c.arg : ℂ) * Complex.I) • x := by
  have h : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc)
  rw [smul_smul, Real.sqrt_sq (norm_nonneg c), Complex.ofReal_inv]
  congr 1
  refine mul_left_cancel₀ h ?_
  rw [mul_inv_cancel_left₀ h, Complex.norm_mul_exp_arg_mul_I]

omit [MonoidalCategory C] [IsFusion ℂ C] [IsCStarFusion C] in
/-- A protocol that carries `E` to multiples of `F` has a factor for each record. -/
theorem exists_factor_of_carries {M O : Type*} {X Y : C}
    {meas : M → O → (Y ⟶ Y)} {next : List O → Option M} {E F : X ⟶ Y} [Fintype O]
    (hp : TensorCat.Measurement.Carries meas next E F) :
    ∃ c : List O → ℂ, ∀ h, TensorCat.Measurement.Halted next h →
      E ≫ TensorCat.Measurement.history meas next h = c h • F := by
  classical
  choose c hc using hp.1
  exact ⟨fun h => if hd : TensorCat.Measurement.Halted next h then c h hd else 0,
    fun h hd => by simp only [dif_pos hd, hc h hd]⟩

/-- A protocol that carries an isometry `E` to multiples `c h F` of an isometry `F`, one for each
record `h`, halts with probability one from each unit state `ψ E`, in a bounded expected number of
steps, and leaves `ψ F` up to the phases of the factors. -/
theorem arg_phase_of_carries {M O : Type*} [Fintype O] {X Y : C}
    {meas : M → O → (Y ⟶ Y)} {p : AdaptiveProtocol M O} {E F : X ⟶ Y}
    (hp : TensorCat.Measurement.Carries meas p.next E F)
    (hmeas : ∀ m o, dagger (meas m o) = meas m o ∧ meas m o ≫ meas m o = meas m o)
    (hE : E ≫ dagger E = 𝟙 X) (hF : F ≫ dagger F = 𝟙 X) {c : List O → ℂ}
    (hc : ∀ h, TensorCat.Measurement.Halted p.next h →
      E ≫ TensorCat.Measurement.history meas p.next h = c h • F) :
    ∃ B : NNReal, ∀ (t : C) [Simple t] (ψ : t ⟶ X), IsUnitState ψ →
      Tendsto (fun k => p.notHaltedProbability stateInner (fun m o w => w ≫ meas m o) k (ψ ≫ E))
        atTop (𝓝 0) ∧
      p.expectedSteps stateInner (fun m o w => w ≫ meas m o) (ψ ≫ E) ≤ B ∧
      ∀ h, p.HaltsWith stateInner (fun m o w => w ≫ meas m o) h (ψ ≫ E) →
        p.finalState stateInner (fun m o w => w ≫ meas m o) h (ψ ≫ E) =
          Complex.exp (((c h).arg : ℂ) * Complex.I) • (ψ ≫ F) := by
  obtain ⟨-, α, B, hα, hB, hal⟩ := hp
  refine ⟨B.toNNReal, fun t _ ψ hψ => ?_⟩
  have hunit : stateNormSq (ψ ≫ E) = 1 := (stateNormSq_comp_isometry ψ hE).trans hψ
  have hact : ∀ (m : M) (o : O) (z : ℂ) (w : t ⟶ Y), (z • w) ≫ meas m o = z • (w ≫ meas m o) :=
    fun m o z w => Linear.smul_comp _ _ _ _ _ _
  have hweight : ∀ k, p.notHaltedProbability stateInner (fun m o w => w ≫ meas m o) k (ψ ≫ E) =
      α k := fun k => by
    rw [notHaltedProbability_eq stateNormSq_nonneg stateNormSq_eq_zero_iff stateNormSq_smul hact
      (fun m o w => re_stateInner_comp_projection w (hmeas m o))
      p k hunit, notHaltedWeight_comp (hal k), hψ, mul_one]
  refine ⟨?_, ?_, fun h ⟨hn, hpos⟩ => ?_⟩
  · simp only [hweight]
    exact (summable_of_sum_range_le hα hB).tendsto_atTop_zero
  · simp only [expectedSteps_eq_tsum, hweight]
    exact tsum_ofReal_le hα hB
  · rw [probability_eq stateNormSq_nonneg stateNormSq_eq_zero_iff stateNormSq_smul hact
      (fun m o w => re_stateInner_comp_projection w (hmeas m o)) h p _
      hunit] at hpos
    have hd : TensorCat.Measurement.Halted p.next h :=
      halted_of_applyHistory_ne_zero h p (ψ ≫ E) hn fun h0 => by
        rw [(stateNormSq_eq_zero_iff _).2 h0] at hpos
        exact hpos.false
    rw [finalState_eq stateNormSq_nonneg stateNormSq_eq_zero_iff stateNormSq_smul hact
      (fun m o w => re_stateInner_comp_projection w (hmeas m o)) h p _
      hunit hpos]
    simp only [applyHistory_comp, Category.assoc, hc h hd, Linear.comp_smul, stateNormSq_smul,
      stateNormSq_comp_isometry ψ hF, show stateNormSq ψ = 1 from hψ, mul_one] at hpos ⊢
    exact inv_norm_smul_eq_exp (by rintro h0; simp [h0] at hpos) _

/-- A protocol that carries an isometry `E` to multiples of an isometry `F` halts with
probability one from each unit state `ψ E`, in a bounded expected number of steps, and leaves
`ψ F` up to a phase that depends only on the record. -/
theorem exists_phase_of_carries {M O : Type*} [Fintype O] {X Y : C}
    {meas : M → O → (Y ⟶ Y)} {p : AdaptiveProtocol M O} {E F : X ⟶ Y}
    (hp : TensorCat.Measurement.Carries meas p.next E F)
    (hmeas : ∀ m o, dagger (meas m o) = meas m o ∧ meas m o ≫ meas m o = meas m o)
    (hE : E ≫ dagger E = 𝟙 X) (hF : F ≫ dagger F = 𝟙 X) :
    ∃ (B : NNReal) (θ : List O → ℝ), ∀ (t : C) [Simple t] (ψ : t ⟶ X), IsUnitState ψ →
      Tendsto (fun k => p.notHaltedProbability stateInner (fun m o w => w ≫ meas m o) k (ψ ≫ E))
        atTop (𝓝 0) ∧
      p.expectedSteps stateInner (fun m o w => w ≫ meas m o) (ψ ≫ E) ≤ B ∧
      ∀ h, p.HaltsWith stateInner (fun m o w => w ≫ meas m o) h (ψ ≫ E) →
        p.finalState stateInner (fun m o w => w ≫ meas m o) h (ψ ≫ E) =
          Complex.exp ((θ h : ℂ) * Complex.I) • (ψ ≫ F) := by
  obtain ⟨c, hc⟩ := exists_factor_of_carries hp
  obtain ⟨B, hB⟩ := arg_phase_of_carries hp hmeas hE hF hc
  exact ⟨B, fun h => (c h).arg, hB⟩

omit [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] in
/-- Along a protocol the total charges evolve separately. -/
theorem applyHistory_applyTotal {M O : Type*} {Y : C} (meas : M → O → (Y ⟶ Y)) :
    ∀ (h : List O) (p : AdaptiveProtocol M O) (Φ : TotalState Y),
      applyHistory (fun m o w => applyTotal (meas m o) w) p h Φ =
        applyTotal (TensorCat.Measurement.history meas p.next h) Φ
  | [], _, Φ => by
    rw [applyHistory]
    exact funext fun c => (Category.comp_id (Φ c)).symm
  | o :: h, p, Φ => by
    rw [applyHistory, TensorCat.Measurement.history]
    cases p.next [] with
    | none =>
      funext x
      simp [applyTotal]
    | some m =>
      exact (applyHistory_applyTotal meas h (p.afterFirst o) _).trans
        (funext fun c => Category.assoc _ _ _)

/-- A protocol that carries an isometry `E` to multiples of an isometry `F` halts with
probability one from each unit state `E ψ` of all total charges, in a bounded expected number of
steps, and leaves `F ψ` up to a phase that depends only on the record. -/
theorem exists_phase_of_carries_total {M O : Type*} [Fintype O] {X Y : C}
    {meas : M → O → (Y ⟶ Y)} {p : AdaptiveProtocol M O} {E F : X ⟶ Y}
    (hp : TensorCat.Measurement.Carries meas p.next E F)
    (hmeas : ∀ m o, dagger (meas m o) = meas m o ∧ meas m o ≫ meas m o = meas m o)
    (hE : E ≫ dagger E = 𝟙 X) (hF : F ≫ dagger F = 𝟙 X) :
    ∃ (B : NNReal) (θ : List O → ℝ), ∀ ψ : TotalState X, totalNormSq ψ = 1 →
      Tendsto (fun k => p.notHaltedProbability totalInner
          (fun m o w => applyTotal (meas m o) w) k (applyTotal E ψ)) atTop (𝓝 0) ∧
      p.expectedSteps totalInner (fun m o w => applyTotal (meas m o) w) (applyTotal E ψ) ≤ B ∧
      ∀ h, p.HaltsWith totalInner (fun m o w => applyTotal (meas m o) w) h (applyTotal E ψ) →
        p.finalState totalInner (fun m o w => applyTotal (meas m o) w) h (applyTotal E ψ) =
          Complex.exp ((θ h : ℂ) * Complex.I) • applyTotal F ψ := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  obtain ⟨hh, α, B, hα, hB, hal⟩ := hp
  choose c hc using hh
  refine ⟨B.toNNReal, fun h => if hd : TensorCat.Measurement.Halted p.next h then (c h hd).arg
    else 0, fun ψ hψ => ?_⟩
  have hnonneg : ∀ w : TotalState Y, 0 ≤ totalNormSq w := fun w => by
    rw [totalNormSq_eq_sum]
    exact Finset.sum_nonneg fun c _ => stateNormSq_nonneg _
  have hdef : ∀ w : TotalState Y, totalNormSq w = 0 ↔ w = 0 := fun w => by
    rw [totalNormSq_eq_sum, Finset.sum_eq_zero_iff_of_nonneg fun c _ => stateNormSq_nonneg _]
    simp [stateNormSq_eq_zero_iff, funext_iff]
  have hsmul : ∀ (z : ℂ) (w : TotalState Y), totalNormSq (z • w) = ‖z‖ ^ 2 * totalNormSq w :=
    fun z w => by
      simp only [totalNormSq_eq_sum, Pi.smul_apply, stateNormSq_smul, Finset.mul_sum]
  have hact : ∀ (m : M) (o : O) (z : ℂ) (w : TotalState Y),
      applyTotal (meas m o) (z • w) = z • applyTotal (meas m o) w :=
    fun m o z w => funext fun c => Linear.smul_comp _ _ _ _ _ _
  have hiso : ∀ {G : X ⟶ Y}, G ≫ dagger G = 𝟙 X → totalNormSq (applyTotal G ψ) = 1 := by
    intro G hG
    rw [← hψ, totalNormSq_eq_sum, totalNormSq_eq_sum]
    exact Finset.sum_congr rfl fun c _ => stateNormSq_comp_isometry _ hG
  have hunit := hiso hE
  have hweight : ∀ k, p.notHaltedProbability totalInner (fun m o w => applyTotal (meas m o) w) k
      (applyTotal E ψ) = α k := fun k => by
    calc p.notHaltedProbability totalInner (fun m o w => applyTotal (meas m o) w) k
          (applyTotal E ψ)
        = ∑ c, notHaltedWeight stateNormSq (fun m o w => w ≫ meas m o) p k (ψ c ≫ E) := by
          rw [notHaltedProbability_eq hnonneg hdef hsmul hact (fun m o w => re_totalInner_applyTotal w (hmeas m o)) p k hunit, notHaltedWeight]
          simp only [notHaltedWeight, applyHistory_applyTotal, totalNormSq_eq_sum,
            applyHistory_comp, applyTotal]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun f _ => by split_ifs <;> simp
      _ = α k := by
          rw [totalNormSq_eq_sum] at hψ
          rw [Finset.sum_congr rfl fun c _ => notHaltedWeight_comp (hal k) (ψ c), ← Finset.mul_sum,
            hψ, mul_one]
  refine ⟨?_, ?_, fun h ⟨hn, hpos⟩ => ?_⟩
  · simp only [hweight]
    exact (summable_of_sum_range_le hα hB).tendsto_atTop_zero
  · simp only [expectedSteps_eq_tsum, hweight]
    exact tsum_ofReal_le hα hB
  · rw [probability_eq hnonneg hdef hsmul hact (fun m o w => re_totalInner_applyTotal w (hmeas m o)) h p _ hunit] at hpos
    have hd : TensorCat.Measurement.Halted p.next h :=
      halted_of_applyHistory_ne_zero h p (applyTotal E ψ) hn fun h0 => by
        rw [(hdef _).2 h0] at hpos
        exact hpos.false
    have heq : applyTotal (TensorCat.Measurement.history meas p.next h) (applyTotal E ψ) =
        c h hd • applyTotal F ψ := funext fun x => by
      simp [applyTotal, hc h hd, Linear.comp_smul]
    rw [finalState_eq hnonneg hdef hsmul hact (fun m o w => re_totalInner_applyTotal w (hmeas m o)) h p _ hunit hpos]
    simp only [dif_pos hd]
    simp only [applyHistory_applyTotal, heq, hsmul, hiso hF, mul_one] at hpos ⊢
    exact inv_norm_smul_eq_exp (by rintro h0; simp [h0] at hpos) _

end States

end Anyon
