import Canon.Anyon.MeasurementOnly
import Canon.Anyon.MeasurementOnly.Layout.Sanity
import Canon.Anyon.MeasurementOnly.Points.Sanity
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.CStar.NormalizedPairing
import Canon.Lemmas.Anyon.MeasurementOnly.Dual
import Canon.Lemmas.Anyon.MeasurementOnly.NonScalarBraiding
import Canon.Lemmas.Anyon.MeasurementOnly.Simulability
import Canon.Lemmas.Anyon.MeasurementOnly.BraidMor
import Canon.Lemmas.Anyon.UnitaryDual
import Canon.Lemmas.FusionMat.PositiveDagger

/-!
# Tests for simulation by measurements

The identity and its multiples by a phase are simulated, with no measurement at all, as soon as
there is a computational anyon; with none nothing is. In a unitary braided fusion category the
probabilities of the outcomes of a pairwise measurement add up to one, so a protocol that never
halts with positive probability never halts, and twice the identity is not simulated.  As the
pairs are restored, composites and repetitions of braids are simulated too; on three Fibonacci
anyons the two orders of the two exchanges are simulated and differ.
-/

namespace Anyon.SimulationSanity

universe v u w

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open Braid (BraidGroup)
open Filter Topology

section Generic

variable {V : Type v} [AddCommGroup V] [Module ℂ V] {M : Type u} {O : Type w} [Fintype O]
  {q : V → ℝ} {ip : V → V → ℂ} {act : M → O → V → V}

/-- If the outcomes of every measurement have probabilities adding up to the squared norm, then a
protocol none of whose records of positive probability halts has not halted after `n` steps with
probability `1`, for every `n`. -/
theorem notHalted_eq_one (hq : ∀ v, 0 ≤ q v) (hsmul : ∀ (c : ℂ) v, q (c • v) = Complex.normSq c * q v)
    (hsum : ∀ m v, ∑ o, q (act m o v) = q v)
    (hip : ∀ m o v, (ip v (act m o v)).re = q (act m o v)) :
    ∀ (n : ℕ) (p : AdaptiveProtocol M O) (v : V), q v = 1 →
      (∀ h, ¬ p.HaltsWith ip act h v) → p.notHaltedProbability ip act n v = 1 := by
  have hpost : ∀ m o v, 0 < q (act m o v) → q (postMeasurement ip (act m o) v) = 1 := by
    intro m o v hv
    rw [postMeasurement, outcomeProbability, hip, hsmul, Complex.normSq_ofReal, ← mul_inv,
      Real.mul_self_sqrt hv.le, inv_mul_cancel₀ hv.ne']
  have key : ∀ (n : ℕ) (p : AdaptiveProtocol M O) (v : V), q v = 1 →
      (∀ h, ¬ p.HaltsWith ip act h v) →
      ∑ f : Fin n → O, p.probability ip act (List.ofFn f) v = 1 := by
    intro n
    induction n with
    | zero => intro p v _ _; simp [AdaptiveProtocol.probability]
    | succ n ih =>
      intro p v hv hh
      rcases hm : p.next [] with _ | m
      · exact absurd ⟨hm, zero_lt_one⟩ (hh [])
      · rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) => O), Fintype.sum_prod_type]
        calc ∑ o, ∑ f : Fin n → O,
              p.probability ip act (List.ofFn (Fin.consEquiv (fun _ => O) (o, f))) v
            = ∑ o, q (act m o v) := by
              refine Finset.sum_congr rfl fun o _ => ?_
              have : ∀ f : Fin n → O,
                  p.probability ip act (List.ofFn (Fin.consEquiv (fun _ => O) (o, f))) v =
                    q (act m o v) * (p.afterFirst o).probability ip act (List.ofFn f)
                      (postMeasurement ip (act m o) v) := fun f => by
                rw [List.ofFn_succ]
                simp [Fin.consEquiv, AdaptiveProtocol.probability, hm, outcomeProbability, hip]
              rw [Finset.sum_congr rfl fun f _ => this f, ← Finset.mul_sum]
              rcases (hq (act m o v)).lt_or_eq with hpos | h0
              · rw [ih _ _ (hpost m o v hpos) ?_, mul_one]
                intro h hh'
                refine hh (o :: h) ⟨hh'.1, ?_⟩
                simp only [AdaptiveProtocol.probability, hm, Option.elim_some, outcomeProbability, hip]
                exact mul_pos hpos hh'.2
              · rw [← h0, zero_mul]
          _ = 1 := by rw [hsum, hv]
  intro n p v hv hh
  rw [AdaptiveProtocol.notHaltedProbability, ← key n p v hv hh]
  rw [finsum_mem_inter_support_eq (t := Set.range fun f : Fin n → O => List.ofFn f)]
  · rw [finsum_mem_range List.ofFn_injective, finsum_eq_sum_of_fintype]
  · ext h
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Function.mem_support, Set.mem_range]
    constructor
    · rintro ⟨⟨hl, -⟩, hne⟩
      subst hl
      exact ⟨⟨fun i => h.get i, List.ofFn_get h⟩, hne⟩
    · rintro ⟨⟨f, rfl⟩, hne⟩
      refine ⟨⟨List.length_ofFn, ?_⟩, hne⟩
      rw [Option.isSome_iff_ne_none]
      intro hnone
      have hnn : ∀ (h : List O) (p : AdaptiveProtocol M O) (v : V),
          0 ≤ p.probability ip act h v := by
        intro h
        induction h with
        | nil => exact fun _ _ => zero_le_one
        | cons o h ih =>
          intro p v
          rcases hm : p.next [] with _ | m
          · simp [AdaptiveProtocol.probability, hm]
          · simp only [AdaptiveProtocol.probability, hm, Option.elim_some, outcomeProbability, hip]
            exact mul_nonneg (hq _) (ih _ _)
      exact hh _ ⟨hnone, lt_of_le_of_ne (hnn _ p v) (Ne.symm hne)⟩

end Generic

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

omit [BraidedCategory C] in
/-- The squared norm scales by the squared absolute value. -/
theorem totalNormSq_smul {X : C} (c : ℂ) (Φ : TotalState X) :
    totalNormSq (c • Φ) = Complex.normSq c * totalNormSq Φ := by
  have := SimpleClass.finite_of_isFiniteAbelian (k := ℂ) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  have h1 : ∀ d, stateNormSq ((c • Φ) d) = Complex.normSq c * stateNormSq (Φ d) := fun d => by
    rw [Pi.smul_apply, stateNormSq, stateNormSq, stateInner, stateInner, daggerInner_smul_left,
      daggerInner_smul_right, ← mul_assoc, Complex.mul_conj]
    simp
  rw [totalNormSq, totalNormSq, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => h1 d

omit [BraidedCategory C] in
/-- The squared norm is that of the inner product of all total charges. -/
theorem totalInner_self {X : C} (Φ : TotalState X) : (totalInner Φ Φ).re = totalNormSq Φ := by
  have := SimpleClass.finite_of_isFiniteAbelian (k := ℂ) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  rw [totalInner, totalNormSq, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Complex.re_sum]
  rfl

omit [BraidedCategory C] in
/-- The squared norm is not negative. -/
theorem totalNormSq_nonneg {X : C} (Φ : TotalState X) : 0 ≤ totalNormSq Φ :=
  finsum_nonneg fun d => (Complex.nonneg_iff.mp (daggerInner_self_nonneg (Φ d))).1

/-- The probabilities of the outcomes of a pairwise measurement add up to the squared norm. -/
theorem sum_pairwiseEffect [IsUnitaryBraidedFusion C] [Fintype (SimpleClass C)] {N : ℕ}
    (x : Fin N → C) (γ : PairCurve N) (Φ : TotalState (chargeObj x))
    (hid : ∑ z, curveProj z γ x = 𝟙 (chargeObj x))
    (hidem : ∀ z, curveProj z γ x ≫ curveProj z γ x = curveProj z γ x) :
    ∑ z, totalNormSq (pairwiseEffect x γ z Φ) = totalNormSq Φ := by
  have h1 : ∀ z d, stateNormSq (Φ d ≫ curveProj z γ x) =
      (daggerInner (Φ d ≫ curveProj z γ x) (Φ d)).re := fun z d => by
    rw [stateNormSq, stateInner]
    conv_lhs => rw [daggerInner_comp_left, PointsSanity.dagger_curveProj, Category.assoc, hidem]
    rw [daggerInner_comp_left, PointsSanity.dagger_curveProj]
  simp only [totalNormSq, finsum_eq_sum_of_fintype, pairwiseEffect, applyTotal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_congr rfl fun z _ => h1 z d, ← Complex.re_sum, ← daggerInner_sum_left,
    ← Preadditive.comp_sum, hid, Category.comp_id]
  rfl

/-- A unit complex multiple of the identity is simulated without any measurement. -/
theorem isMeasurementSimulable_phase {n : ℕ} (hn : 1 ≤ n) (b : Fin n → C)
    (hb : ∀ i, Simple (b i)) (φ : ℝ) :
    IsMeasurementSimulable b (Complex.exp ((φ : ℂ) * Complex.I) • 𝟙 (chargeObj b)) := by
  have := hb ⟨0, hn⟩
  obtain ⟨x', ⟨p₀⟩⟩ := IsMultitensor.exists_rightDual ℂ (b ⟨0, hn⟩)
  obtain ⟨q, d, -, h1, h2⟩ := exists_exactPairing_normalized p₀
  let p : UnitaryDual (b ⟨0, hn⟩) := ⟨x', q.coevaluation', dagger q.evaluation',
    by rw [dagger_dagger]; exact q.evaluation_coevaluation',
    by rw [dagger_dagger]; exact q.coevaluation_evaluation',
    by rw [dagger_dagger, h1, h2]⟩
  let L : List (Slot C) := anyonSlots (List.ofFn b) fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact hb i
  let l : List (Slot C) := .pair (hb ⟨0, hn⟩) p :: L
  have hl : computationalCharges l = List.ofFn b := computationalCharges_map_anyon _ _
  refine ⟨l, hl, ?_, ?_, AdaptiveProtocol.ofList [], fun _ => -φ, ?_, fun ψ hψ => ⟨?_, ?_⟩⟩
  · exact List.cons_ne_nil _ _
  · intro x hx
    change x ∈ b ⟨0, hn⟩ :: ancillaryCharges L at hx
    rw [ancillaryCharges_map_anyon, List.mem_singleton] at hx
    exact ⟨_, hx.symm⟩
  · simp [AdaptiveProtocol.expectedSteps_eq_tsum, AdaptiveProtocol.notHaltedProbability,
      AdaptiveProtocol.ofList]
  · simp [AdaptiveProtocol.notHaltedProbability, AdaptiveProtocol.ofList]
  · intro h hh
    match h with
    | [] =>
      change applyTotal (layoutPreparation b l hl) ψ = _
      funext d
      simp [applyTotal, smul_smul, ← Complex.exp_add]
    | o :: h =>
      have := hh.2
      simp [AdaptiveProtocol.probability, AdaptiveProtocol.ofList] at this

/-- The identity is simulated. -/
theorem isMeasurementSimulable_id {n : ℕ} (hn : 1 ≤ n) (b : Fin n → C) (hb : ∀ i, Simple (b i)) :
    IsMeasurementSimulable b (𝟙 (chargeObj b)) := by
  have h := isMeasurementSimulable_phase hn b hb 0
  simpa using h

/-- Without a computational anyon nothing is simulated: there is no charge for the ancillary
pairs. -/
theorem not_isMeasurementSimulable_zero (b : Fin 0 → C) (U : chargeObj b ⟶ chargeObj b) :
    ¬ IsMeasurementSimulable b U := by
  rintro ⟨l, -, hne, hmem, -⟩
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨i, -⟩ := hmem x hx
  exact i.elim0

/-- The braids that keep the charges: every braid for equal charges, and the trivial one for any
charges. -/
theorem chargePreservingBraid_examples {n : ℕ} (a : C) (g : BraidGroup n) (b : Fin n → C) :
    (∃ g' : ChargePreservingBraid (fun _ : Fin n => a), g'.1 = g) ∧
      ∃ g' : ChargePreservingBraid b, g'.1 = 1 :=
  ⟨⟨⟨g, fun _ => rfl⟩, rfl⟩, ⟨⟨1, fun i => by simp⟩, rfl⟩⟩

/-- The exchange of two different charges does not keep the charges. -/
theorem not_chargePreserving (a b : C) (h : a ≠ b) :
    ∀ g : ChargePreservingBraid ![a, b], g.1 ≠ BraidGroup.σ 0 := by
  intro g hg
  have h0 := g.2 0
  rw [hg, BraidGroup.toPerm, BraidGroup.lift_σ] at h0
  exact h (by simpa [BraidGroup.adjSwap] using h0.symm)

/-- A circuit applies its first braid first and is the action of the product. -/
theorem circuitMor_values {n : ℕ} (b : Fin n → C) (g g' : ChargePreservingBraid b)
    (h : ∀ i, b (BraidGroup.toPerm n (g'.1 * g.1) i) = b i) :
    circuitMor b [] = 𝟙 _ ∧ circuitMor b [g] = braidMor g.1 b b g.2 ∧
      circuitMor b [g, g'] = braidMor (g'.1 * g.1) b b h := by
  refine ⟨rfl, Category.comp_id _, ?_⟩
  rw [braidMor_mul g'.1 g.1 b b b g.2 g'.2 h]
  exact congrArg (braidMor g.1 b b g.2 ≫ ·) (Category.comp_id _)

/-- An outcome of a pairwise measurement acts in every sector by the projection of its curve. -/
theorem pairwiseEffect_apply {N : ℕ} (x : Fin N → C) (γ : PairCurve N) (z c : SimpleClass C)
    (Φ : TotalState (chargeObj x)) :
    pairwiseEffect x γ z Φ c = Φ c ≫ curveProj z γ x := rfl

/-- The product of vacuum outcomes of a list of segment measurements: the operator of the fixed
list is the effect of the first pair, then that of the second. -/
theorem applyHistory_segmentEffect {N : ℕ} (x : Fin N → C) (ij kl : Fin N × Fin N) {t y z : C}
    (φ : t ⟶ y ⊗ (chargeObj x ⊗ z)) :
    (AdaptiveProtocol.ofList [ij, kl]).applyHistory
        (fun (m : Fin N × Fin N) c => segmentEffect c x m.1 m.2)
        [SimpleClass.unit ℂ C, SimpleClass.unit ℂ C] φ =
      segmentEffect (SimpleClass.unit ℂ C) x kl.1 kl.2
        (segmentEffect (SimpleClass.unit ℂ C) x ij.1 ij.2 φ) := by
  simp [AdaptiveProtocol.applyHistory, AdaptiveProtocol.afterFirst, AdaptiveProtocol.ofList]

/-- The preparation of a layout of anyons alone is the identification of equal products. -/
theorem layoutPreparation_anyon (a : C) [ha : Simple a] :
    layoutPreparation (fun _ : Fin 1 => a) [.anyon ha] rfl = 𝟙 (a ⊗ 𝟙_ C) := by
  change eqToHom _ ≫ (a ◁ 𝟙 (𝟙_ C)) ≫ eqToHom _ = 𝟙 (a ⊗ 𝟙_ C)
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)

/-- The state after a possible complete run from a unit state is a unit state. -/
theorem totalNormSq_finalState {M : Type} {O : Type w} {X : C}
    (act : M → O → TotalState X → TotalState X)
    (hip : ∀ m o v, (totalInner v (act m o v)).re = totalNormSq (act m o v)) : ∀ (h : List O) (p : AdaptiveProtocol M O)
    (v : TotalState X), totalNormSq v = 1 → 0 < p.probability totalInner act h v →
      totalNormSq (p.finalState totalInner act h v) = 1
  | [], _, _, hv, _ => hv
  | o :: h, p, v, _, hp => by
    rcases hm : p.next [] with _ | m
    · simp [AdaptiveProtocol.probability, hm] at hp
    · simp only [AdaptiveProtocol.probability, hm, Option.elim_some, outcomeProbability, hip] at hp
      have h0 : 0 < totalNormSq (act m o v) := by
        refine lt_of_le_of_ne (totalNormSq_nonneg _) fun h0 => ?_
        rw [← h0, zero_mul] at hp
        exact lt_irrefl 0 hp
      simp only [AdaptiveProtocol.finalState, hm, Option.elim_some]
      refine totalNormSq_finalState act hip h _ _ ?_ (pos_of_mul_pos_right hp h0.le)
      rw [postMeasurement, outcomeProbability, hip, totalNormSq_smul, Complex.normSq_ofReal, ← mul_inv,
        Real.mul_self_sqrt h0.le, inv_mul_cancel₀ h0.ne']

/-- A simulated operation keeps the norm of every unit computational state: some complete run
has positive probability, and it ends in a unit state. -/
theorem totalNormSq_of_isMeasurementSimulable [IsUnitaryBraidedFusion C] {n : ℕ} {b : Fin n → C}
    {U : chargeObj b ⟶ chargeObj b} (hU : IsMeasurementSimulable b U)
    (ψ : TotalState (chargeObj b)) (hψ : totalNormSq ψ = 1) :
    totalNormSq (applyTotal U ψ) = 1 := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian (k := ℂ) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  obtain ⟨l, hl, -, -, P, θ, -, hP⟩ := hU
  obtain ⟨h0, hend⟩ := hP ψ hψ
  have hiso : ∀ {X Y : C} (Φ : TotalState X) (g : X ⟶ Y), g ≫ dagger g = 𝟙 X →
      totalNormSq (applyTotal g Φ) = totalNormSq Φ := fun {X Y} Φ g hg => by
    rw [totalNormSq_eq_sum, totalNormSq_eq_sum]
    exact Finset.sum_congr rfl fun d _ => stateNormSq_comp_isometry (Φ d) hg
  have hprep : layoutPreparation _ l hl ≫ dagger (layoutPreparation _ l hl) = 𝟙 _ := by
    simp only [layoutPreparation, dagger_comp, dagger_eqToHom, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (prepare l), LayoutSanity.prepare_isometry, Category.id_comp,
      eqToHom_trans, eqToHom_refl]
  have hv : totalNormSq (applyTotal (layoutPreparation _ l hl) ψ) = 1 :=
    (hiso ψ _ hprep).trans hψ
  have hproj : ∀ (γ : PairCurve (allCharges l).length) (z : SimpleClass C)
      (v : TotalState (chargeObj (allCharges l).get)),
      (totalInner v (pairwiseEffect (allCharges l).get γ z v)).re =
        totalNormSq (pairwiseEffect (allCharges l).get γ z v) :=
    fun γ z v => re_totalInner_applyTotal v ⟨dagger_curveProj z γ _, curveProj_comp_self z γ _⟩
  by_cases hrun : ∃ h, P.HaltsWith totalInner (pairwiseEffect (allCharges l).get) h
      (applyTotal (layoutPreparation _ l hl) ψ)
  · obtain ⟨h, hh⟩ := hrun
    have h1 := totalNormSq_finalState _ hproj h P _ hv hh.2
    have h2 : applyTotal (U ≫ layoutPreparation _ l hl) ψ =
        applyTotal (layoutPreparation _ l hl) (applyTotal U ψ) :=
      funext fun d => (Category.assoc (ψ d) U _).symm
    rwa [hend h hh, totalNormSq_smul, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
      one_pow, one_mul, h2, hiso _ _ hprep] at h1
  · push Not at hrun
    have h1 : ∀ k, P.notHaltedProbability totalInner (pairwiseEffect (allCharges l).get) k
        (applyTotal (layoutPreparation _ l hl) ψ) = 1 := fun k =>
      notHalted_eq_one (fun v => totalNormSq_nonneg v) (fun c v => totalNormSq_smul c v)
        (fun γ v => sum_pairwiseEffect _ γ v (PointsSanity.sum_curveProj γ _)
          (fun z => (PointsSanity.curveProj_idempotent z γ _).1)) hproj k P _ hv hrun
    exact absurd (tendsto_nhds_unique h0 (by simpa only [h1] using tendsto_const_nhds))
      zero_ne_one

/-- As the pairs are restored, they serve again: a composite of two charge-preserving braids is
simulated, and so is a braid repeated any number of times. -/
theorem isMeasurementSimulable_composites [IsUnitaryBraidedFusion C] {n : ℕ} (hn : 1 ≤ n)
    (b : Fin n → C) (hb : ∀ i, Simple (b i)) (g g' : ChargePreservingBraid b) :
    IsMeasurementSimulable b (braidMor g.1 b b g.2 ≫ braidMor g'.1 b b g'.2) ∧
      ∀ k : ℕ, IsMeasurementSimulable b (circuitMor b (List.replicate k g)) := by
  refine ⟨?_, fun k => ?_⟩
  · have hp : ∀ i, b (BraidGroup.toPerm n (g'.1 * g.1) i) = b i := fun i => by
      rw [map_mul, Equiv.Perm.mul_apply, g'.2, g.2]
    rw [← braidMor_mul g'.1 g.1 b b b g.2 g'.2 hp]
    exact isMeasurementSimulable_braidMor hn hb _ hp
  · suffices h : ∃ (β : BraidGroup n) (hβ : ∀ i, b (BraidGroup.toPerm n β i) = b i),
        circuitMor b (List.replicate k g) = braidMor β b b hβ by
      obtain ⟨β, hβ, he⟩ := h
      exact he ▸ isMeasurementSimulable_braidMor hn hb β hβ
    induction k with
    | zero => exact ⟨1, fun i => by simp, (braidMor_one b _).symm⟩
    | succ k ih =>
      obtain ⟨β, hβ, he⟩ := ih
      have hp : ∀ i, b (BraidGroup.toPerm n (β * g.1) i) = b i := fun i => by
        rw [map_mul, Equiv.Perm.mul_apply, hβ, g.2]
      exact ⟨β * g.1, hp, by
        rw [List.replicate_succ, circuitMor, he, braidMor_mul β g.1 b b b g.2 hβ hp]⟩

/-- Twice the identity is not simulated, for any simple charge. -/
theorem not_isMeasurementSimulable_two [IsUnitaryBraidedFusion C] (a : C) [Simple a] :
    ¬ IsMeasurementSimulable (fun _ : Fin 1 => a)
      ((2 : ℂ) • 𝟙 (chargeObj fun _ : Fin 1 => a)) := by
  classical
  intro hU
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso a
  have hf : e.hom ≫ (ρ_ a).inv ≠ 0 := fun h => by
    refine id_nonzero a ?_
    calc 𝟙 a = e.inv ≫ (e.hom ≫ (ρ_ a).inv) ≫ (ρ_ a).hom := by
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = 0 := by rw [h, Limits.zero_comp, Limits.comp_zero]
  let f : (SimpleClass.mk a).out ⟶ chargeObj (fun _ : Fin 1 => a) := e.hom ≫ (ρ_ a).inv
  obtain ⟨c, -, hc⟩ := exists_smul_isometry_of_ne_zero (f := f) hf
  let ψ : TotalState (chargeObj fun _ : Fin 1 => a) := Pi.single (SimpleClass.mk a) (c • f)
  have hψ : totalNormSq ψ = 1 := by
    rw [PointsSanity.totalNormSq_single, stateNormSq, stateInner, daggerInner, hc,
      endScalar_id (k := ℂ) (id_nonzero _), Complex.one_re]
  have h1 := totalNormSq_of_isMeasurementSimulable hU ψ hψ
  have h2 : applyTotal ((2 : ℂ) • 𝟙 (chargeObj fun _ : Fin 1 => a)) ψ = (2 : ℂ) • ψ := by
    funext d
    simp [applyTotal]
  rw [h2, totalNormSq_smul, hψ, Complex.normSq_eq_norm_sq] at h1
  norm_num at h1

end Anyon.SimulationSanity

namespace Anyon.SimulationSanity

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open Braid (BraidGroup)
open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion Fib.isCStarFusion Fib.simple_tau
  Fib.isUnitaryBraidedFusion

/-- With no computational Fibonacci anyon even the identity is not simulated. -/
theorem fibonacci_not_simulable_empty : ∀ b : Fin 0 → Fib complexDatum,
    ¬ IsMeasurementSimulable b (𝟙 (chargeObj b)) :=
  fun b => not_isMeasurementSimulable_zero b _

/-- Twice the identity of a Fibonacci anyon is not simulated. -/
theorem fibonacci_not_simulable_two :
    ¬ IsMeasurementSimulable (fun _ : Fin 1 => Fib.obj complexDatum 1)
      ((2 : ℂ) • 𝟙 (chargeObj fun _ : Fin 1 => Fib.obj complexDatum 1)) :=
  not_isMeasurementSimulable_two _

/-- The exchange of two Fibonacci anyons keeps the charges. -/
theorem fibonacci_chargePreserving_exchange :
    ∃ g : ChargePreservingBraid (fun _ : Fin 2 => Fib.obj complexDatum 1),
      g.1 = BraidGroup.σ 0 :=
  ⟨⟨BraidGroup.σ 0, fun _ => rfl⟩, rfl⟩

/-- A circuit of two braids of three Fibonacci anyons applies the first of the list first. -/
theorem fibonacci_circuitMor_order :
    ∀ g g' : ChargePreservingBraid (fun _ : Fin 3 => Fib.obj complexDatum 1),
    circuitMor (fun _ : Fin 3 => Fib.obj complexDatum 1) [g, g'] =
      braidMor g.1 _ _ g.2 ≫ braidMor g'.1 _ _ g'.2 :=
  fun g g' => congrArg (braidMor g.1 _ _ g.2 ≫ ·) (Category.comp_id _)

/-- The identity of one Fibonacci anyon is simulated. -/
theorem fibonacci_simulable_id :
    IsMeasurementSimulable (fun _ : Fin 1 => Fib.obj complexDatum 1)
      (𝟙 (chargeObj fun _ : Fin 1 => Fib.obj complexDatum 1)) :=
  isMeasurementSimulable_id le_rfl _ fun _ => Fib.simple_tau

/-- Circuits of charge-preserving braids of two Fibonacci anyons do more than the identity: the
exchange is one of them. -/
theorem fibonacci_circuit_exchange :
    ∃ g : ChargePreservingBraid (fun _ : Fin 2 => Fib.obj complexDatum 1),
      circuitMor (fun _ : Fin 2 => Fib.obj complexDatum 1) [g] ≠ 𝟙 _ := by
  refine ⟨⟨BraidGroup.σ 0, fun _ => rfl⟩, fun h => ?_⟩
  have h1 := (circuitMor_values _ _ ⟨1, fun i => by simp⟩ fun _ => rfl).2.1.symm.trans h
  refine Fib.braiding_tau_ne_smul 1 (Measurement.eq_smul_of_atFirst_unit ?_)
  rw [one_smul]
  exact ((LayoutSanity.exchange_values (Fib.obj complexDatum 1)).1).symm.trans h1

/-- The exchange of two Fibonacci anyons, which is no scalar, is simulated by measurements, and so
is its inverse. -/
theorem fibonacci_exchange_simulable :
    (∀ z : ℂ, exchange (Fib.obj complexDatum 1) true ≠ z • 𝟙 _) ∧
      IsMeasurementSimulable (fun _ : Fin 2 => Fib.obj complexDatum 1)
        (exchange (Fib.obj complexDatum 1) true) ∧
      IsMeasurementSimulable (fun _ : Fin 2 => Fib.obj complexDatum 1)
        (exchange (Fib.obj complexDatum 1) false) := by
  refine ⟨fun z h => ?_, ?_, ?_⟩
  · refine Fib.braiding_tau_ne_smul z (Measurement.eq_smul_of_atFirst_unit ?_)
    exact ((LayoutSanity.exchange_values (Fib.obj complexDatum 1)).1).symm.trans h
  · exact isMeasurementSimulable_braidMor one_le_two (fun _ => Fib.simple_tau) _ _
  · exact isMeasurementSimulable_braidMor one_le_two (fun _ => Fib.simple_tau) _ _

/-- A circuit of two braids of three Fibonacci anyons is the product of the braids with the first
of the list as the right factor. -/
theorem fibonacci_circuitMor_product :
    ∀ g g' : ChargePreservingBraid (fun _ : Fin 3 => Fib.obj complexDatum 1),
    circuitMor (fun _ : Fin 3 => Fib.obj complexDatum 1) [g, g'] =
      braidMor (g'.1 * g.1) (fun _ => Fib.obj complexDatum 1) (fun _ => Fib.obj complexDatum 1)
        (fun _ => rfl) :=
  fun g g' => (circuitMor_values _ g g' fun _ => rfl).2.2


/-- The two composites of the exchanges of the first two and of the last two of three Fibonacci
anyons are simulated, and they differ. -/
theorem fibonacci_composites_simulable :
    ∃ U V : chargeObj (fun _ : Fin 3 => Fib.obj complexDatum 1) ⟶
        chargeObj (fun _ : Fin 3 => Fib.obj complexDatum 1),
      IsMeasurementSimulable (fun _ : Fin 3 => Fib.obj complexDatum 1) (U ≫ V) ∧
        IsMeasurementSimulable (fun _ : Fin 3 => Fib.obj complexDatum 1) (V ≫ U) ∧
          U ≫ V ≠ V ≫ U := by
  let x : Fin 3 → Fib complexDatum := fun _ => Fib.obj complexDatum 1
  let s₀ : ChargePreservingBraid x := ⟨BraidGroup.σ (n := 3) (0 : Fin 2), fun _ => rfl⟩
  let s₁ : ChargePreservingBraid x := ⟨BraidGroup.σ (n := 3) (1 : Fin 2), fun _ => rfl⟩
  refine ⟨braidMor s₀.1 x x s₀.2, braidMor s₁.1 x x s₁.2,
    (isMeasurementSimulable_composites (by norm_num) x (fun _ => Fib.simple_tau) s₀ s₁).1,
    (isMeasurementSimulable_composites (by norm_num) x (fun _ => Fib.simple_tau) s₁ s₀).1, ?_⟩
  obtain ⟨p⟩ := nonempty_unitaryDual (Fib.obj complexDatum 1)
  obtain ⟨_, he0⟩ := braidMor_σ (N := 3) (0 : Fin 2) x x s₀.2
  obtain ⟨_, he1⟩ := braidMor_σ (N := 3) (1 : Fin 2) x x s₁.2
  rw [show braidMor s₀.1 x x s₀.2 =
      (Measurement.atFirst (β_ (Fib.obj complexDatum 1) (Fib.obj complexDatum 1)).hom
        (Fib.obj complexDatum 1 ⊗ 𝟙_ _) : chargeObj x ⟶ chargeObj x) from
        he0.trans (Category.comp_id _),
    show braidMor s₁.1 x x s₁.2 =
      (Fib.obj complexDatum 1 ◁ Measurement.atFirst
        (β_ (Fib.obj complexDatum 1) (Fib.obj complexDatum 1)).hom (𝟙_ _) :
          chargeObj x ⟶ chargeObj x) from he1.trans (Category.comp_id _)]
  exact Measurement.atFirst_braiding_not_comm p.exactPairing p.unitPair'_isometry
    Fib.braiding_tau_ne_smul

section Model

open PointedModel

/-- In the pointed model, where the exchange of two equal charges is the phase `i`, that exchange
is simulated by measurements. -/
theorem pointedModel_exchange_simulable :
    IsMeasurementSimulable (fun _ : Fin 2 => δ g₁) (exchange (δ g₁) true) := by
  rw [LayoutSanity.pointedModel_exchange]
  have h := isMeasurementSimulable_phase (one_le_two) (fun _ : Fin 2 => δ g₁)
    (fun _ => inferInstance) (Real.pi / 2)
  rwa [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I] at h

/-- A circuit of charge-preserving braids gives the exchange of two equal charges of the pointed
model, which is `i` and not `±1`. -/
theorem pointedModel_circuit_exchange :
    ∃ g : ChargePreservingBraid (fun _ : Fin 2 => δ g₁),
      circuitMor (fun _ : Fin 2 => δ g₁) [g] = exchange (δ g₁) true :=
  ⟨⟨BraidGroup.σ 0, fun _ => rfl⟩, Category.comp_id _⟩

/-- In the pointed model twice the identity is not simulated. -/
theorem pointedModel_not_simulable :
    ¬ IsMeasurementSimulable (fun _ : Fin 1 => δ g₁)
      ((2 : ℂ) • 𝟙 (chargeObj fun _ : Fin 1 => δ g₁)) :=
  not_isMeasurementSimulable_two _

end Model

end Anyon.SimulationSanity

namespace Anyon.SimulationSanity

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open Braid (BraidGroup)

variable {C : Type u}

/-- The charge-preserving braids are closed under products and inverses. -/
theorem chargePreservingBraid_closed {n : ℕ} (b : Fin n → C) (g g' : ChargePreservingBraid b) :
    (∃ h : ChargePreservingBraid b, h.1 = g.1 * g'.1) ∧
      ∃ h : ChargePreservingBraid b, h.1 = g.1⁻¹ := by
  refine ⟨⟨⟨g.1 * g'.1, fun i => ?_⟩, rfl⟩, ⟨⟨g.1⁻¹, fun i => ?_⟩, rfl⟩⟩
  · rw [map_mul, Equiv.Perm.mul_apply, g.2, g'.2]
  · conv_rhs => rw [← Equiv.apply_symm_apply (BraidGroup.toPerm n g.1) i]
    rw [map_inv, g.2]
    rfl

end Anyon.SimulationSanity
