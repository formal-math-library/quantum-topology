/-
Tests for the recovery of the toric code by error chains of minimal weight.
-/
import Canon.Lemmas.Checks.Witnesses.ToricErrors
import Canon.Lemmas.FurtherTheorems.ToricThreshold.OneRound
import Canon.FurtherTheorems.ToricThreshold
import Canon.ToricCode.NoisyMemory.Sanity
import Canon.ToricCode.RandomBond.Sanity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tests for recovery by chains of minimal weight

With one rate for both kinds of flips the probabilities are those of the noisy memory. A recovery
exists, returns to the code space and, for rates between `0` and `1`, selects a history of least
weight, which is found for the bit flips and the phase flips separately. One phase flip on a large
torus is undone, an empty record is answered by no correction below the rate `1/2` and on the
smallest torus by flipping everything above it. A recovery that leaves a defect fails. The threshold
is a rate below which storage succeeds; it is `1/2` when there is no noisy round and that of perfect
syndromes when there is one, storage fails at the rate `1/2`, and it is `0` for times that grow too
fast.
-/

namespace FurtherTheorems.ToricThreshold.Sanity

open CombinatorialMapB ToricCode ToricCode.NoisyMemorySanity Filter Topology

variable (L : ℕ) [NeZero L] {T : ℕ}

/-! ### The probability of a history -/

/-- Link: with a common rate for bit flips and phase flips this is the probability of a history of
the noisy memory. -/
theorem historyProbability_same (p q : ℝ) (ω : NoiseHistory L T) :
    historyProbability L p p q ω = noiseWeight L p q ω :=
  rfl

/-- Property: the probabilities of all histories add up to one. -/
theorem sum_historyProbability (px pz q : ℝ) :
    ∑ e : Fin T → EdgeChain L × EdgeChain L, ∑ f : Fin T → Check L → ZMod 2,
      historyProbability L px pz q (e, f) = 1 := by
  have h1 : ∑ e : Fin T → EdgeChain L × EdgeChain L,
      ∏ t, bernoulliWeight px (e t).1 * bernoulliWeight pz (e t).2 = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin T) (P : EdgeChain L × EdgeChain L) =>
      bernoulliWeight px P.1 * bernoulliWeight pz P.2)]
    refine Finset.prod_eq_one fun t _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, sum_bernoulliWeight, mul_one]
  have h2 : ∑ f : Fin T → Check L → ZMod 2, ∏ t, bernoulliWeight q (f t) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin T) (b : Check L → ZMod 2) => bernoulliWeight q b)]
    exact Finset.prod_eq_one fun t _ => sum_bernoulliWeight q
  simp only [historyProbability, ← Finset.mul_sum, h2, mul_one, h1]

/-- Value: on the torus with one vertex, in one round, one bit flip, one phase flip and one wrongly
read check each count with the rate of their own kind. -/
theorem historyProbability_one (px pz q : ℝ) :
    historyProbability 1 px pz q
        ((fun _ => (Pi.single (0, 0, 0) 1, 0), 0) : NoiseHistory 1 1) =
      px * (1 - px) * (1 - pz) ^ 2 * (1 - q) ^ 2 ∧
    historyProbability 1 px pz q
        ((fun _ => (0, Pi.single (0, 0, 0) 1), 0) : NoiseHistory 1 1) =
      (1 - px) ^ 2 * (pz * (1 - pz)) * (1 - q) ^ 2 ∧
    historyProbability 1 px pz q
        ((0, fun _ => Sum.elim 1 0) : NoiseHistory 1 1) =
      (1 - px) ^ 2 * (1 - pz) ^ 2 * (q * (1 - q)) := by
  have h : ∀ p : ℝ, bernoulliWeight p (Pi.single (0, 0, 0) 1 : EdgeChain 1) = p * (1 - p) := by
    intro p
    rw [bernoulliWeight, Fintype.prod_prod_type, Fintype.prod_unique, Fintype.prod_prod_type,
      Fintype.prod_unique, Fin.prod_univ_two]
    simp [Pi.single_apply, eq_iff_true_of_subsingleton]
  have h0 : ∀ p : ℝ, bernoulliWeight p (0 : EdgeChain 1) = (1 - p) ^ 2 := by
    intro p
    simp [bernoulliWeight]
  have hf : ∀ p : ℝ, bernoulliWeight p (0 : Check 1 → ZMod 2) = (1 - p) ^ 2 := by
    intro p
    simp [bernoulliWeight]
  have hf' : ∀ p : ℝ, bernoulliWeight p (Sum.elim 1 0 : Check 1 → ZMod 2) = p * (1 - p) := by
    intro p
    simp [bernoulliWeight, Fintype.prod_sum_type]
  simp [historyProbability, h, h0, hf, hf']

/-! ### Recovery by chains of minimal weight -/

variable {L}

/-- Example: there is a recovery by chains of minimal weight, whatever the rates are. -/
theorem exists_isMinimalChainRecovery (px pz q : ℝ) :
    ∃ D : SyndromeRecord L T → PauliError L, IsMinimalChainRecovery L px pz q D := by
  have h : ∀ r : SyndromeRecord L T, ∃ P : PauliError L, ∀ ω : NoiseHistory L T,
      syndromeHistory L ω = r → ∃ ω' : NoiseHistory L T, syndromeHistory L ω' = r ∧
        (∀ ω'' : NoiseHistory L T, syndromeHistory L ω'' = r →
          historyProbability L px pz q ω'' ≤ historyProbability L px pz q ω') ∧
        P = ∑ t, ω'.1 t := by
    intro r
    by_cases hr : ∃ ω : NoiseHistory L T, syndromeHistory L ω = r
    · obtain ⟨ω', h1, h2⟩ := Set.exists_max_image {ω : NoiseHistory L T | syndromeHistory L ω = r}
        (historyProbability L px pz q) (Set.toFinite _) hr
      exact ⟨∑ t, ω'.1 t, fun ω _ => ⟨ω', h1, h2, rfl⟩⟩
    · exact ⟨0, fun ω hω => absurd ⟨ω, hω⟩ hr⟩
  choose D hD using h
  exact ⟨D, fun ω => hD _ ω rfl⟩

/-- Property: every such recovery returns to the code space. -/
theorem isMemoryDecoder_of_isMinimalChainRecovery {px pz q : ℝ}
    {D : SyndromeRecord L T → PauliError L} (hD : IsMinimalChainRecovery L px pz q D) :
    IsMemoryDecoder L D := by
  intro ω
  obtain ⟨ω', h1, -, h2⟩ := hD ω
  rw [h2]
  exact congrArg Prod.snd h1

/-- Non-example: answering with no correction is no such recovery, for `L ≥ 2`. -/
theorem not_isMinimalChainRecovery_zero (hL : 2 ≤ L) [NeZero T] (px pz q : ℝ) :
    ¬IsMinimalChainRecovery L px pz q (fun _ => 0 : SyndromeRecord L T → PauliError L) :=
  fun h => not_isMemoryDecoder_zero L hL (isMemoryDecoder_of_isMinimalChainRecovery h)

/-- The number of places where a configuration has an error. -/
def size {ι : Type*} [Fintype ι] (b : ι → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => b i ≠ 0).card

/-- The weight of a history: every bit flip counts `log ((1 - px) / px)`, every phase flip
`log ((1 - pz) / pz)` and every faulty check `log ((1 - q) / q)`. -/
noncomputable def weight (px pz q : ℝ) (ω : NoiseHistory L T) : ℝ :=
  (∑ t, (size (ω.1 t).1 * Real.log ((1 - px) / px) + size (ω.1 t).2 * Real.log ((1 - pz) / pz))) +
    ∑ t, size (ω.2 t) * Real.log ((1 - q) / q)

/-- The probability of a configuration in terms of its number of errors. -/
theorem bernoulliWeight_eq {ι : Type*} [Fintype ι] {p : ℝ} (h0 : 0 < p) (h1 : p < 1)
    (b : ι → ZMod 2) : bernoulliWeight p b =
      (1 - p) ^ Fintype.card ι * Real.exp (-(size b * Real.log ((1 - p) / p))) := by
  have hp : 0 < 1 - p := sub_pos.2 h1
  have h : ∀ i, (if b i = 0 then 1 - p else p) =
      (1 - p) * if b i ≠ 0 then Real.exp (-Real.log ((1 - p) / p)) else 1 := fun i => by
    by_cases hi : b i = 0
    · simp [hi]
    · rw [if_neg hi, if_pos hi, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp
  rw [bernoulliWeight, Finset.prod_congr rfl fun i _ => h i, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const, ← Real.exp_nat_mul, size]
  ring_nf

/-- Property: for rates between `0` and `1` the more probable history is the one of less weight. -/
theorem historyProbability_le_iff {px pz q : ℝ} (hx : 0 < px ∧ px < 1) (hz : 0 < pz ∧ pz < 1)
    (hq : 0 < q ∧ q < 1) (ω ω' : NoiseHistory L T) :
    historyProbability L px pz q ω' ≤ historyProbability L px pz q ω ↔
      weight px pz q ω ≤ weight px pz q ω' := by
  have key : ∃ C : ℝ, 0 < C ∧ ∀ ω : NoiseHistory L T,
      historyProbability L px pz q ω = C * Real.exp (-weight px pz q ω) := by
    have hx' : 0 < 1 - px := sub_pos.2 hx.2
    have hz' : 0 < 1 - pz := sub_pos.2 hz.2
    have hq' : 0 < 1 - q := sub_pos.2 hq.2
    refine ⟨(∏ _t : Fin T, (1 - px) ^ Fintype.card (ZMod L × ZMod L × Fin 2) *
      (1 - pz) ^ Fintype.card (ZMod L × ZMod L × Fin 2)) *
        ∏ _t : Fin T, (1 - q) ^ Fintype.card (Check L), by positivity, fun ω => ?_⟩
    simp only [historyProbability, weight, bernoulliWeight_eq hx.1 hx.2,
      bernoulliWeight_eq hz.1 hz.2, bernoulliWeight_eq hq.1 hq.2, neg_add, Real.exp_add,
      ← Finset.sum_neg_distrib, Real.exp_sum, Finset.prod_mul_distrib]
    ring
  obtain ⟨C, hC, h⟩ := key
  rw [h, h, mul_le_mul_iff_right₀ hC, Real.exp_le_exp, neg_le_neg_iff]

/-- Property: for rates between `0` and `1` the recoveries are those that select, for every record,
a history of least weight among those that give it. -/
theorem isMinimalChainRecovery_iff {px pz q : ℝ} (hx : 0 < px ∧ px < 1) (hz : 0 < pz ∧ pz < 1)
    (hq : 0 < q ∧ q < 1) (D : SyndromeRecord L T → PauliError L) :
    IsMinimalChainRecovery L px pz q D ↔ ∀ ω : NoiseHistory L T, ∃ ω' : NoiseHistory L T,
      syndromeHistory L ω' = syndromeHistory L ω ∧
        (∀ ω'' : NoiseHistory L T, syndromeHistory L ω'' = syndromeHistory L ω →
          weight px pz q ω' ≤ weight px pz q ω'') ∧
        D (syndromeHistory L ω) = ∑ t, ω'.1 t := by
  simp only [IsMinimalChainRecovery, historyProbability_le_iff hx hz hq]

/-- What the checks of one kind record, whose values are given by `d`, for the flips `x` that they
detect and their faults `w`. -/
def kindRecord (d : EdgeChain L → ZMod L × ZMod L → ZMod 2) (x : Fin T → EdgeChain L)
    (w : Fin T → ZMod L × ZMod L → ZMod 2) :
    (Fin T → ZMod L × ZMod L → ZMod 2) × (ZMod L × ZMod L → ZMod 2) :=
  (fun t => d (∑ s ∈ Finset.Iic t, x s) + w t, d (∑ s, x s))

/-- The weight of the flips `x` of one kind, of the rate `p`, with the faults `w` of the checks that
detect them. -/
noncomputable def kindWeight (p q : ℝ) (x : Fin T → EdgeChain L)
    (w : Fin T → ZMod L × ZMod L → ZMod 2) : ℝ :=
  ∑ t, size (x t) * Real.log ((1 - p) / p) + ∑ t, size (w t) * Real.log ((1 - q) / q)

/-- Property: bit flips and phase flips can be decoded separately. A history has the least weight
for its record exactly when its bit flips, with the faults at the faces, have the least weight for
what is recorded at the faces, and its phase flips, with the faults at the vertices, for what is
recorded at the vertices. -/
theorem least_weight_iff (px pz q : ℝ) (ω : NoiseHistory L T) :
    (∀ ω' : NoiseHistory L T, syndromeHistory L ω' = syndromeHistory L ω →
      weight px pz q ω ≤ weight px pz q ω') ↔
    (∀ x w, kindRecord (squareTorus L).dual.boundary x w =
        kindRecord (squareTorus L).dual.boundary (fun t => (ω.1 t).1) (fun t f => ω.2 t (.inr f)) →
      kindWeight px q (fun t => (ω.1 t).1) (fun t f => ω.2 t (.inr f)) ≤ kindWeight px q x w) ∧
    ∀ z v, kindRecord (squareTorus L).boundary z v =
        kindRecord (squareTorus L).boundary (fun t => (ω.1 t).2) (fun t s => ω.2 t (.inl s)) →
      kindWeight pz q (fun t => (ω.1 t).2) (fun t s => ω.2 t (.inl s)) ≤ kindWeight pz q z v := by
  have hw : ∀ ω : NoiseHistory L T, weight px pz q ω =
      kindWeight px q (fun t => (ω.1 t).1) (fun t f => ω.2 t (.inr f)) +
        kindWeight pz q (fun t => (ω.1 t).2) (fun t s => ω.2 t (.inl s)) := fun ω => by
    have hs : ∀ b : Check L → ZMod 2, size b = size (fun s => b (.inl s)) +
        size (fun f => b (.inr f)) := fun b => by
      simp only [size, Finset.card_filter]
      exact Fintype.sum_sum_type _
    simp only [weight, kindWeight, hs, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    ring
  have hr : ∀ ω ω' : NoiseHistory L T, syndromeHistory L ω' = syndromeHistory L ω ↔
      kindRecord (squareTorus L).dual.boundary (fun t => (ω'.1 t).1) (fun t f => ω'.2 t (.inr f)) =
        kindRecord (squareTorus L).dual.boundary (fun t => (ω.1 t).1) (fun t f => ω.2 t (.inr f)) ∧
      kindRecord (squareTorus L).boundary (fun t => (ω'.1 t).2) (fun t s => ω'.2 t (.inl s)) =
        kindRecord (squareTorus L).boundary (fun t => (ω.1 t).2) (fun t s => ω.2 t (.inl s)) :=
    fun ω ω' => by
      simp only [syndromeHistory, syndrome, kindRecord, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum,
        funext_iff, Pi.add_apply, Sum.forall, Sum.elim_inl, Sum.elim_inr, forall_and]
      tauto
  refine ⟨fun h => ⟨fun x w hx => ?_, fun z v hz => ?_⟩, fun h ω' hω => ?_⟩
  · have := h (fun t => (x t, (ω.1 t).2), fun t => Sum.elim (fun s => ω.2 t (.inl s)) (w t))
      ((hr _ _).2 ⟨hx, rfl⟩)
    rw [hw, hw] at this
    exact le_of_add_le_add_right this
  · have := h (fun t => ((ω.1 t).1, z t), fun t => Sum.elim (v t) (fun f => ω.2 t (.inr f)))
      ((hr _ _).2 ⟨rfl, hz⟩)
    rw [hw, hw] at this
    exact le_of_add_le_add_left this
  · obtain ⟨h1, h2⟩ := (hr _ _).1 hω
    rw [hw, hw]
    exact add_le_add (h.1 _ _ h1) (h.2 _ _ h2)

/-- An error at a rate below `1/2` has positive weight. -/
theorem log_pos_of_lt_half {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) : 0 < Real.log ((1 - p) / p) :=
  Real.log_pos ((one_lt_div h0).2 (by linarith))

/-- A configuration without errors is zero. -/
theorem eq_zero_of_size {ι : Type*} [Fintype ι] {b : ι → ZMod 2} (h : size b = 0) : b = 0 := by
  funext i
  by_contra hi
  exact Finset.notMem_empty i
    (Finset.card_eq_zero.1 h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)

/-- Value: below the rate `1/2` an empty record is answered by no correction. -/
theorem recovery_empty {px pz q : ℝ} (hx : 0 < px ∧ px < 1 / 2) (hz : 0 < pz ∧ pz < 1 / 2)
    (hq : 0 < q ∧ q < 1 / 2) {D : SyndromeRecord L T → PauliError L}
    (hD : IsMinimalChainRecovery L px pz q D) : D 0 = 0 := by
  have hlt : ∀ {p : ℝ}, 0 < p ∧ p < 1 / 2 → 0 < p ∧ p < 1 := fun h => ⟨h.1, by linarith [h.2]⟩
  obtain ⟨ω', -, h2, h3⟩ := (isMinimalChainRecovery_iff (hlt hx) (hlt hz) (hlt hq) D).1 hD (0, 0)
  rw [syndromeHistory_fault] at h3 h2
  have h4 := h2 (0, 0) (syndromeHistory_fault L 0)
  have hs : ∀ {ι : Type} [Fintype ι], size (0 : ι → ZMod 2) = 0 := fun {ι} _ => by simp [size]
  have h0 : weight px pz q ((0, 0) : NoiseHistory L T) = 0 := by simp [weight, hs]
  rw [h0] at h4
  have ha := log_pos_of_lt_half hx.1 hx.2
  have hb := log_pos_of_lt_half hz.1 hz.2
  have hc := log_pos_of_lt_half hq.1 hq.2
  have hsum : ∑ t, (size (ω'.1 t).1 * Real.log ((1 - px) / px) +
      size (ω'.1 t).2 * Real.log ((1 - pz) / pz)) ≤ 0 := by
    have : 0 ≤ ∑ t, size (ω'.2 t) * Real.log ((1 - q) / q) :=
      Finset.sum_nonneg fun t _ => by positivity
    rw [weight] at h4
    linarith
  have hz0 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => by positivity).1
    (le_antisymm hsum (Finset.sum_nonneg fun t _ => by positivity))
  refine h3.trans (Finset.sum_eq_zero fun t ht => ?_)
  have h := hz0 t ht
  have h1 : (size (ω'.1 t).1 : ℝ) * Real.log ((1 - px) / px) = 0 := by
    have : 0 ≤ (size (ω'.1 t).2 : ℝ) * Real.log ((1 - pz) / pz) := by positivity
    exact le_antisymm (by linarith) (by positivity)
  have h2 : (size (ω'.1 t).2 : ℝ) * Real.log ((1 - pz) / pz) = 0 := by linarith
  exact Prod.ext (eq_zero_of_size (by exact_mod_cast (mul_eq_zero.1 h1).resolve_right ha.ne'))
    (eq_zero_of_size (by exact_mod_cast (mul_eq_zero.1 h2).resolve_right hb.ne'))

/-- On a torus with `L ≥ 3` an edge is determined by its two ends. -/
theorem eq_of_boundary_single (hL : 3 ≤ L) {e : ZMod L × ZMod L × Fin 2}
    (h : (squareTorus L).boundary (Pi.single e 1) =
      (squareTorus L).boundary (Pi.single (0, 0, 0) 1)) : e = (0, 0, 0) := by
  have h1 : (1 : ZMod L) ≠ 0 := fun h => add_one_ne_self L (by omega) 0 (by rw [h, add_zero])
  have h2 : (1 : ZMod L) + 1 ≠ 0 := fun h => by
    have h' : ((2 : ℕ) : ZMod L) = 0 := by push_cast; rw [← h]; norm_num
    exact absurd (Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 L).1 h')) (by omega)
  have key : ∀ s, starVec L s e = starVec L s (0, 0, 0) := fun s => by
    have := congrFun h s
    rwa [boundary_apply, boundary_apply, dotProduct_single, dotProduct_single, mul_one,
      mul_one] at this
  have ha := fun h0 => (starVec_apply_zero_eq_zero_iff L (by omega) (0, 0) 0 0).1
    ((key (0, 0)).symm.trans h0) (Or.inl rfl)
  have hb := fun h0 => (starVec_apply_zero_eq_zero_iff L (by omega) (0 + 1, 0) 0 0).1
    ((key (0 + 1, 0)).symm.trans h0) (Or.inr rfl)
  obtain ⟨x, y, d⟩ := e
  revert d
  refine Fin.forall_fin_two.2 ⟨fun _ _ ha hb => ?_, fun _ _ ha hb => ?_⟩
  · rw [starVec_apply_zero_eq_zero_iff L (by omega), imp_false, not_not] at ha hb
    simp only [Prod.mk.injEq, zero_add] at ha hb
    rcases ha with ⟨rfl, rfl⟩ | ⟨hx, rfl⟩
    · rfl
    · rcases hb with ⟨rfl, -⟩ | ⟨hx', -⟩
      · exact absurd hx.symm h2
      · exact absurd (hx'.trans hx.symm) h1
  · rw [starVec_apply_one_eq_zero_iff L (by omega), imp_false, not_not] at ha hb
    simp only [Prod.mk.injEq, zero_add] at ha hb
    rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hb with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h h1

/-- A configuration with one error. -/
theorem eq_single_of_size {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ι → ZMod 2}
    (h : size b = 1) : ∃ i, b = Pi.single i 1 := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h
  refine ⟨i, funext fun j => ?_⟩
  have hj : b j ≠ 0 ↔ j = i := by
    rw [← Finset.mem_singleton, ← hi, Finset.mem_filter, and_iff_right (Finset.mem_univ j)]
  by_cases hji : j = i
  · subst hji
    rw [Pi.single_eq_same]
    exact ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (b j)).resolve_left (hj.2 rfl)
  · rw [Pi.single_eq_of_ne hji]
    exact not_not.1 fun h => hji (hj.1 h)

/-- Value: on a torus with `L ≥ 3`, one phase flip in the only round is undone below the rate
`1/2`: the two edges of the same ends on smaller tori do not occur. -/
theorem recovery_single (hL : 3 ≤ L) {px pz q : ℝ} (hx : 0 < px ∧ px < 1 / 2)
    (hz : 0 < pz ∧ pz < 1 / 2) (hq : 0 < q ∧ q < 1 / 2) {D : SyndromeRecord L 1 → PauliError L}
    (hD : IsMinimalChainRecovery L px pz q D) :
    D (syndromeHistory L (fun _ => (0, Pi.single (0, 0, 0) 1), 0)) =
      (0, Pi.single (0, 0, 0) 1) := by
  have hlt : ∀ {p : ℝ}, 0 < p ∧ p < 1 / 2 → 0 < p ∧ p < 1 := fun h => ⟨h.1, by linarith [h.2]⟩
  have ha := log_pos_of_lt_half hx.1 hx.2
  have hb := log_pos_of_lt_half hz.1 hz.2
  have hc := log_pos_of_lt_half hq.1 hq.2
  obtain ⟨ω', h1, h2, h3⟩ := (isMinimalChainRecovery_iff (hlt hx) (hlt hz) (hlt hq) D).1 hD
    (fun _ => (0, Pi.single (0, 0, 0) 1), 0)
  have hs : ∀ {ι : Type} [Fintype ι], size (0 : ι → ZMod 2) = 0 := fun {ι} _ => by simp [size]
  have hs1 : size (Pi.single (0, 0, 0) 1 : EdgeChain L) = 1 := by
    rw [size, Finset.card_eq_one]
    refine ⟨(0, 0, 0), ?_⟩
    ext j
    simp [Pi.single_apply]
  have h4 := h2 _ rfl
  simp only [weight, Fin.sum_univ_one, hs, hs1, Pi.zero_apply, Nat.cast_zero, Nat.cast_one,
    zero_mul, zero_add, one_mul, add_zero] at h4
  rw [Fin.sum_univ_one] at h3
  have hbd : (squareTorus L).boundary (ω'.1 0).2 =
      (squareTorus L).boundary (Pi.single (0, 0, 0) 1) := funext fun v => by
    have := congrFun (congrArg Prod.snd h1) (Sum.inl v)
    simpa [syndromeHistory, syndrome] using this
  have hne : size (ω'.1 0).2 ≠ 0 := fun h => by
    rw [eq_zero_of_size h, map_zero] at hbd
    have := congrFun hbd (0, 0)
    rw [boundary_apply, dotProduct_single, mul_one, Pi.zero_apply] at this
    exact (starVec_apply_zero_eq_zero_iff L (by omega) (0, 0) 0 0).1 this.symm (Or.inl rfl)
  have hge : (1 : ℝ) ≤ size (ω'.1 0).2 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
  have hx0 : (0 : ℝ) ≤ size (ω'.1 0).1 * Real.log ((1 - px) / px) := by positivity
  have hf0 : (0 : ℝ) ≤ size (ω'.2 0) * Real.log ((1 - q) / q) := by positivity
  have hz1 : (size (ω'.1 0).2 : ℝ) = 1 := by
    refine le_antisymm ?_ hge
    by_contra h
    nlinarith
  have hx1 : (size (ω'.1 0).1 : ℝ) * Real.log ((1 - px) / px) = 0 := by
    rw [hz1] at h4
    linarith
  obtain ⟨e, he⟩ := eq_single_of_size (b := (ω'.1 0).2) (by exact_mod_cast hz1)
  refine h3.trans (Prod.ext (eq_zero_of_size
    (by exact_mod_cast (mul_eq_zero.1 hx1).resolve_right ha.ne')) ?_)
  rw [he] at hbd ⊢
  rw [eq_of_boundary_single hL hbd]

/-- Ties are broken in any way: each most probable history of a record is selected by some
recovery. -/
theorem exists_recovery_of_isMax {px pz q : ℝ} (ω : NoiseHistory L T)
    (h : ∀ ω' : NoiseHistory L T, syndromeHistory L ω' = syndromeHistory L ω →
      historyProbability L px pz q ω' ≤ historyProbability L px pz q ω) :
    ∃ D : SyndromeRecord L T → PauliError L, IsMinimalChainRecovery L px pz q D ∧
      D (syndromeHistory L ω) = ∑ t, ω.1 t := by
  classical
  obtain ⟨D, hD⟩ := exists_isMinimalChainRecovery (L := L) (T := T) px pz q
  refine ⟨Function.update D (syndromeHistory L ω) (∑ t, ω.1 t), fun ω₁ => ?_,
    Function.update_self _ _ _⟩
  by_cases h1 : syndromeHistory L ω₁ = syndromeHistory L ω
  · exact ⟨ω, h1.symm, fun ω₂ h2 => h ω₂ (h2.trans h1), by rw [h1, Function.update_self]⟩
  · rw [Function.update_of_ne h1]
    exact hD ω₁

/-- Value: on the torus with `L = 2` one phase flip may be answered by the flip of either of the two
edges with the same ends, and so by a logical error. -/
theorem recovery_tie {px pz q : ℝ} (hx : 0 < px ∧ px < 1 / 2) (hz : 0 < pz ∧ pz < 1 / 2)
    (hq : 0 < q ∧ q < 1 / 2) (i : ZMod 2) :
    ∃ D : SyndromeRecord 2 1 → PauliError 2, IsMinimalChainRecovery 2 px pz q D ∧
      D (syndromeHistory 2 (fun _ => (0, Pi.single (0, 0, 0) 1), 0)) =
        (0, Pi.single (i, 0, 0) 1) := by
  have hlt : ∀ {p : ℝ}, 0 < p ∧ p < 1 / 2 → 0 < p ∧ p < 1 := fun h => ⟨h.1, by linarith [h.2]⟩
  have ha := log_pos_of_lt_half hx.1 hx.2
  have hb := log_pos_of_lt_half hz.1 hz.2
  have hc := log_pos_of_lt_half hq.1 hq.2
  have hs : ∀ {ι : Type} [Fintype ι], size (0 : ι → ZMod 2) = 0 := fun {ι} _ => by simp [size]
  have hs1 : size (Pi.single (i, 0, 0) 1 : EdgeChain 2) = 1 := by
    rw [size, Finset.card_eq_one]
    refine ⟨(i, 0, 0), ?_⟩
    ext j
    simp [Pi.single_apply]
  have hrec : syndromeHistory 2 (fun _ : Fin 1 => (0, Pi.single (i, 0, 0) 1), 0) =
      syndromeHistory 2 (fun _ : Fin 1 => (0, Pi.single (0, 0, 0) 1), 0) := by
    have hb : (squareTorus 2).boundary (Pi.single (i, 0, 0) 1) =
        (squareTorus 2).boundary (Pi.single (0, 0, 0) 1) := funext fun v => by
      rw [boundary_apply, boundary_apply, dotProduct_single, dotProduct_single]
      revert i v
      decide
    have hsyn : syndrome 2 (0, Pi.single (i, 0, 0) 1) = syndrome 2 (0, Pi.single (0, 0, 0) 1) := by
      rw [syndrome, syndrome, hb]
    refine Prod.ext (funext fun t => ?_) ?_
    · simp [syndromeHistory, hsyn]
    · simp [syndromeHistory, hsyn]
  obtain ⟨D, hD, h⟩ := exists_recovery_of_isMax (px := px) (pz := pz) (q := q)
    (fun _ : Fin 1 => (0, Pi.single (i, 0, 0) 1), 0) fun ω' h1 => by
      rw [historyProbability_le_iff (hlt hx) (hlt hz) (hlt hq)]
      have hbd : (squareTorus 2).boundary (ω'.1 0).2 =
          (squareTorus 2).boundary (Pi.single (0, 0, 0) 1) := funext fun v => by
        have := congrFun (congrArg Prod.snd (h1.trans hrec)) (Sum.inl v)
        simpa [syndromeHistory, syndrome] using this
      have hne : size (ω'.1 0).2 ≠ 0 := fun h => by
        rw [eq_zero_of_size h, map_zero] at hbd
        have := congrFun hbd (0, 0)
        rw [boundary_apply, dotProduct_single, mul_one, Pi.zero_apply] at this
        exact (starVec_apply_zero_eq_zero_iff 2 le_rfl (0, 0) 0 0).1 this.symm (Or.inl rfl)
      have hge : (1 : ℝ) ≤ size (ω'.1 0).2 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
      have hx0 : (0 : ℝ) ≤ size (ω'.1 0).1 * Real.log ((1 - px) / px) := by positivity
      have hf0 : (0 : ℝ) ≤ size (ω'.2 0) * Real.log ((1 - q) / q) := by positivity
      simp only [weight, Fin.sum_univ_one, hs, hs1, Pi.zero_apply, Nat.cast_zero, Nat.cast_one,
        zero_mul, zero_add, one_mul, add_zero]
      nlinarith
  exact ⟨D, hD, by rw [← hrec, h, Fin.sum_univ_one]⟩

/-- Value: on the torus with one vertex nothing is ever detected, and for rates above `1/2` every
edge is taken to have suffered both flips in the only round. -/
theorem recovery_above_half {px pz q : ℝ} (hx : 1 / 2 < px ∧ px < 1) (hz : 1 / 2 < pz ∧ pz < 1)
    (hq : 0 < q ∧ q < 1) {D : SyndromeRecord 1 1 → PauliError 1}
    (hD : IsMinimalChainRecovery 1 px pz q D) : D 0 = (1, 1) := by
  have ha : Real.log ((1 - px) / px) < 0 :=
    Real.log_neg (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).2 (by linarith))
  have hb : Real.log ((1 - pz) / pz) < 0 :=
    Real.log_neg (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).2 (by linarith))
  have hs : ∀ P : EdgeChain 1 × EdgeChain 1, syndrome 1 P = 0 := fun P => by
    by_cases hP : P = 0
    · rw [hP, syndrome_zero]
    · obtain ⟨h1, h2, -⟩ := (isLogicalError_iff 1 P).1 ((isLogicalError_one P).2 hP)
      funext c
      rcases c with v | v <;> simp [syndrome, h1, h2]
  have hrec : ∀ ω : NoiseHistory 1 1, syndromeHistory 1 ω = (ω.2, 0) := fun ω =>
    Prod.ext (funext fun t => by simp [syndromeHistory, hs]) (by simp [syndromeHistory, hs])
  obtain ⟨ω', h1, h2, h3⟩ := (isMinimalChainRecovery_iff ⟨by linarith, hx.2⟩ ⟨by linarith, hz.2⟩ hq
    D).1 hD (0, 0)
  have hcard : ∀ b : EdgeChain 1, size b ≤ 2 := fun b =>
    (Finset.card_filter_le _ _).trans (by simp)
  have hone : size (1 : EdgeChain 1) = 2 := by simp [size]
  have hfull : ∀ b : EdgeChain 1, size b = 2 → b = 1 := fun b h => by
    have h' : Finset.univ.filter (fun i => b i ≠ 0) = Finset.univ :=
      Finset.eq_univ_of_card _ (h.trans (by simp))
    funext i
    have hi : b i ≠ 0 := (Finset.filter_eq_self.1 h') i (Finset.mem_univ i)
    exact ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (b i)).resolve_left hi
  have h4 := h2 (fun _ => (1, 1), ω'.2) (by rw [hrec, ← h1, hrec])
  simp only [weight, Fin.sum_univ_one, hone, add_le_add_iff_right] at h4
  have hx' : (size (ω'.1 0).1 : ℝ) ≤ 2 := by exact_mod_cast hcard _
  have hz' : (size (ω'.1 0).2 : ℝ) ≤ 2 := by exact_mod_cast hcard _
  push_cast at h4
  have e1 : (size (ω'.1 0).1 : ℝ) = 2 := le_antisymm hx' (by by_contra h; nlinarith)
  have e2 : (size (ω'.1 0).2 : ℝ) = 2 := le_antisymm hz' (by by_contra h; nlinarith)
  rw [hrec, Fin.sum_univ_one] at h3
  exact h3.trans (Prod.ext (hfull _ (by exact_mod_cast e1)) (hfull _ (by exact_mod_cast e2)))

/-! ### The failure probability -/

/-- Link: with a common rate for bit flips and phase flips this is the failure probability of the
noisy memory. -/
theorem failureProbability_same (p q : ℝ) (D : SyndromeRecord L T → PauliError L) :
    failureProbability L p p q D = memoryFailureProbability L p q D :=
  rfl

/-- Property: the failure probability lies in `[0, 1]` when the rates do. -/
theorem failureProbability_mem {px pz q : ℝ} (hx : px ∈ Set.Icc 0 1) (hz : pz ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Icc 0 1) (D : SyndromeRecord L T → PauliError L) :
    failureProbability L px pz q D ∈ Set.Icc 0 1 := by
  have hw : ∀ ω : NoiseHistory L T, 0 ≤ historyProbability L px pz q ω := fun ω =>
    mul_nonneg (Finset.prod_nonneg fun t _ =>
        mul_nonneg (bernoulliWeight_nonneg hx.1 hx.2 _) (bernoulliWeight_nonneg hz.1 hz.2 _))
      (Finset.prod_nonneg fun t _ => bernoulliWeight_nonneg hq.1 hq.2 _)
  refine ⟨Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun f _ => hw _, ?_⟩
  refine le_trans (Finset.sum_le_sum fun e _ => ?_) (sum_historyProbability L px pz q).le
  exact Finset.sum_le_univ_sum_of_nonneg fun f => hw _

/-- Value: a recovery that answers the empty record with the flip of one edge leaves two defects
when nothing has happened, and so fails for certain at the rates zero. -/
theorem failureProbability_defect (hL : 2 ≤ L) :
    failureProbability L 0 0 0
      (fun _ => (0, Pi.single (0, 0, 0) 1) : SyndromeRecord L T → PauliError L) = 1 := by
  classical
  refine le_antisymm (failureProbability_mem ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
    ⟨le_rfl, zero_le_one⟩ _).2 ?_
  have hw : ∀ ω : NoiseHistory L T, 0 ≤ historyProbability L 0 0 0 ω := fun ω =>
    mul_nonneg (Finset.prod_nonneg fun t _ =>
        mul_nonneg (bernoulliWeight_nonneg le_rfl zero_le_one _)
          (bernoulliWeight_nonneg le_rfl zero_le_one _))
      (Finset.prod_nonneg fun t _ => bernoulliWeight_nonneg le_rfl zero_le_one _)
  have h0 : historyProbability L 0 0 0 ((0, 0) : NoiseHistory L T) = 1 := by
    simp [historyProbability, bernoulliWeight]
  rw [← h0]
  refine le_trans ?_ (Finset.single_le_sum (fun e _ => Finset.sum_nonneg fun f _ => hw _)
    (Finset.mem_univ (0 : Fin T → EdgeChain L × EdgeChain L)))
  refine Finset.single_le_sum (f := fun f => historyProbability L 0 0 0 (0, f)) (fun f _ => hw _)
    (Finset.mem_filter.2 ⟨Finset.mem_univ (0 : Fin T → Check L → ZMod 2), Or.inl fun h => ?_⟩)
  have := congrFun h (.inl (0, 0))
  simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add, syndrome, Sum.elim_inl] at this
  rw [boundary_apply, dotProduct_single, mul_one] at this
  exact (starVec_apply_zero_eq_zero_iff L hL (0, 0) 0 0).1 this (Or.inl rfl)

/-- Value: on the torus with one vertex, in one round, the answer zero fails unless no flip
occurs: with probability `1 - (1 - px)² (1 - pz)²`, whatever the rate of faulty checks is. -/
theorem failureProbability_one (px pz q : ℝ) :
    failureProbability 1 px pz q (fun _ : SyndromeRecord 1 1 => 0) =
      1 - (1 - px) ^ 2 * (1 - pz) ^ 2 := by
  classical
  have hs : ∀ P : EdgeChain 1 × EdgeChain 1, syndrome 1 P = 0 := fun P => by
    by_cases hP : P = 0
    · rw [hP, syndrome_zero]
    · obtain ⟨h1, h2, -⟩ := (isLogicalError_iff 1 P).1 ((isLogicalError_one P).2 hP)
      funext c
      rcases c with v | v <;> simp [syndrome, h1, h2]
  have h0 : ∑ f : Fin 1 → Check 1 → ZMod 2, historyProbability 1 px pz q (0, f) =
      (1 - px) ^ 2 * (1 - pz) ^ 2 := by
    simp only [historyProbability, Fin.prod_univ_one, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero,
      ← Finset.mul_sum]
    rw [show ∑ f : Fin 1 → Check 1 → ZMod 2, bernoulliWeight q (f 0) = 1 from
      (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Check 1 → ZMod 2)) _ _ fun f => rfl).trans
        (sum_bernoulliWeight q), mul_one]
    simp [bernoulliWeight]
  have hite : ∀ e : Fin 1 → EdgeChain 1 × EdgeChain 1,
      ∑ f : Fin 1 → Check 1 → ZMod 2
          with syndrome 1 ((∑ t, e t) + 0) ≠ 0 ∨ IsLogicalError 1 ((∑ t, e t) + 0),
        historyProbability 1 px pz q (e, f) = (∑ f, historyProbability 1 px pz q (e, f)) -
          if e = 0 then (1 - px) ^ 2 * (1 - pz) ^ 2 else 0 := fun e => by
    rw [Finset.sum_filter]
    by_cases he : e = 0
    · subst he
      simp [isLogicalError_one, h0, hs]
    · have h0' : e 0 ≠ 0 := fun h => he (funext fun t => by rwa [Subsingleton.elim t 0])
      simp [isLogicalError_one, he, h0', hs]
  exact (Finset.sum_congr rfl fun e _ => hite e).trans (by
    rw [Finset.sum_sub_distrib, sum_historyProbability]
    simp)

/-! ### The accuracy threshold -/

/-- Storage for `T L` rounds succeeds at the rate `p`. -/
def Succeeds (T : ℕ → ℕ) (p : ℝ) : Prop :=
  ∃ D : (n : ℕ) → SyndromeRecord (n + 2) (T (n + 2)) → PauliError (n + 2),
    (∀ n, IsMemoryDecoder (n + 2) (D n)) ∧
      Tendsto (fun n => memoryFailureProbability (n + 2) p p (D n)) atTop (𝓝 0)

/-- Property: below the threshold storage succeeds. -/
theorem succeeds_of_lt (T : ℕ → ℕ) {p : ℝ} (h0 : 0 ≤ p) (hp : p < accuracyThreshold T) :
    Succeeds T p := by
  obtain ⟨p₀, ⟨-, h⟩, hp⟩ := exists_lt_of_lt_csSup
    (s := {p₀ : ℝ | p₀ ≤ 1 / 2 ∧ ∀ p, 0 ≤ p → p < p₀ → Succeeds T p})
    ⟨0, by norm_num, fun p h h' => absurd h' h.not_gt⟩ hp
  exact h p h0 hp

/-- Property: the threshold lies between `0` and `1/2`. -/
theorem accuracyThreshold_mem (T : ℕ → ℕ) : accuracyThreshold T ∈ Set.Icc 0 (1 / 2) :=
  ⟨le_csSup ⟨1 / 2, fun _ h => h.1⟩ ⟨by norm_num, fun _ h h' => absurd h' h.not_gt⟩,
    csSup_le ⟨0, by norm_num, fun _ h h' => absurd h' h.not_gt⟩ fun _ h => h.1⟩

/-- Property: if there is at least one noisy round, storage fails at the rate `1/2`, so that no
greater number could be the threshold. -/
theorem not_succeeds_half {T : ℕ → ℕ} (hT : ∀ L, T L ≠ 0) : ¬Succeeds T (1 / 2) := by
  rintro ⟨D, hD, hlim⟩
  have h : ∀ n, 1 / 2 ≤ memoryFailureProbability (n + 2) (1 / 2) (1 / 2) (D n) := fun n => by
    have : NeZero (T (n + 2)) := ⟨hT _⟩
    exact memoryFailureProbability_half_le (n + 2) (by norm_num) (by norm_num) (hD n)
  exact absurd (ge_of_tendsto' hlim h) (by norm_num)

/-- Value: without noisy rounds the threshold is `1/2`. -/
theorem accuracyThreshold_no_round : accuracyThreshold (fun _ => 0) = 1 / 2 := by
  refine le_antisymm (accuracyThreshold_mem _).2
    (le_csSup ⟨1 / 2, fun _ h => h.1⟩ ⟨le_rfl, fun p _ _ => ⟨fun _ _ => 0, fun n ω => ?_, ?_⟩⟩)
  · simp [syndrome_zero]
  · refine tendsto_const_nhds.congr fun n => ?_
    rw [memoryFailureProbability_no_round, if_neg]
    rintro (h | h)
    · exact h (syndrome_zero _)
    · exact not_isLogicalError_of_mem (n + 2) (P := 0) (zero_mem _) (zero_mem _) h

/-- Link: one noisy round before the exact reading leaves the threshold for perfect syndromes, the
critical point of the random-bond model, which is neither `0` nor `1/2`. -/
theorem accuracyThreshold_single_round :
    accuracyThreshold (fun _ => 1) = optimalThreshold ∧
      accuracyThreshold (fun _ => 1) ∈ Set.Ioo 0 (1 / 2) := by
  have h : accuracyThreshold (fun _ => 1) = optimalThreshold :=
    accuracyThreshold_one_round fun n P => by
      rw [← Checks.ToricErrors.exists_smul_iff, ← add_zero P,
        Checks.ToricErrors.syndrome_ne_zero_or_isLogicalError_iff,
        Checks.ToricErrors.exists_smul_errorOp_iff]
  obtain ⟨hl, hu⟩ := RandomBondSanity.optimalThreshold_mem
  exact ⟨h, h ▸ ⟨by linarith, by linarith⟩⟩

/-- If every outcome of a round has at least the probability `c` and adding `Q` in any round turns
success into failure, then the probability of success after `n` rounds exceeds `1/2` by at most
`(1 - c)ⁿ / 2`. -/
theorem sum_success_le {X : Type*} [Fintype X] [Nonempty X] [AddGroup X] (Q : X) {w : X → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hw : ∀ x, c ≤ w x) (h1 : ∑ x, w x = 1) (n : ℕ) :
    ∀ s : (Fin n → X) → ℝ, (∀ x, s x ≤ 1) → (∀ x t, s x + s (x + Pi.single t Q) ≤ 1) →
      ∑ x : Fin n → X, (∏ t, w (x t)) * s x ≤ 1 / 2 + (1 - c) ^ n / 2 := by
  have hw0 : ∀ x, 0 ≤ w x := fun x => hc.trans (hw x)
  have hcard : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hm : c * Fintype.card X ≤ 1 := by
    rw [← h1, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x _ => hw x
  have hsum : ∀ n : ℕ, ∑ x : Fin n → X, ∏ t, w (x t) = 1 := fun n => by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (x : X) => w x)]
    exact Finset.prod_eq_one fun _ _ => h1
  induction n with
  | zero =>
    intro s hs _
    simp only [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty]
    linarith [hs default]
  | succ n ih =>
    intro s hs hQ
    have hcons : ∑ x : Fin (n + 1) → X, (∏ t, w (x t)) * s x =
        ∑ a, w a * ∑ y : Fin n → X, (∏ t, w (y t)) * s (Fin.cons a y) := by
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => X).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [Fin.consEquiv, Fin.prod_univ_succ, mul_assoc]
    set G : X → ℝ := fun a => ∑ y : Fin n → X, (∏ t, w (y t)) * s (Fin.cons a y) with hG
    have hG1 : ∀ a, G a ≤ 1 / 2 + (1 - c) ^ n / 2 := fun a =>
      ih (fun y => s (Fin.cons a y)) (fun y => hs _) fun y t => by
        have := hQ (Fin.cons a y) t.succ
        rwa [show (Fin.cons a y + Pi.single t.succ Q : Fin (n + 1) → X) =
          Fin.cons a (y + Pi.single t Q) from funext fun i => by
            refine Fin.cases ?_ (fun j => ?_) i
            · simp
            · simp [Pi.single_apply, Fin.succ_inj]] at this
    have hG2 : ∀ a, G a + G (a + Q) ≤ 1 := fun a => by
      rw [hG, ← hsum n]
      simp only
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← mul_add]
      refine mul_le_of_le_one_right (Finset.prod_nonneg fun t _ => hw0 _) ?_
      have := hQ (Fin.cons a y) 0
      rwa [show (Fin.cons a y + Pi.single 0 Q : Fin (n + 1) → X) =
        Fin.cons (a + Q) y from funext fun i => by
          refine Fin.cases ?_ (fun j => ?_) i
          · simp
          · simp] at this
    have hG3 : ∑ a, G a ≤ Fintype.card X / 2 := by
      have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hG2 a
      rw [Finset.sum_add_distrib, show ∑ a, G (a + Q) = ∑ a, G a from
        Equiv.sum_comp (Equiv.addRight Q) G] at h
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
      linarith
    have hpow : 0 ≤ (1 - c) ^ n := pow_nonneg (by nlinarith) n
    rw [hcons]
    calc ∑ a, w a * G a = c * ∑ a, G a + ∑ a, (w a - c) * G a := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ ≤ c * (Fintype.card X / 2) + ∑ a, (w a - c) * (1 / 2 + (1 - c) ^ n / 2) := by
          gcongr with a
          · exact sub_nonneg.2 (hw a)
          · exact hG1 a
      _ = 1 / 2 + (1 - c * Fintype.card X) * (1 - c) ^ n / 2 := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, h1]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ 1 / 2 + (1 - c) ^ (n + 1) / 2 := by
          rw [pow_succ]
          nlinarith [mul_nonneg hpow (mul_nonneg hc (sub_nonneg.2 hcard))]

/-- Property: every decoder fails after `T` rounds with probability at least
`(1 - (1 - c)ᵀ) / 2`, where `c` bounds the probabilities of the single flips of a round. -/
theorem le_memoryFailureProbability (L : ℕ) [NeZero L] {T : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2)
    {D : SyndromeRecord L T → PauliError L} (hD : IsMemoryDecoder L D) :
    (1 - (1 - p ^ (4 * L ^ 2)) ^ T) / 2 ≤ memoryFailureProbability L p p D := by
  classical
  have hp1 : p ≤ 1 := by linarith
  set Q : EdgeChain L × EdgeChain L := (0, rowLoop 0) with hQ
  have hQ' := (isLogicalError_iff L Q).1 (isLogicalError_rowLoop L 0)
  have hsQ : syndrome L Q = 0 := funext fun c => by
    rcases c with v | v <;> simp [syndrome, hQ'.1, hQ'.2.1]
  have hrec : ∀ (e : Fin T → EdgeChain L × EdgeChain L) (t : Fin T) f,
      syndromeHistory L (e + Pi.single t Q, f) = syndromeHistory L (e, f) := fun e t f => by
    have hz : ∀ A : Finset (Fin T), syndrome L (∑ s ∈ A, (Pi.single t Q : Fin T → _) s) = 0 :=
      fun A => by
        rw [Finset.sum_pi_single']
        split_ifs
        exacts [hsQ, syndrome_zero L]
    refine Prod.ext (funext fun t' => ?_) ?_
    · simp only [syndromeHistory, Pi.add_apply, Finset.sum_add_distrib, syndrome_add, hz, add_zero]
    · simp only [syndromeHistory, Pi.add_apply, Finset.sum_add_distrib, syndrome_add, hz, add_zero]
  set s : (Fin T → Check L → ZMod 2) → (Fin T → EdgeChain L × EdgeChain L) → ℝ := fun f e =>
    if D (syndromeHistory L (e, f)) - ∑ t, e t ∈ trivialPairs L then 1 else 0 with hs
  have hw : ∀ P : EdgeChain L × EdgeChain L,
      p ^ (4 * L ^ 2) ≤ bernoulliWeight p P.1 * bernoulliWeight p P.2 := fun P => by
    have h : ∀ b : EdgeChain L, p ^ (2 * L ^ 2) ≤ bernoulliWeight p b := fun b => by
      have hcard : Fintype.card (ZMod L × ZMod L × Fin 2) = 2 * L ^ 2 := by
        simp [ZMod.card]; ring
      rw [← hcard, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => h0) fun i _ => by split_ifs <;> linarith
    rw [show 4 * L ^ 2 = 2 * L ^ 2 + 2 * L ^ 2 by ring, pow_add]
    exact mul_le_mul (h _) (h _) (by positivity) (bernoulliWeight_nonneg h0 hp1 _)
  have htot : ∑ P : EdgeChain L × EdgeChain L,
      bernoulliWeight p P.1 * bernoulliWeight p P.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, sum_bernoulliWeight, mul_one]
  have hsucc : ∀ f, ∑ e, (∏ t, bernoulliWeight p (e t).1 * bernoulliWeight p (e t).2) * s f e ≤
      1 / 2 + (1 - p ^ (4 * L ^ 2)) ^ T / 2 := fun f =>
    sum_success_le Q (by positivity) hw htot T (s f)
      (fun e => by simp only [hs]; split_ifs <;> norm_num) fun e t => by
        simp only [hs, hrec]
        split_ifs with ha hb
        · exfalso
          have hsum : ∑ r, (e + Pi.single t Q : Fin T → _) r = ∑ r, e r + Q := by
            simp [Finset.sum_add_distrib]
          rw [hsum] at hb
          refine hQ'.2.2 ?_
          have := sub_mem ha hb
          rwa [show D (syndromeHistory L (e, f)) - ∑ t, e t -
            (D (syndromeHistory L (e, f)) - (∑ t, e t + Q)) = Q by abel] at this
        all_goals norm_num
  have hadd := memoryFailureProbability_add_success L p p hD
  have hle : ∑ e : Fin T → EdgeChain L × EdgeChain L, ∑ f : Fin T → Check L → ZMod 2
      with D (syndromeHistory L (e, f)) - ∑ r, e r ∈ trivialPairs L, noiseWeight L p p (e, f) ≤
        1 / 2 + (1 - p ^ (4 * L ^ 2)) ^ T / 2 := by
    have hf : ∑ f : Fin T → Check L → ZMod 2, ∏ t, bernoulliWeight p (f t) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin T) (b : Check L → ZMod 2) => bernoulliWeight p b)]
      exact Finset.prod_eq_one fun t _ => sum_bernoulliWeight p
    calc _ = ∑ f : Fin T → Check L → ZMod 2, (∏ t, bernoulliWeight p (f t)) *
          ∑ e, (∏ t, bernoulliWeight p (e t).1 * bernoulliWeight p (e t).2) * s f e := by
          simp only [Finset.sum_filter, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => ?_
          simp only [hs, noiseWeight]
          split_ifs <;> ring
      _ ≤ ∑ f : Fin T → Check L → ZMod 2, (∏ t, bernoulliWeight p (f t)) *
          (1 / 2 + (1 - p ^ (4 * L ^ 2)) ^ T / 2) :=
          Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hsucc f)
            (Finset.prod_nonneg fun t _ => bernoulliWeight_nonneg h0 hp1 _)
      _ = _ := by rw [← Finset.sum_mul, hf, one_mul]
  linarith

/-- Value: over times that grow like `L` to the power `4 L²` nothing can be stored at a positive
rate, so that the threshold is `0`. -/
theorem accuracyThreshold_long : accuracyThreshold (fun L => L ^ (4 * L ^ 2)) = 0 := by
  refine le_antisymm (csSup_le ⟨0, by norm_num, fun _ h h' => absurd h' h.not_gt⟩ ?_)
    (accuracyThreshold_mem _).1
  rintro p₀ ⟨hp₀, h⟩
  by_contra! hpos
  obtain ⟨D, hD, hlim⟩ := h (p₀ / 2) (by positivity) (by linarith)
  have hp : 0 < p₀ / 2 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (p₀ / 2))
  have hle : ∀ᶠ n in atTop, (1 - Real.exp (-1)) / 2 ≤
      memoryFailureProbability (n + 2) (p₀ / 2) (p₀ / 2) (D n) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    refine le_trans ?_ (le_memoryFailureProbability (n + 2) hp.le (by linarith) (hD n))
    have h1 : 1 ≤ p₀ / 2 * ((n + 2 : ℕ) : ℝ) := by
      have : 1 / (p₀ / 2) ≤ ((n + 2 : ℕ) : ℝ) := by
        have : (N : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ n + 2)
        linarith
      rwa [div_le_iff₀' hp] at this
    set m := 4 * (n + 2) ^ 2 with hm
    have h2 : (p₀ / 2) ^ m ≤ 1 := pow_le_one₀ hp.le (by linarith)
    have h3 : (1 - (p₀ / 2) ^ m) ^ ((n + 2) ^ m) ≤ Real.exp (-1) :=
      calc (1 - (p₀ / 2) ^ m) ^ ((n + 2) ^ m) ≤ Real.exp (-(p₀ / 2) ^ m) ^ ((n + 2) ^ m) :=
            pow_le_pow_left₀ (sub_nonneg.2 h2) (Real.one_sub_le_exp_neg _) _
        _ = Real.exp (-(p₀ / 2 * ((n + 2 : ℕ) : ℝ)) ^ m) := by
            rw [← Real.exp_nat_mul, mul_pow]
            push_cast
            ring_nf
        _ ≤ Real.exp (-1) := Real.exp_le_exp.2 (neg_le_neg (one_le_pow₀ h1))
    linarith
  have h := ge_of_tendsto hlim hle
  have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)
  linarith

end FurtherTheorems.ToricThreshold.Sanity
