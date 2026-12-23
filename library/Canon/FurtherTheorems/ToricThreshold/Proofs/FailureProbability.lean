import Canon.Lemmas.FurtherTheorems.ToricThreshold.FailureBound
import Canon.FurtherTheorems.ToricThreshold.Proofs.Sectors

/-!
# The failure probability of recovery by minimal chains

A most probable history for a record consists of a likeliest chain for each of the two kinds of
errors.  So recovery fails only if some likeliest chain is wrong for one of them, which is rare.
-/

open Finset EdgeTrail TorusChain ToricCode

namespace FurtherTheorems.ToricThreshold

variable {L T : ℕ} [NeZero L]

open Classical in
/-- The edge sets for which some likeliest chain with the same boundary is wrong: the difference
does not project to a boundary of faces. -/
noncomputable def wrongSets (p : History L T → ℝ) : Finset (Finset (History L T)) :=
  univ.filter fun E => ∃ C : Finset (History L T),
    IsCycle (histSrc src) (histTgt tgt) (symmDiff E C) ∧ errorWeight p C ≠ 0 ∧
      (∀ Z, IsCycle (histSrc src) (histTgt tgt) Z →
        errorWeight p (symmDiff C Z) ≤ errorWeight p C) ∧
      ¬ ∃ x, faceBoundary x = proj (chain (symmDiff E C))

/-- If a likeliest chain with the boundary of `a` is wrong, then the support of `a` belongs to the
edge sets for which this happens. -/
theorem support_mem_wrongSets {p : History L T → ℝ} {a c : History L T → ZMod 2}
    (hac : EdgeTrail.boundary (histSrc src) (histTgt tgt) a =
      EdgeTrail.boundary (histSrc src) (histTgt tgt) c)
    (hc : errorWeight p (support c) ≠ 0)
    (hmax : ∀ b : History L T → ZMod 2, EdgeTrail.boundary (histSrc src) (histTgt tgt) b =
      EdgeTrail.boundary (histSrc src) (histTgt tgt) c →
        errorWeight p (support b) ≤ errorWeight p (support c))
    (h : ¬ ∃ x, faceBoundary x = proj (a + c)) : support a ∈ wrongSets p := by
  have hsum : chain (symmDiff (support a) (support c)) = a + c := by
    rw [chain_symmDiff, chain_support, chain_support]
  classical
  refine mem_filter.mpr ⟨mem_univ _, support c, ?_, hc, fun Z hZ => ?_, by rwa [hsum]⟩
  · rw [isCycle_iff_boundary_eq_zero, hsum]
    intro v
    rw [boundary_add, congrFun hac v, CharTwo.add_self_eq_zero]
  · have := hmax (chain (symmDiff (support c) Z)) (funext fun v => by
      rw [chain_symmDiff, boundary_add, isCycle_iff_boundary_eq_zero.mp hZ, add_zero,
        chain_support])
    rwa [support_chain] at this

/-- If a most probable history for the record of `ω` is wrong, then so is a likeliest chain for one
of the two kinds of errors. -/
theorem mem_wrongSets {px pz q : ℝ} (hx : 0 ≤ px) (hx' : px ≤ 1) (hz : 0 ≤ pz) (hz' : pz ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) {ω η : NoiseHistory L T}
    (hω : historyProbability L px pz q ω ≠ 0) (hη : syndromeHistory L η = syndromeHistory L ω)
    (hmax : ∀ ζ : NoiseHistory L T, syndromeHistory L ζ = syndromeHistory L ω →
      historyProbability L px pz q ζ ≤ historyProbability L px pz q η)
    (h : IsLogicalError L (∑ t, ω.1 t + ∑ t, η.1 t)) :
    support (sectors L T ω).1 ∈ wrongSets (linkRate pz q) ∨
      support (sectors L T ω).2 ∈ wrongSets (linkRate px q) := by
  have hnn : ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 → ∀ E : Finset (History L T),
      0 ≤ errorWeight (linkRate p q) E := fun h0 h1 =>
    errorWeight_nonneg (fun e => by cases e <;> assumption) fun e => by cases e <;> assumption
  have hpos : 0 < historyProbability L px pz q η := by
    refine lt_of_lt_of_le (lt_of_le_of_ne ?_ hω.symm) (hmax ω rfl)
    rw [historyProbability_eq]
    exact mul_nonneg (hnn hz hz' _) (hnn hx hx' _)
  rw [historyProbability_eq] at hpos
  have h1 := pos_of_mul_pos_left hpos (hnn hx hx' _)
  have h2 := pos_of_mul_pos_right hpos (hnn hz hz' _)
  obtain ⟨hb1, hb2⟩ := (syndromeHistory_eq_iff ω η).mp hη.symm
  have hchange : ∀ a : (History L T → ZMod 2) × (History L T → ZMod 2),
      EdgeTrail.boundary (histSrc src) (histTgt tgt) a.1 =
          EdgeTrail.boundary (histSrc src) (histTgt tgt) (sectors L T η).1 →
        EdgeTrail.boundary (histSrc src) (histTgt tgt) a.2 =
          EdgeTrail.boundary (histSrc src) (histTgt tgt) (sectors L T η).2 →
        errorWeight (linkRate pz q) (support a.1) * errorWeight (linkRate px q) (support a.2) ≤
          errorWeight (linkRate pz q) (support (sectors L T η).1) *
            errorWeight (linkRate px q) (support (sectors L T η).2) := fun a ha1 ha2 => by
    have := hmax ((sectors L T).symm a) (((syndromeHistory_eq_iff _ η).mpr (by
      rw [Equiv.apply_symm_apply]
      exact ⟨ha1, ha2⟩)).trans hη)
    rwa [historyProbability_eq, historyProbability_eq, Equiv.apply_symm_apply] at this
  refine (exists_not_faceBoundary h).imp (support_mem_wrongSets hb1 h1.ne' fun b hb => ?_)
    (support_mem_wrongSets hb2 h2.ne' fun b hb => ?_)
  · exact le_of_mul_le_mul_right (hchange (b, (sectors L T η).2) hb rfl) h2
  · exact le_of_mul_le_mul_left (hchange ((sectors L T η).1, b) rfl hb) h1

/-- Failure probabilities are non-negative. -/
theorem failureProbability_nonneg {px pz q : ℝ} (hx : 0 ≤ px) (hx' : px ≤ 1) (hz : 0 ≤ pz)
    (hz' : pz ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) (D : SyndromeRecord L T → PauliError L) :
    0 ≤ failureProbability L px pz q D := by
  have hnn : ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 → ∀ E : Finset (History L T),
      0 ≤ errorWeight (linkRate p q) E := fun h0 h1 =>
    errorWeight_nonneg (fun e => by cases e <;> assumption) fun e => by cases e <;> assumption
  refine sum_nonneg fun e _ => sum_nonneg fun f _ => ?_
  rw [historyProbability_eq]
  exact mul_nonneg (hnn hz hz' _) (hnn hx hx' _)

/-- On the torus of length at least four, recovery by minimal chains fails with a probability that
is exponentially small in the length, at all rates up to `0.0114`. -/
theorem failureProbability_le (hL : 4 ≤ L) {px pz q : ℝ} (hx : 0 ≤ px) (hx' : px ≤ 0.0114)
    (hz : 0 ≤ pz) (hz' : pz ≤ 0.0114) (hq : 0 ≤ q) (hq' : q ≤ 0.0114)
    {D : SyndromeRecord L T → PauliError L} (hD : IsMinimalChainRecovery L px pz q D) :
    failureProbability L px pz q D ≤ 160 * (L ^ 2 * (T + 1)) * 0.9999 ^ L := by
  classical
  let _ : Fintype ((History L T → ZMod 2) × (History L T → ZMod 2)) :=
    @instFintypeProd _ _ Pi.instFintype Pi.instFintype
  let _ : Fintype (NoiseHistory L T) := @instFintypeProd _ _ Pi.instFintype Pi.instFintype
  have hone : (0.0114 : ℝ) ≤ 1 := by norm_num
  have hrate : ∀ {p : ℝ}, 0 ≤ p → ∀ e : History L T, 0 ≤ linkRate p q e := fun h e => by
    cases e <;> assumption
  have hrate' : ∀ {p : ℝ}, p ≤ 0.0114 → ∀ e : History L T, linkRate p q e ≤ 0.0114 :=
    fun h e => by cases e <;> assumption
  have hbound : ∀ {p : ℝ}, 0 ≤ p → p ≤ 0.0114 → ∑ E ∈ wrongSets (L := L) (T := T) (linkRate p q),
      errorWeight (linkRate p q) E ≤ 80 * (L ^ 2 * (T + 1)) * 0.9999 ^ L := fun h0 h1 =>
    sum_errorWeight_le_of_likeliest hL (hrate h0) (hrate' h1) _ fun E hE _ => (mem_filter.mp hE).2
  have hnn : ∀ {p : ℝ}, 0 ≤ p → p ≤ 0.0114 → ∀ E : Finset (History L T),
      0 ≤ errorWeight (linkRate p q) E := fun h0 h1 =>
    errorWeight_nonneg (hrate h0) fun e => (hrate' h1 e).trans hone
  let σ : Finset (History L T) ≃ (History L T → ZMod 2) :=
    ⟨chain, support, support_chain, chain_support⟩
  let F : (History L T → ZMod 2) × (History L T → ZMod 2) → ℝ := fun a =>
    (if support a.1 ∈ wrongSets (linkRate pz q) then
        errorWeight (linkRate pz q) (support a.1) * errorWeight (linkRate px q) (support a.2)
      else 0) +
    if support a.2 ∈ wrongSets (linkRate px q) then
      errorWeight (linkRate pz q) (support a.1) * errorWeight (linkRate px q) (support a.2) else 0
  calc failureProbability L px pz q D ≤ ∑ ω, F (sectors L T ω) := ?_
    _ = ∑ a, F a := (sectors L T).sum_comp F
    _ = ∑ E ∈ wrongSets (linkRate pz q), errorWeight (linkRate pz q) E +
          ∑ E ∈ wrongSets (linkRate px q), errorWeight (linkRate px q) E := ?_
    _ ≤ _ := (add_le_add (hbound hz hz') (hbound hx hx')).trans_eq (by ring)
  · rw [failureProbability, Fintype.sum_prod_type]
    refine sum_le_sum fun e _ => ?_
    rw [sum_filter]
    refine sum_le_sum fun f _ => ?_
    have h1 := hnn hz hz' (support (sectors L T (e, f)).1)
    have h2 := hnn hx hx' (support (sectors L T (e, f)).2)
    have h12 := mul_nonneg h1 h2
    have hF : 0 ≤ F (sectors L T (e, f)) := by
      simp only [F]
      split_ifs <;> positivity
    split_ifs with h
    · by_cases h0 : historyProbability L px pz q (e, f) = 0
      · rwa [h0]
      obtain ⟨η, hη, hmax, hDη⟩ := hD (e, f)
      have hsyn : syndrome L (∑ t, η.1 t) = syndrome L (∑ t, e t) := congrArg Prod.snd hη
      rw [hDη] at h
      have hlog := h.resolve_left fun h' => h' (by
        rw [syndrome_add_eq, hsyn, ZModModule.add_self])
      rw [historyProbability_eq]
      rcases mem_wrongSets hx (hx'.trans hone) hz (hz'.trans hone) hq (hq'.trans hone) h0 hη hmax
        hlog with h | h
      · simp only [F, if_pos h]
        split_ifs <;> linarith
      · simp only [F, if_pos h]
        split_ifs <;> linarith
    · exact hF
  · have hs : ∀ {p : ℝ}, ∑ a : History L T → ZMod 2, errorWeight (linkRate p q) (support a) = 1 :=
      fun {p} => by rw [← σ.sum_comp]; simp [σ, support_chain, sum_errorWeight]
    have hw : ∀ {p : ℝ} (A : Finset (Finset (History L T))), ∑ a : History L T → ZMod 2,
        (if support a ∈ A then errorWeight (linkRate p q) (support a) else 0) =
          ∑ E ∈ A, errorWeight (linkRate p q) E := fun {p} A => by
      rw [← σ.sum_comp]
      simp [σ, support_chain]
    simp only [F, sum_add_distrib]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right, ← hw, ← hw]
    congr 1
    · refine sum_congr rfl fun a _ => ?_
      split_ifs <;> simp [← mul_sum, hs]
    · refine sum_congr rfl fun a _ => ?_
      split_ifs <;> simp [← sum_mul, hs]

end FurtherTheorems.ToricThreshold
