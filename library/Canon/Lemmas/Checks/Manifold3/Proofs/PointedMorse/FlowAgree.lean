/-
Flows of two fields that agree off a set which orbits only leave.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.OrderedValues

/-!
# Flows of fields that agree off a set

Two vector fields agree off a closed set which no orbit enters.  Then the orbits off the set are
the same forwards, and so are all points that come from a point off the set.

## Main results

* `Checks.MorseDiagrams.AgreeOff.flow_eq`: orbits off the set.
* `Checks.MorseDiagrams.AgreeOff.tendsto_atBot_iff`: points that come from a point off the set.
-/

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace Checks.MorseDiagrams

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The flows `φ` and `φ'` of the fields `X` and `X'`, which agree off the closed set `U`; no orbit
of `φ` enters `U`. -/
structure AgreeOff (U : Set M) (φ : ℝ → M → M) (X : M → EuclideanSpace ℝ (Fin n))
    (φ' : ℝ → M → M) (X' : M → EuclideanSpace ℝ (Fin n)) : Prop where
  /-- The set is closed. -/
  isClosed : IsClosed U
  /-- The first flow. -/
  isFlow : IsFlowOf φ X
  /-- The second flow. -/
  isFlow' : IsFlowOf φ' X'
  /-- The first field is smooth. -/
  contMDiff : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)
  /-- The second field is smooth. -/
  contMDiff' : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X' x⟩ : TangentBundle (𝓡 n) M)
  /-- The fields agree off the set. -/
  field_eq : ∀ x ∉ U, X' x = X x
  /-- No orbit enters the set. -/
  flow_notMem : ∀ x ∉ U, ∀ t, 0 ≤ t → φ t x ∉ U

namespace AgreeOff

variable [T2Space M] {U : Set M} {φ φ' : ℝ → M → M} {X X' : M → EuclideanSpace ℝ (Fin n)} {x p : M}

/-- Off the set the orbits are the same forwards. -/
theorem flow_eq (h : AgreeOff U φ X φ' X') (hx : x ∉ U) {t : ℝ} (ht : 0 ≤ t) : φ' t x = φ t x := by
  have hc : ContinuousAt (fun s => φ s x) 0 :=
    (h.isFlow.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds
    (h.isClosed.isOpen_compl.mem_nhds (by rwa [h.isFlow.map_zero])))
  refine h.isFlow.eqOn_of_forall_eq h.isFlow' h.contMDiff' (a := -ε) (b := t + 1)
    ⟨by linarith, by linarith⟩ (fun s hs => h.field_eq _ ?_) ⟨by linarith, by linarith⟩
  rcases le_total 0 s with h0 | h0
  · exact h.flow_notMem x hx s h0
  · exact hεU (by rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonpos h0]; linarith [hs.1])

/-- The condition is symmetric. -/
theorem symm (h : AgreeOff U φ X φ' X') : AgreeOff U φ' X' φ X where
  isClosed := h.isClosed
  isFlow := h.isFlow'
  isFlow' := h.isFlow
  contMDiff := h.contMDiff'
  contMDiff' := h.contMDiff
  field_eq x hx := (h.field_eq x hx).symm
  flow_notMem x hx t ht := h.flow_eq hx ht ▸ h.flow_notMem x hx t ht

/-- An orbit that comes from a point off the set is the same for both flows. -/
theorem flow_eq_of_tendsto (h : AgreeOff U φ X φ' X') (hp : p ∉ U)
    (hx : Tendsto (fun t => φ t x) atBot (𝓝 p)) (t : ℝ) : φ' t x = φ t x := by
  obtain ⟨s, h1, h2⟩ := ((hx.eventually (h.isClosed.isOpen_compl.mem_nhds hp)).and
    (eventually_le_atBot (min t 0))).exists
  have key : ∀ u, s ≤ u → φ' (u - s) (φ s x) = φ u x := fun u hu => by
    rw [h.flow_eq h1 (sub_nonneg.2 hu), ← h.isFlow.map_add, sub_add_cancel]
  have h0 : φ' (0 - s) (φ s x) = x :=
    (key 0 (h2.trans (min_le_right _ _))).trans (h.isFlow.map_zero x)
  rw [← key t (h2.trans (min_le_left _ _)), ← congrArg (φ' t) h0, ← h.isFlow'.map_add,
    zero_sub, sub_eq_add_neg]

/-- The same points come from a point off the set. -/
theorem tendsto_atBot_iff (h : AgreeOff U φ X φ' X') (hp : p ∉ U) :
    Tendsto (fun t => φ' t x) atBot (𝓝 p) ↔ Tendsto (fun t => φ t x) atBot (𝓝 p) :=
  ⟨fun hx => hx.congr fun t => (h.symm.flow_eq_of_tendsto hp hx t).symm,
    fun hx => hx.congr fun t => (h.flow_eq_of_tendsto hp hx t).symm⟩

end AgreeOff

end Checks.MorseDiagrams
