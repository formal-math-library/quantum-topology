/-
Proper supports of interactions are a consequence of locality and the flow.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.ContractionKernel
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Difference
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Shrinking
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Observables
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Proper

/-!
# Proper supports of local flows

The effective interactions of a quantisation are asked to have proper supports.  This condition
follows from the others: near the diagonal supports are proper, so by locality those of an
interaction are at small scales, and the flow from a small scale to any other keeps them proper.
So it does not matter whether the support of an interaction is asked to be compact over compact
sets of values of each single point, of all points but one, or not at all: the families that
satisfy the other conditions are the same.

## Main definitions and results

* `BVTheory.LocalFlow`: a family of interactions that is local and follows the flow, without a
  condition on the supports of single interactions.
* `BVTheory.LocalFlow.hasProperSupport`, `BVTheory.LocalFlow.isInteraction`,
  `BVTheory.LocalFlow.isRGFlow`: its interactions have proper supports, also along the flow.
* `BVTheory.Quantisation.localFlow`: the interactions of a quantisation form a local flow.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The conditions on an effective interaction other than that on supports: symmetric functionals
of degree `0`, without constant terms, at least cubic at order zero in `ħ`. -/
structure IsFormalInteraction {E : FieldBundle n M} (A : Series E) : Prop where
  /-- The coefficients are functionals. -/
  isDistribution : ∀ i k, IsDistribution (A i k)
  /-- They are symmetric. -/
  isSymmetric : ∀ i k, IsSymmetric (A i k)
  /-- They have degree `0`. -/
  isOfDegree : ∀ i k, IsOfDegree (A i k) 0
  /-- There are no constants. -/
  apply_zero : ∀ i, A i 0 = 0
  /-- Modulo `ħ` it is at least cubic. -/
  apply_of_lt : ∀ k, k < 3 → A 0 k = 0

theorem IsFormalInteraction.eq_zero_or_weight {E : FieldBundle n M} {A : Series E}
    (hA : IsFormalInteraction A) (i k : ℕ) : A i k = 0 ∨ 3 ≤ 2 * i + k := by
  rcases i with _ | i
  · exact (lt_or_ge k 3).imp (hA.apply_of_lt k) fun h => by omega
  · rcases k with _ | k
    · exact Or.inl (hA.apply_zero _)
    · exact Or.inr (by omega)

/-- A functional whose support is confined over each compact set to a compact one has proper
support. -/
theorem hasProperSupport_of_isConfinedOver [T2Space M] {E : FieldBundle n M} {k : ℕ}
    {F : Functional E k}
    (h : ∀ C, IsCompact C → ∃ L, IsCompact L ∧ IsConfinedOver (distSupport F) C L) :
    HasProperSupport F := fun j C hC =>
  have ⟨_, hL, hF⟩ := h C hC
  (isCompact_univ_pi fun _ => hL).of_isClosed_subset
    ((isClosed_distSupport F).inter (hC.isClosed.preimage (continuous_apply j)))
    fun x hx q _ => hF x hx.1 j hx.2 q

variable [MeasurableSpace M] {T : ClassicalTheory n M}

/-- A **local flow**: an effective interaction for each parametrix, such that the interactions of
two parametrices are joined by a solution of the equation of the flow and become local for small
parametrices.  These are conditions of a quantisation; none is asked of the supports of single
interactions. -/
structure LocalFlow (G : GaugeFixing T) where
  /-- The effective interaction at each scale. -/
  interaction : Parametrix G → Series T.bundle
  /-- The interactions at two scales are joined by a path with derivative
  `ħ ∂_P γ + ½ {γ, γ}_P`. -/
  exists_path : ∀ Φ Ψ P, IsPropagatorDifference Φ Ψ P → ∃ γ : ℝ → Series T.bundle,
    γ 0 = interaction Φ ∧ γ 1 = interaction Ψ ∧ (∀ t, IsFormalInteraction (γ t)) ∧
      ∀ i m, 0 < m → ∀ w : Kernel T.bundle m, IsTestKernel w → ∀ t : ℝ,
        HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
          (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t
  /-- Locality. -/
  locality : ∀ i k (W : Set (Fin k → M)), IsDiagonalNhd W → ∃ W', IsDiagonalNhd W' ∧
    ∀ Φ : Parametrix G, Φ.IsWithin W' → distSupport (interaction Φ i k) ⊆ W

variable {G : GaugeFixing T}

/-- The interactions of a quantisation form a local flow. -/
def Quantisation.localFlow (I : Quantisation G) : LocalFlow G where
  interaction := I.interaction
  exists_path Φ Ψ P h :=
    have ⟨γ, h0, h1, hγ, hd⟩ := I.isRGFlow Φ Ψ P h
    ⟨γ, h0, h1, fun t => ⟨(hγ t).isDistribution, (hγ t).isSymmetric, (hγ t).isOfDegree,
      (hγ t).apply_zero, (hγ t).apply_of_lt⟩, hd⟩
  locality := I.locality

namespace LocalFlow

variable [SecondCountableTopology M] (I : LocalFlow G)

/-- **The interactions of a local flow have proper supports.** -/
theorem hasProperSupport (Φ : Parametrix G) (i k : ℕ) : HasProperSupport (I.interaction Φ i k) := by
  have := T.isManifold
  have := T.t2Space
  have := T.borelSpace
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  -- at a small scale the supports are near the diagonal, where they are proper
  obtain ⟨χ, χ', -, -, -, -, hχ, h1, h2⟩ := exists_diagonal_cutoffs (n := n) (M := M)
    (W := univ) ⟨isOpen_univ, fun _ => trivial⟩
  have hV : IsDiagonalNhd (interior (tsupport χ)) := ⟨isOpen_interior, fun p => by
    refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset
      (h2 _ (subset_tsupport _ (by simp [(h1 p).eq_of_nhds]))) fun x hx => subset_tsupport _ ?_)
    simp [show χ x = 1 from hx]⟩
  obtain ⟨s, hs⟩ := exists_finset_weight_le (2 * i + k)
  choose W hW hloc using fun b : {b : ℕ × ℕ // b ∈ s} =>
    I.locality b.1.1 b.1.2 _ (isDiagonalNhd_setOf_linked hV)
  obtain ⟨Ψ, hΨ⟩ := G.exists_isWithin (IsDiagonalNhd.iInter hW)
  have hsmall (b : ℕ × ℕ) (hb : 2 * b.1 + b.2 ≤ 2 * i + k) :
      HasProperSupport (I.interaction Ψ b.1 b.2) :=
    hasProperSupport_of_isConfinedOver fun C hC => by
      obtain ⟨L, hL, hconf⟩ := exists_isConfinedOver hχ hC
      refine ⟨L, hL, fun x hx p hp q => ?_⟩
      rcases hloc ⟨b, hs b hb⟩ Ψ (hΨ.trans (iInter_subset _ _)) hx p q with h | h
      · exact hconf _ (interior_subset h) 0 hp 1
      · exact hconf _ (interior_subset h) 1 hp 0
  -- the flow from the small scale keeps them proper
  obtain ⟨P, hP⟩ := exists_isPropagatorDifference Ψ Φ
  obtain ⟨γ, h0, hγ1, hγ, hd⟩ := I.exists_path Ψ Φ P hP
  refine hasProperSupport_of_isConfinedOver fun C hC => ?_
  obtain ⟨L, hL, hconf⟩ := exists_confined_flow hP.isContractionKernel.isProper (i, k) hsmall hC
  exact ⟨L, hL, hγ1 ▸ hconf P subset_rfl γ (fun _ => h0 ▸ subset_rfl)
    (fun t => (hγ t).isDistribution) (fun t => (hγ t).eq_zero_or_weight) hd 1⟩

/-- Its interactions at two scales are related by the flow through interactions with proper
supports. -/
theorem isRGFlow {Φ Ψ : Parametrix G} {P : Kernel T.bundle 2} (h : IsPropagatorDifference Φ Ψ P) :
    IsRGFlow P (I.interaction Φ) (I.interaction Ψ) := by
  have := T.isManifold
  have := T.t2Space
  have := T.borelSpace
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨γ, h0, h1, hγ, hd⟩ := I.exists_path Φ Ψ P h
  refine ⟨γ, h0, h1, fun t => ⟨(hγ t).isDistribution, (hγ t).isSymmetric, (hγ t).isOfDegree,
    fun i k => hasProperSupport_of_isConfinedOver fun C hC => ?_, (hγ t).apply_zero,
    (hγ t).apply_of_lt⟩, hd⟩
  obtain ⟨L, hL, hconf⟩ := exists_confined_flow h.isContractionKernel.isProper (i, k)
    (fun b _ => I.hasProperSupport Φ b.1 b.2) hC
  exact ⟨L, hL, hconf P subset_rfl γ (fun _ => h0 ▸ subset_rfl)
    (fun t => (hγ t).isDistribution) (fun t => (hγ t).eq_zero_or_weight) hd t⟩

/-- They are effective interactions.  With `LocalFlow.isRGFlow` this says that in the definition of
a quantisation proper supports need not be asked. -/
theorem isInteraction (Φ : Parametrix G) : IsInteraction (I.interaction Φ) := by
  have := T.isManifold
  have := T.t2Space
  have := T.borelSpace
  obtain ⟨P, hP⟩ := exists_isPropagatorDifference Φ Φ
  obtain ⟨γ, h0, -, hγ, -⟩ := I.isRGFlow hP
  exact h0 ▸ hγ 0

end LocalFlow

end BVTheory
