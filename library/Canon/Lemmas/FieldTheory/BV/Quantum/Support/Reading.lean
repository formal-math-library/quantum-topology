/-
Weaker conditions on the supports of interactions give the same quantisations and observables.
-/
import Canon.Lemmas.FieldTheory.BV.ProperSupport
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.LocalFlow

/-!
# Quantisations with another condition on supports

The support of an interaction of `k` fields is proper if each of its projections to the manifold is
a proper map.  For two and more fields this implies that the projections that forget one of the
points are proper maps, and for three and more it says more.  Quantisations and their observables do
not see the difference: whatever condition is asked of supports in place of properness, if proper
supports satisfy it, then the quantisations and the flows along their interactions are the same.

## Main definitions and results

* `BVTheory.IsRGFlowWith`, `BVTheory.IsObservableFlowWith`, `BVTheory.IsQuantisationWith`: the
  flow, its linearisation and quantisations, with any condition on supports.
* `BVTheory.isRGFlowWith_iff`, `BVTheory.isObservableFlowWith_iff`,
  `BVTheory.isQuantisationWith_iff`: they do not depend on it.
* `BVTheory.isQuantisationWith_forget_iff`: the case of the projections that forget one point.
-/

open scoped Manifold ContDiff Topology
open Filter Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  (S : ∀ k : ℕ, Set (Fin k → M) → Prop)

section Flow

variable {E : FieldBundle n M}

/-- An effective interaction with the condition `S` on the supports of its coefficients in place of
properness. -/
structure IsInteractionWith (A : Series E) : Prop extends IsFormalInteraction A where
  /-- The condition on supports. -/
  support : ∀ i k, S k (distSupport (A i k))

/-- `IsRGFlow` with the condition `S` on supports in place of properness. -/
def IsRGFlowWith (P : Kernel E 2) (A B : Series E) : Prop :=
  ∃ γ : ℝ → Series E, γ 0 = A ∧ γ 1 = B ∧ (∀ t, IsInteractionWith S (γ t)) ∧
    ∀ i m, 0 < m → ∀ (w : Kernel E m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w)
        (hbarShift (fun _ => contract P) (γ t) i m w +
          (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t

/-- `IsObservableFlow` with the condition `S` on the supports of interactions in place of
properness. -/
def IsObservableFlowWith (P : Kernel E 2) (A O R : Series E) : Prop :=
  ∃ γ η : ℝ → Series E, γ 0 = A ∧ (∀ t, IsInteractionWith S (γ t)) ∧
    (∀ i m (w : Kernel E m), IsTestKernel w → η 0 i m w = O i m w) ∧ η 1 = R ∧
    (∀ t i k, IsDistribution (η t i k) ∧ IsSymmetric (η t i k) ∧
      HasCompactSupportIn (η t i k) Set.univ) ∧
    (∀ i m, 0 < m → ∀ (w : Kernel E m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w)
        (hbarShift (fun _ => contract P) (γ t) i m w +
          (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) ∧
    ∀ i m, ∀ (w : Kernel E m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => η t i m w)
        (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t

variable {S} {P : Kernel E 2} {A : Series E}

theorem IsInteraction.isInteractionWith
    (hS : ∀ (k : ℕ) (F : Functional E k), HasProperSupport F → S k (distSupport F))
    (hA : IsInteraction A) : IsInteractionWith S A :=
  ⟨⟨hA.isDistribution, hA.isSymmetric, hA.isOfDegree, hA.apply_zero, hA.apply_of_lt⟩,
    fun i k => hS k _ (hA.hasProperSupport i k)⟩

variable [T2Space M]

/-- The projections of the support of a functional of two or more fields that forget one of the
points are proper maps if its projections to single points are. -/
theorem HasProperSupport.isProperMap_forget {k : ℕ} {F : Functional E k} (hF : HasProperSupport F)
    (hk : 1 < k) (j : Fin k) :
    IsProperMap fun (x : distSupport F) (i : {i : Fin k // i ≠ j}) => x.1 i := by
  have := Fin.nontrivial_iff_two_le.2 hk
  obtain ⟨i, hi⟩ := exists_ne j
  exact isProperMap_of_comp_of_t2
    (continuous_pi fun i => (continuous_apply i.1).comp continuous_subtype_val)
    (continuous_apply (⟨i, hi⟩ : {i : Fin k // i ≠ j})) (hasProperSupport_iff_isProperMap.1 hF i)

/-- A path that starts at an interaction and solves the equation of the flow consists of
interactions: nothing has to be asked of the supports on it. -/
theorem IsContractionKernel.isInteraction_path (hP : IsContractionKernel P) {γ : ℝ → Series E}
    (h0 : IsInteraction (γ 0)) (hγ : ∀ t, IsFormalInteraction (γ t))
    (hd : ∀ i m, 0 < m → ∀ (w : Kernel E m), IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
        (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) (t : ℝ) : IsInteraction (γ t) := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  refine ⟨(hγ t).isDistribution, (hγ t).isSymmetric, (hγ t).isOfDegree, fun i k =>
    hasProperSupport_of_isConfinedOver fun C hC => ?_, (hγ t).apply_zero, (hγ t).apply_of_lt⟩
  obtain ⟨L, hL, h⟩ :=
    exists_confined_flow hP.isProper (i, k) (fun b _ => h0.hasProperSupport b.1 b.2) hC
  exact ⟨L, hL, h P subset_rfl γ (fun _ => subset_rfl) (fun t => (hγ t).isDistribution)
    (fun t => (hγ t).eq_zero_or_weight) hd t⟩

/-- **The flow does not depend on the condition on supports** that is asked along it. -/
theorem isRGFlowWith_iff
    (hS : ∀ (k : ℕ) (F : Functional E k), HasProperSupport F → S k (distSupport F))
    (hP : IsContractionKernel P) (hA : IsInteraction A) {B : Series E} :
    IsRGFlowWith S P A B ↔ IsRGFlow P A B :=
  exists_congr fun _ => and_congr_right fun h0 => and_congr_right fun _ =>
    ⟨fun ⟨h, hd⟩ => ⟨hP.isInteraction_path (h0 ▸ hA) (fun t => (h t).toIsFormalInteraction) hd, hd⟩,
      fun ⟨h, hd⟩ => ⟨fun t => (h t).isInteractionWith hS, hd⟩⟩

/-- **The linearised flow does not depend on the condition on supports** that is asked of the
interactions along it. -/
theorem isObservableFlowWith_iff
    (hS : ∀ (k : ℕ) (F : Functional E k), HasProperSupport F → S k (distSupport F))
    (hP : IsContractionKernel P) (hA : IsInteraction A) {O R : Series E} :
    IsObservableFlowWith S P A O R ↔ IsObservableFlow P A O R :=
  exists₂_congr fun _ _ => and_congr_right fun h0 =>
    ⟨fun ⟨h, hO, hR, hη, hd, he⟩ => ⟨hP.isInteraction_path (h0 ▸ hA)
        (fun t => (h t).toIsFormalInteraction) hd, hO, hR, hη, hd, he⟩,
      fun ⟨h, hr⟩ => ⟨fun t => (h t).isInteractionWith hS, hr⟩⟩

end Flow

variable [MeasurableSpace M] {T : ClassicalTheory n M}

/-- The conditions of a quantisation on a family of interactions, one for each parametrix, with the
condition `S` on supports in place of properness. -/
structure IsQuantisationWith (G : GaugeFixing T) (J : Parametrix G → Series T.bundle) :
    Prop where
  /-- It consists of interactions. -/
  isInteraction : ∀ Φ, IsInteractionWith S (J Φ)
  /-- It has smooth first derivatives. -/
  exists_firstDerivative : ∀ Φ i k, ∃ δ, IsFirstDerivative T.density (J Φ i (1 + k)) δ
  /-- The renormalisation group equation. -/
  isRGFlow : ∀ Φ Ψ P, IsPropagatorDifference Φ Ψ P → IsRGFlowWith S P (J Φ) (J Ψ)
  /-- The quantum master equation at every scale. -/
  master_equation : ∀ Φ K, IsRegularisedKernel Φ K → ∀ i m, 0 < m →
    ∀ w : Kernel T.bundle m, IsTestKernel w →
      opDerivation T.differential (J Φ i m) w + hbarShift (fun _ => bvLaplacian K) (J Φ) i m w +
        (1 / 2 : ℝ) * regularisedBracket K (J Φ) (J Φ) i m w = 0
  /-- Locality. -/
  locality : ∀ i k (W : Set (Fin k → M)), IsDiagonalNhd W → ∃ W', IsDiagonalNhd W' ∧
    ∀ Φ : Parametrix G, Φ.IsWithin W' → distSupport (J Φ i k) ⊆ W
  /-- The classical limit. -/
  tendsto_interaction : ∀ Φ : ℕ → Parametrix G, TendsToZero Φ → PropagatorsTendToZero Φ →
    ∀ (k : ℕ) (w : Kernel T.bundle k), IsTestKernel w →
      Tendsto (fun j => J (Φ j) 0 k w) atTop (𝓝 (T.interaction k w))

variable {S} {G : GaugeFixing T} [SecondCountableTopology M] {J : Parametrix G → Series T.bundle}

/-- **Quantisations do not depend on the condition on supports.**  If proper supports satisfy the
condition `S`, then the families of interactions with `S` in place of properness are those of the
quantisations. -/
theorem isQuantisationWith_iff
    (hS : ∀ (k : ℕ) (F : Functional T.bundle k), HasProperSupport F → S k (distSupport F)) :
    IsQuantisationWith S G J ↔ ∃ I : Quantisation G, I.interaction = J := by
  constructor
  · intro h
    let L : LocalFlow G := ⟨J, fun Φ Ψ P hP => by
      obtain ⟨γ, h0, h1, hγ, hd⟩ := h.isRGFlow Φ Ψ P hP
      exact ⟨γ, h0, h1, fun t => (hγ t).toIsFormalInteraction, hd⟩, h.locality⟩
    exact ⟨⟨J, L.isInteraction, h.exists_firstDerivative, fun Φ Ψ P hP => L.isRGFlow hP,
      h.master_equation, h.locality, h.tendsto_interaction⟩, rfl⟩
  · rintro ⟨I, rfl⟩
    have := T.isManifold
    have := T.t2Space
    have := T.borelSpace
    exact ⟨fun Φ => (I.isInteraction Φ).isInteractionWith hS, I.exists_firstDerivative,
      fun Φ Ψ P hP => (isRGFlowWith_iff hS hP.isContractionKernel (I.isInteraction Φ)).2
        (I.isRGFlow Φ Ψ P hP), I.master_equation, I.locality, I.tendsto_interaction⟩

/-- If of the supports of functionals of two and more fields only the projections that forget one of
the points are asked to be proper maps, then the quantisations are the same. -/
theorem isQuantisationWith_forget_iff :
    IsQuantisationWith (fun k Z => 1 < k → ∀ j : Fin k,
      IsProperMap fun (x : Z) (i : {i : Fin k // i ≠ j}) => x.1 i) G J ↔
        ∃ I : Quantisation G, I.interaction = J :=
  have := T.t2Space
  isQuantisationWith_iff fun _ _ hF hk j => hF.isProperMap_forget hk j

end BVTheory
