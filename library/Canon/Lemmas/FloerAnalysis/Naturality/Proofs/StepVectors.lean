/-
Spin^c structures on the four-manifolds of triples with two equivalent families.
-/
import Canon.Lemmas.Checks.HeegaardFloer.DomainSupport
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopProduct.Proofs.TriangleDegree
import Canon.Lemmas.FloerTheory.TriangleEdges.Proofs.Admissible
import Canon.Lemmas.FloerAnalysis.Naturality.PairedAdmissible
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.ChernWindings
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.JumpVectors
import Canon.Lemmas.FloerAnalysis.Naturality.SurfaceLifts
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Orientation.Torsor.Proofs.Duality
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinAdmissible.ChernExists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.Proofs.PositiveFrame

/-!
# Structures on the four-manifolds of steps

Let two families of a triple-diagram be equivalent, the third family being one of the diagram of a
three-manifold.  The windings of a `Spin^c` structure round this family give a characteristic vector
of the four-manifold, which restricts to the structure on both diagrams of the three-manifold and is
zero on the pair of equivalent families.

## Main results

* `FloerAnalysis.TripleData.exists_upperVector`, `FloerAnalysis.TripleData.exists_lowerVector`:
  the vectors.
* `FloerAnalysis.TripleData.exists_isAdmissible_upper`,
  `FloerAnalysis.TripleData.exists_isAdmissible_lower`: a triple that is admissible for pairings
  is admissible for them.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Manifold3 HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.AnalyticDiagram
open HeegaardFloer.HasChernPairing

noncomputable section

namespace FloerAnalysis

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}
  {a b c : Fin (D.genus + 1 - 1) → Circle → D.Surface} {φ φ' : X.carrier → ℤ} {θ : X.carrier → ℂ}
  {w : Fin (D.genus + 1 - 1) → ℤ} {s : X.SpinClass} {k : ℤ}

/-- **Domains dual to one map** for the first family and one of the others have the same value. -/
theorem jumpVector_eq_of_hasSurfaceLifts (hT : IsPointedTriple a b c D.basepoint)
    (h0 : ∀ i j, algebraicIntersection (b i) (c j) = 0) (h : HasSurfaceLifts a b φ θ)
    (h' : HasSurfaceLifts a c φ' θ)
    (hφ : IsDoublyPeriodicDomain a b D.basepoint (φ ∘ D.inclusion))
    (hφ' : IsDoublyPeriodicDomain a c D.basepoint (φ' ∘ D.inclusion)) :
    jumpVector hT h0 w (φ ∘ D.inclusion) = jumpVector hT h0 w (φ' ∘ D.inclusion) := by
  obtain ⟨f, g, hf, hg, hfθ, hgθ, hfg⟩ := h
  obtain ⟨f', g', hf', hg', hfθ', hgθ', hfg'⟩ := h'
  obtain ⟨-, ha, hb, hc, -⟩ := id hT
  have t := hT.isTriplyPeriodicDomain.1 hφ
  have t' := hT.isTriplyPeriodicDomain.2.2 hφ'
  have hC : IsClosed (circleSet b ∪ circleSet c) :=
    (SmallTranslate.isClosed_circleSet hb.isCurveFamily).union
      (SmallTranslate.isClosed_circleSet hc.isCurveFamily)
  -- the difference of the domains is locally constant off the last two families
  set F : D.Surface → ℝ := fun q => f D.basepoint - f' D.basepoint + (g' q - g q) with hF
  have hint : ∀ q ∈ (circleSet b ∪ circleSet c)ᶜ, ∃ m : ℤ, F q = m := fun q hq => by
    obtain ⟨m, hm⟩ := SpinAdmissible.exists_int_of_exp_eq
      ((hfθ _ ha.2.2.2).symm.trans (hfθ' _ ha.2.2.2))
    obtain ⟨n, hn⟩ := SpinAdmissible.exists_int_of_exp_eq
      ((hgθ' q fun h => hq (.inr h)).symm.trans (hgθ q fun h => hq (.inl h)))
    exact ⟨m + n, by simp [hF, hm, hn]⟩
  have hFc : ContinuousOn F (circleSet b ∪ circleSet c)ᶜ := continuousOn_const.add
    ((hg'.mono (compl_subset_compl.2 subset_union_right)).sub
      (hg.mono (compl_subset_compl.2 subset_union_left)))
  have h := jumpVector_eq_zero hT h0 (w := w) (t.add t'.neg) (W := fun q => ⌊F q⌋)
    (fun q hq => HS.eventually_eq_of_components hC (fun x hx y hy => congrArg Int.floor
      (SpinAdmissible.eq_of_isPreconnected_of_intValued isPreconnected_connectedComponentIn
        (hFc.mono (connectedComponentIn_subset _ _))
        (fun y hy => hint y (connectedComponentIn_subset _ _ hy)) hy
          (mem_connectedComponentIn hx))) hq) fun q hq => by
    have hqa : q ∉ circleSet a := fun h => hq (.inl (.inl h))
    have e := SpinAdmissible.eq_of_isPreconnected_of_intValued (f := fun q => f q - f' q) ha.2.2.1
      (hf.sub hf') (fun x hx => SpinAdmissible.exists_int_of_exp_eq
        ((hfθ x hx).symm.trans (hfθ' x hx))) hqa ha.2.2.2
    have e₁ := hfg q fun h => hq (.inl h)
    have e₂ := hfg' q fun h => hq (h.imp_left .inl)
    rw [eq_comm, Int.floor_eq_iff]
    simp only [hF, Pi.add_apply, Function.comp_apply, Pi.neg_apply, Int.cast_add, Int.cast_neg,
      ← e₁, ← e₂]
    constructor <;> linarith
  rw [CharacteristicVector.map_add _ _ _ t t'.neg, CharacteristicVector.map_neg _ t'] at h
  omega

/-- **A vector that restricts to a structure of the manifold** has the values of its first Chern
class on the periodic domains of a diagram. -/
theorem HasRestriction.hasChernPairing {K : CharacteristicVector a b c D.basepoint}
    {α β : Fin (D.genus + 1 - 1) → Circle → D.Surface} (h : HasRestriction K α β s)
    {p : Fin 1 → X.carrier} (hD : IsPointedHeegaardDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ α i) (fun i => D.inclusion ∘ β i) p)
    (hφ : IsPeriodicDomain (D.lowerBody ∩ D.upperBody) (circleSet fun i => D.inclusion ∘ α i)
      (circleSet fun i => D.inclusion ∘ β i) {D.inclusion D.basepoint} φ) :
    HasChernPairing X.orientation D.lowerBody D.upperBody (fun i => D.inclusion ∘ α i)
      (fun i => D.inclusion ∘ β i) φ s (K (φ ∘ D.inclusion)) := by
  obtain ⟨e, he, ho⟩ := FurtherProofs.DInvariant.FloerAnalysis.SpinPairing.exists_positive_frame
    X.orientation
  obtain ⟨θ, hθ⟩ :=
    FurtherProofs.DInvariant.FloerAnalysis.Orientation.exists_isDual_of_isPeriodicDomain
      X.orientation hD hφ
  obtain ⟨k, hk⟩ := FurtherProofs.DInvariant.FloerAnalysis.SpinAdmissible.exists_hasChernPairing
    X.orientation he ho
    (continuous_subtype_val.comp θ.continuous) (fun x => (θ x).norm_coe) hθ s
  exact h φ k hφ hk ▸ hk

/-- **Admissibility from pairings.**  A triple that is admissible for relations that hold of the
values of a vector is admissible for it, if the vector is zero on the last pair. -/
theorem isTriangleAdmissibleFor_of_isAdmissibleForPairings
    {K : CharacteristicVector a b c D.basepoint} (hK : IsTorsionOn K b c)
    {c₁ c₃ : (X.carrier → ℤ) → ℤ → Prop} {f : Flavour} (hT : IsPointedTriple a b c D.basepoint)
    (h₁ : ∀ φ, IsPeriodicDomain (D.lowerBody ∩ D.upperBody) (circleSet fun i => D.inclusion ∘ a i)
      (circleSet fun i => D.inclusion ∘ b i) {D.inclusion D.basepoint} φ →
        c₁ φ (K (φ ∘ D.inclusion)))
    (h₃ : ∀ φ, IsPeriodicDomain (D.lowerBody ∩ D.upperBody) (circleSet fun i => D.inclusion ∘ a i)
      (circleSet fun i => D.inclusion ∘ c i) {D.inclusion D.basepoint} φ →
        c₃ φ (K (φ ∘ D.inclusion)))
    (h : IsAdmissibleForPairings (D.lowerBody ∩ D.upperBody) (fun i => D.inclusion ∘ a i)
      (fun i => D.inclusion ∘ b i) (fun i => D.inclusion ∘ c i) (D.inclusion D.basepoint) c₁
      (fun _ k => k = 0) c₃ f) : IsTriangleAdmissibleFor K f true := by
  have hι := D.isDiagram.complexStructure.isEmbedding
  have hr := D.isDiagram.complexStructure.range_eq
  have hx : ∀ (P : D.Surface → ℤ) q, extend D.inclusion P 0 (D.inclusion q) = P q :=
    fun P q => hι.injective.extend_apply P 0 q
  have hx' : ∀ P : D.Surface → ℤ, extend D.inclusion P 0 ∘ D.inclusion = P := fun P =>
    funext (hx P)
  have hR : (D.lowerBody ∩ D.upperBody) \ ((circleSet fun i => D.inclusion ∘ a i) ∪
      (circleSet fun i => D.inclusion ∘ b i) ∪ circleSet fun i => D.inclusion ∘ c i) =
      D.inclusion '' offTriple a b c := by
    simp only [offTriple, D.image_compl, image_union, circleSet_comp]
  have hs : ∀ (P₁ P₂ P₃ : D.Surface → ℤ) q, (P₁ + P₂ + P₃) q = P₁ q + P₂ q + P₃ q :=
    fun _ _ _ _ => rfl
  have key : ∀ P P₁ P₂ P₃, IsDoublyPeriodicSum a b c D.basepoint P P₁ P₂ P₃ →
      ((-1 : ℤ) ∈ f.levels → ∀ n : ℕ, K P₁ + K P₂ + K P₃ = 2 * n →
        ∃ p ∈ offTriple a b c, (n : ℤ) < P p) ∧
      ((-1 : ℤ) ∉ f.levels → K P₁ + K P₂ + K P₃ = 0 →
        (∃ p ∈ offTriple a b c, 0 < P p) ∧ ∃ p ∈ offTriple a b c, P p < 0) := by
    rintro P P₁ P₂ P₃ ⟨-, h0, d₁, d₂, d₃, rfl⟩
    have e₁ := FloerTheory.TriangleEdges.isPeriodicDomain_extend hι hr d₁
    have e₂ := FloerTheory.TriangleEdges.isPeriodicDomain_extend hι hr d₂
    have e₃ := FloerTheory.TriangleEdges.isPeriodicDomain_extend hι hr d₃
    have := h _ _ _ e₁ e₂ e₃ (by
      simpa only [hR, exists_mem_image, hx, hs] using h0) _ _ _ (h₁ _ e₁)
      (hK _ d₂) (h₃ _ e₃)
    simpa only [hR, exists_mem_image, hx, hx', hs] using this
  refine ⟨fun hf P P₁ P₂ P₃ hP => (key _ _ _ _ hP).1 hf, fun hf P P₁ P₂ P₃ hP =>
    (key _ _ _ _ hP).2 hf, ?_⟩
  rintro rfl P hP hne n hn
  have h := (key P 0 P 0 ⟨hT.isTriplyPeriodicDomain.2.1 hP, hne, isDoublyPeriodicDomain_zero, hP,
    isDoublyPeriodicDomain_zero, by simp⟩).2 (fun h : (0 : ℤ) ≤ -1 => by omega) (by
      simp [K.map_zero, hK P hP])
  rw [hK P hP] at hn
  rw [show n = 0 by omega]
  exact h.1

/-- A map dual to a domain of two families is dual to a periodic domain of the diagram, on which the
first Chern class has the same value. -/
theorem exists_hasChernPairing_of_isDual {α β : Fin (D.genus + 1 - 1) → Circle → X.carrier}
    (h : HasChernPairing X.orientation D.lowerBody D.upperBody α β φ s k) :
    ∃ (θ : X.carrier → ℂ) (φ' : X.carrier → ℤ), IsDual D.lowerBody D.upperBody α β φ θ ∧
      IsDual D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) φ' θ ∧
      IsPeriodicDomain (D.lowerBody ∩ D.upperBody) (circleSet fun i => D.inclusion ∘ D.lower i)
        (circleSet fun i => D.inclusion ∘ D.upper i) {D.inclusion D.basepoint} φ' ∧
      HasChernPairing X.orientation D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) φ' s k := by
  obtain ⟨e, he, u, hu, θ, ho, hs, hus, hθ, hθ1, hd, hk⟩ := h
  obtain ⟨φ', hφ', hd'⟩ :=
    FurtherProofs.DInvariant.FloerAnalysis.Orientation.exists_isPeriodicDomain_isDual
      X.orientation
    D.isDiagram.isPointed ⟨fun x => ⟨θ x, mem_sphere_zero_iff_norm.2 (hθ1 x)⟩,
      hθ.continuous.subtype_mk _⟩
  exact ⟨θ, φ', hd, hd', hφ', e, he, u, hu, θ, ho, hs, hus, hθ, hθ1, hd', hk⟩

namespace TripleData

variable (T : TripleData D)

/-- **Structures for changes of the upper circles.** -/
theorem exists_upperVector (heq : AreEquivalentFamilies D.basepoint D.upper T.third)
    (s : X.SpinClass) :
    ∃ K : CharacteristicVector D.lower D.upper T.third D.basepoint,
      HasRestriction K D.lower D.upper s ∧ HasRestriction K D.lower T.third s ∧
        IsTorsionOn K D.upper T.third := by
  obtain ⟨w, _, hw⟩ := T.exists_chernWindings s
  have hT := T.isPointedTriple
  have h0 := FurtherTheory.FloerNaturality.algebraicIntersection_eq_zero_of_windingSpan hT
    (FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies heq)
  have h₁ : HasRestriction (jumpVector hT h0 w) D.lower D.upper s := fun φ k hφ hk => by
    obtain ⟨A, A', hA, e, -⟩ := hw φ k hφ hk
    rw [jumpVector_apply hT h0 hA, e]
  refine ⟨_, h₁, fun φ k hφ hk => ?_, fun P => jumpVector_eq_zero_of_isDoublyPeriodicDomain hT h0⟩
  obtain ⟨θ, φ', hd, hd', hφ', hk'⟩ := exists_hasChernPairing_of_isDual hk
  rw [← h₁ φ' k hφ' hk', jumpVector_eq_of_hasSurfaceLifts hT h0 (.of_isDual hd') (.of_isDual hd)
    (isDoublyPeriodicDomain_comp_inclusion hφ') (isDoublyPeriodicDomain_comp_inclusion hφ)]

/-- **Structures for changes of the lower circles.** -/
theorem exists_lowerVector (heq : AreEquivalentFamilies D.basepoint D.lower T.third)
    (s : X.SpinClass) :
    ∃ K : CharacteristicVector D.upper D.lower T.third D.basepoint,
      HasRestriction K D.lower D.upper s ∧ HasRestriction K T.third D.upper s ∧
        IsTorsionOn K D.lower T.third := by
  obtain ⟨_, w, hw⟩ := T.exists_chernWindings s
  have hT := T.isPointedTriple.swap
  have h0 := FurtherTheory.FloerNaturality.algebraicIntersection_eq_zero_of_windingSpan hT
    (FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies heq)
  have h₁ : HasRestriction (jumpVector hT h0 w) D.lower D.upper s := fun φ k hφ hk => by
    obtain ⟨A, A', hA, -, e⟩ := hw φ k hφ hk
    rw [jumpVector_apply hT h0 (FloerTheory.AbsoluteGrading.hasPeriodicBoundary_comm₁₂ hA), e]
  refine ⟨_, h₁, fun φ k hφ hk => ?_, fun P => jumpVector_eq_zero_of_isDoublyPeriodicDomain hT h0⟩
  obtain ⟨θ, φ', hd, hd', hφ', hk'⟩ := exists_hasChernPairing_of_isDual hk
  have p := (isDoublyPeriodicDomain_comp_inclusion hφ).swap
  have p' := (isDoublyPeriodicDomain_comp_inclusion hφ').swap
  have h := jumpVector_eq_of_hasSurfaceLifts (w := w) hT h0 (HasSurfaceLifts.of_isDual hd').symm
    (HasSurfaceLifts.of_isDual hd).symm p'.neg p.neg
  have e := CharacteristicVector.map_neg (jumpVector hT h0 w) (hT.isTriplyPeriodicDomain.2.2 p)
  have e' := CharacteristicVector.map_neg (jumpVector hT h0 w) (hT.isTriplyPeriodicDomain.1 p')
  rw [← h₁ φ' k hφ' hk']
  exact neg_injective ((e.symm.trans h.symm).trans e')

variable {f : Flavour}

/-- **An admissible triple for a change of the upper circles.** -/
theorem exists_isAdmissible_upper (heq : AreEquivalentFamilies D.basepoint D.upper T.third)
    {p : Fin 1 → X.carrier} (hD : IsPointedHeegaardDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ T.third i) p)
    (h : IsAdmissibleForPairings (D.lowerBody ∩ D.upperBody) (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (fun i => D.inclusion ∘ T.third i)
      (D.inclusion D.basepoint)
      (fun P k => HasChernPairing X.orientation D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i) P s k)
      (fun _ k => k = 0)
      (fun P k => HasChernPairing X.orientation D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ T.third i) P s k) f) :
    ∃ K : CharacteristicVector D.lower D.upper T.third D.basepoint,
      HasRestriction K D.lower D.upper s ∧ HasRestriction K D.lower T.third s ∧
        IsTorsionOn K D.upper T.third ∧ IsTriangleAdmissibleFor K f true := by
  obtain ⟨K, h₁, h₃, h₂⟩ := T.exists_upperVector heq s
  exact ⟨K, h₁, h₃, h₂, isTriangleAdmissibleFor_of_isAdmissibleForPairings h₂ T.isPointedTriple
    (fun _ hφ => h₁.hasChernPairing D.isDiagram.isPointed hφ)
    (fun _ hφ => h₃.hasChernPairing hD hφ) h⟩

/-- **An admissible triple for a change of the lower circles.** -/
theorem exists_isAdmissible_lower (heq : AreEquivalentFamilies D.basepoint D.lower T.third)
    {p : Fin 1 → X.carrier} (hD : IsPointedHeegaardDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ T.third i) (fun i => D.inclusion ∘ D.upper i) p)
    (h : IsAdmissibleForPairings (D.lowerBody ∩ D.upperBody) (fun i => D.inclusion ∘ T.third i)
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (D.inclusion D.basepoint) (fun _ k => k = 0)
      (fun P k => HasChernPairing X.orientation D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i) P s k)
      (fun P k => HasChernPairing X.orientation D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ T.third i) (fun i => D.inclusion ∘ D.upper i) P s k) f) :
    ∃ K : CharacteristicVector D.upper D.lower T.third D.basepoint,
      HasRestriction K D.lower D.upper s ∧ HasRestriction K T.third D.upper s ∧
        IsTorsionOn K D.lower T.third ∧ IsTriangleAdmissibleFor K f true := by
  obtain ⟨K, h₁, h₃, h₂⟩ := T.exists_lowerVector heq s
  exact ⟨K, h₁, h₃, h₂, isTriangleAdmissibleFor_of_isAdmissibleForPairings h₂ T.isPointedTriple.swap
    (fun _ hφ => h₁.hasChernPairing D.isDiagram.isPointed (isPeriodicDomain_swap hφ))
    (fun _ hφ => h₃.hasChernPairing hD (isPeriodicDomain_swap hφ))
    (isAdmissibleForPairings_reverse h rfl (fun _ _ h => h) (fun _ _ h => h) fun _ _ h => h)⟩

end TripleData

end FloerAnalysis

end
