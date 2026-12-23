/-
Odd functions of the weights of perturbation schemes.
-/
import Canon.Geometry.SkeinCount.Scheme

/-!
# Odd functions of weights

The axioms on the weights of a perturbation scheme say that certain weights are equal up to sign.
So they are preserved by odd functions of the weights, such as the function zero.

## Main result

* `SkeinsOnBranes.PerturbationScheme.IsAdequate.zero`: an adequate scheme is adequate for the weight
  zero.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.PerturbationScheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M} {A : B.RelativeClass}
  {S : PerturbationScheme B.toBraneFamily A} {P : Set S.Param} {γ : ℝ → S.Param}

/-- An odd function of the weights of an arc gives weights of it. -/
theorem HasWeightedArc.comp {R R' : Type*} [Ring R] [Ring R'] {w : S.Param → S.Point → R}
    {q : S.over γ} (h : S.HasWeightedArc w γ q) {φ : R → R'} (hφ : ∀ x, φ (-x) = -φ x) :
    S.HasWeightedArc (fun l c => φ (w l c)) γ q := by
  obtain ⟨δ, W, hδ, h0, hp, hside⟩ := h
  refine ⟨δ, φ W, hδ, h0, hp, fun I hI => ?_⟩
  obtain ⟨ε, ⟨rfl, hm⟩ | ⟨rfl, hm⟩, hw⟩ := hside I hI
  · exact ⟨1, Or.inl ⟨rfl, hm⟩, fun x hx => (congrArg φ (hw x hx)).trans (by simp)⟩
  · exact ⟨-1, Or.inr ⟨rfl, hm⟩, fun x hx => (congrArg φ (hw x hx)).trans (by simp [hφ])⟩

/-- An odd function of the weights of a standard degeneration gives weights of it. -/
theorem isStandardDegeneration_comp {R R' : Type*} [Ring R] [Ring R'] {w : S.Param → S.Point → R}
    {t₀ : ℝ} {c₀ : S.Point} {node : Sym2 (S.curve c₀).carrier} {ι κ : Type} {D : Set ℂ}
    {f : ℝ → ι → ℂ → Fin 3 → ℂ} {D' : ℝ → Set ℂ} {h : ℝ → κ → ℂ → Fin 3 → ℂ}
    (hd : IsStandardDegeneration B.toBraneFamily S.time S.curve S.moduli w γ t₀ c₀ node D f D' h)
    {φ : R → R'}
    (hφ : ∀ x, φ (-x) = -φ x) :
    IsStandardDegeneration B.toBraneFamily S.time S.curve S.moduli (fun l c => φ (w l c))
    γ t₀ c₀ node D f D'
      h := by
  obtain ⟨a, b, O, r, T, W, e, g, U, Φ, ha₀, hiso, hac, hbc, hO, hr, hg, hΦ, hnode, hall⟩ := hd
  have he : φ (e • W) = e • φ W := by
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp [hφ]
  exact ⟨a, b, O, r, T, φ W, e, g, U, Φ, ha₀, hiso, hac, hbc, hO, hr, hg, hΦ, hnode,
    fun t ht => ⟨(hall t ht).1, (hall t ht).2.1, (hall t ht).2.2.1, fun h =>
      congrArg φ ((hall t ht).2.2.2.1 h), fun h => ⟨(congrArg φ ((hall t ht).2.2.2.2 h).1).trans he,
        ((hall t ht).2.2.2.2 h).2⟩⟩⟩

/-- An odd function of the weights of a crossing gives weights of it. -/
theorem crossing_comp {R R' : Type*} [Ring R] [Ring R'] {w : S.Param → S.Point → R} {t : ℝ}
    {c : S.Point} (h : IsHyperbolicCrossing B.toBraneFamily S.time S.curve S.moduli w γ t c ∨
      IsEllipticCrossing B.toBraneFamily S.time S.curve S.moduli w γ t c ∨
      IsFramingChange B.toBraneFamily S.time S.curve S.moduli γ t c ∨
      IsReturnCrossing B.toBraneFamily S.time S.curve γ t c) {φ : R → R'}
      (hφ : ∀ x, φ (-x) = -φ x) :
    IsHyperbolicCrossing B.toBraneFamily S.time S.curve S.moduli (fun l c => φ (w l c)) γ t c ∨
      IsEllipticCrossing B.toBraneFamily S.time S.curve S.moduli (fun l c => φ (w l c)) γ t c ∨
      IsFramingChange B.toBraneFamily S.time S.curve S.moduli γ t c ∨
      IsReturnCrossing B.toBraneFamily S.time S.curve γ t c := by
  obtain ⟨h₁, h₂, h₃, x, y, h₄, h₅, h₆, h₇, h₈, h₉⟩ | ⟨h₁, x, h₂, h₃, h₄, h₅, h₆⟩ | hc := h
  · exact Or.inl ⟨h₁, h₂, h₃, x, y, h₄, h₅, h₆, h₇, h₈, isStandardDegeneration_comp h₉ hφ⟩
  · exact Or.inr (Or.inl ⟨h₁, x, h₂, h₃, h₄, h₅, isStandardDegeneration_comp h₆ hφ⟩)
  · exact Or.inr (Or.inr hc)

variable {a b : S.Param} {η : Path a b}

/-- A generic path is one without weights. -/
theorem IsGenericPath.zero {w : S.Param → S.Point → ℤ} (h : S.IsGenericPath w η) :
    S.IsGenericPath 0 η where
  isCompact := h.isCompact
  isWeightedArc q hq := HasWeightedArc.comp (h.isWeightedArc q hq) (φ := fun _ => 0) (by simp)
  injOn := h.injOn
  disjoint := h.disjoint
  finite := h.finite
  crossing q hq := crossing_comp (h.crossing q hq) (φ := fun _ => 0) (by simp)

/-- An adequate scheme is adequate without weights. -/
theorem IsAdequate.zero {w : S.Param → S.Point → ℤ} (h : S.IsAdequate P w) : S.IsAdequate P 0 where
  coherence := h.coherence
  isCompact := h.isCompact
  isDiscrete := h.isDiscrete
  isEmbedded := h.isEmbedded
  isCoveringMap a b γ hγ := ⟨(h.isCoveringMap a b γ hγ).1, .const _⟩
  exists_path a ha b hb :=
    let ⟨γ, hγ⟩ := h.exists_path a ha b hb
    ⟨γ, hγ.zero⟩

end SkeinsOnBranes.PerturbationScheme
