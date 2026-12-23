/-
The immersed curve invariant.
-/
import Canon.BorderedFloer.ImmersedCurve.Statements
import Canon.Lemmas.FurtherNotions.BorderedCurves.Proofs.CurveInvariant

/-!
# The immersed curve invariant exists

The properties of bordered Floer homology put into the assembly of the curve invariant.
-/

open scoped Manifold ContDiff
open FurtherNotions.BorderedCurves FurtherProofs.ImmersedCurves.FloerTheory.BorderedUniqueness

noncomputable section

namespace BorderedFloer

/-- **The immersed curve invariant** of a manifold with torus boundary.

Route: HRW's proof.  Where it cites Lipshitz–Ozsváth–Thurston, the invariant is read from nice
diagrams, by `FurtherNotions.BorderedCurves.isTorusCFD_iff_isCFD`.  That it is well defined is
`BorderedFloer.IsCFD.isHomotopyEquivalent`, from the invariance of the type D structure,
`BorderedFloer.typeDInvariant`.  The other lemmas lie in the namespace
`FurtherProofs.ImmersedCurves.FloerTheory.BorderedUniqueness`: that `CFD` exists is `exists_isCFD`;
that parametrisations act by bimodules is `isHomotopyEquivalent_twist_of_isCFD`, with departure: a
twist by a finger in a collar, the other twist by exchanging the axes.  That `CFD` of a manifold is
extendable is `Extend.isExtendable_of_isCFD`, from the acyclic diagram closed at the basepoint.  The
classification of extendable structures by curves is
`BorderedFloer.exists_decoratedCurves_of_reduced_extendable_proved`, with departure: in place of
sliding the crossover arrows of train tracks, a matrix is reduced by latest pivots and its basis
refined until whole steps match.  That homotopy equivalent structures have the same curves is
`BorderedFloer.CurveUniqueness.exists_equiv_isEquivalent_of_isPulledTight`, with departure: in place
of pairing the curves with arcs, their words and local systems are read off linear relations between
the sides of the square.  That the bimodule of a twist twists the curves is
`BorderedFloer.CurveTwist.isTypeDOfCurves_twist`; that twists lead from one parametrisation to every
other is `BorderedFloer.hasCurves_of_twist`.  The assembly is
`BorderedFloer.exists_immersedCurveInvariant_of_unique`. -/
theorem exists_immersedCurveInvariant_proved {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (_ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M))
    (φ₀ : ℝ × ℝ → M) (hφ₀ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ₀) :
    (∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H →
      ∃ (n : ℕ) (N : TypeD (Fin n)), IsTorusCFD (φ₀ ∘ H) N) ∧
    (∃ (r : ℕ) (C : Fin r → DecoratedCurve), IsCurveInvariant φ₀ C ∧
      (∀ c t, φ₀ ((C c).curve t) ∈ puncturedTorus (φ₀ 0)) ∧
      IsReducedCollection C ∧ (∀ c, (C c).IsImage id (C c)) ∧
      (∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → ∀ (n : ℕ) (N : TypeD (Fin n)),
        IsTorusCFD (φ₀ ∘ H) N → IsTypeDOfCurves N C H) ∧
      ∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → ∀ (r' : ℕ) (C' : Fin r' → DecoratedCurve),
        IsReducedCollection C' → (∀ c, (C' c).IsImage id (C' c)) → ∀ (n : ℕ) (N : TypeD (Fin n)),
          IsTorusCFD (φ₀ ∘ H) N → IsTypeDOfCurves N C' H →
            ∃ e : Fin r ≃ Fin r', ∀ c, DecoratedCurve.IsEquivalent {C c} {C' (e c)}) ∧
    ∀ (r₁ : ℕ) (C₁ : Fin r₁ → DecoratedCurve),
      (∀ c, IsReducedCollection fun _ : Fin 1 => C₁ c) → (∀ c, (C₁ c).IsImage id (C₁ c)) →
      ∃ (r₂ : ℕ) (C₂ : Fin r₂ → DecoratedCurve) (f : Fin r₁ → Fin r₂),
        IsReducedCollection C₂ ∧ (∀ b, (C₂ b).IsImage id (C₂ b)) ∧ Function.Surjective f ∧
        (∀ b, DecoratedCurve.IsDirectSum (fun c : {c // f c = b} => C₁ c) (C₂ b)) ∧
        ∀ (H : ℝ × ℝ ≃ₜ ℝ × ℝ), IsTorusChange H → ∀ (n : ℕ) (N : TypeD (Fin n)),
          (IsTypeDOfCurves N C₁ H ↔ IsTypeDOfCurves N C₂ H) :=
  ⟨fun _ hH => (exists_isCFD_comp _ho hφ₀ hH).imp fun _ => .imp fun N hN =>
    (isTorusCFD_iff_isCFD _ho N).2 hN, exists_isCurveInvariant _ho hφ₀,
    CurveUniqueness.exists_isReducedCollection_isDirectSum⟩

end BorderedFloer

end
