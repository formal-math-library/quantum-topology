/-
A complex structure on an oriented surface for which finitely many points are in general position.
-/
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticForms
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.SmoothClassification

/-!
# Complex structures with finitely many points in general position

A hyperelliptic surface of genus `g` is diffeomorphic to every closed oriented surface of
genus `g`, and after a motion of finitely many points no holomorphic sphere passes through a
divisor of `g` of the chosen points.  This is the generic complex structure that Heegaard Floer
theory starts from.

## Main results

* `FloerAnalysis.Diag.IsHyperellipticModel.exists_diffeomorph_generic`.
-/

open Set Function

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag.IsHyperellipticModel

/-- A hyperelliptic surface of genus `g` is identified with a closed oriented surface of genus `g`,
preserving orientation, so that no non-constant holomorphic sphere passes through a divisor of
`g` distinct points over a given finite set. -/
theorem exists_diffeomorph_generic {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [ConnectedSpace S] {g : ℕ} {p q : Polynomial ℂ}
    {x y u v : S → ℂ} {U₀ U₁ : Set S} (h : IsHyperellipticModel g p q x y u v U₀ U₁)
    (hS : Surface.IsOfType S g 0 0) (oS : Manifold.Orientation 𝓘(ℝ, ℂ) S) {X : Type*}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    (hX : Surface.IsOfType X g 0 0) (oX : Manifold.Orientation (𝓡 2) X) {P : Set X}
    (hP : P.Finite) :
    ∃ Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X, oS.Preserves oX Φ ∧
      ∀ a : Fin g → S, Injective a → (∀ i, Φ (a i) ∈ P) →
        ∀ f f' : ℂ → SymmetricProductSpace S g,
          MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) f → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) f' →
          (∀ z : ℂ, z ≠ 0 → f z = f' z⁻¹) → f 0 = SymmetricProductSpace.mk a →
          ∀ z, f z = f 0 := by
  obtain ⟨Y, tY, cY, mY, oY, Ψ, hΨ⟩ := oS.exists_overEuclidean Complex.finrank_real_complex
  obtain ⟨e, he⟩ := Surface.exists_diffeomorph_of_isOfType oY oX
    (hS.of_homeomorph Ψ.toHomeomorph) hX
  obtain ⟨ψ, hψo, hψ⟩ := h.exists_diffeomorph_forall_eq_apply_zero
    (P := (Ψ.trans e) ⁻¹' P) (hP.preimage (Ψ.trans e).injective.injOn)
  exact ⟨ψ.trans (Ψ.trans e), (hψo oS).diffeomorph_trans (hΨ.diffeomorph_trans he),
    fun a ha haP => hψ a ha haP⟩

end FloerAnalysis.Diag.IsHyperellipticModel

end
