/-
The virtual Haken theorem for closed hyperbolic 3-manifolds.
-/
import Canon.Bridge.Proofs.Hyperbolic.VirtualHaken
import Canon.Hyperbolic.VirtualProperties.Proofs.Large
import Canon.Hyperbolic.VirtualProperties.Statements

/-!
# The virtual Haken theorem for closed hyperbolic 3-manifolds

Largeness gives a finite covering with positive first Betti number, hence a Haken one.

## Main results

* `Hyperbolic.exists_finite_covering_isHaken_proved`
-/

open scoped Manifold ContDiff

namespace Hyperbolic

/-- A finite smooth covering is Haken.

Route: the source deduces this from its Virtually Compact Special Theorem, here
`Hyperbolic.exists_isSpecial_mulEquiv_fundamentalGroup_proved`, and from the papers of Haglund and
of Haglund and Wise, here the virtual retractions of special groups onto quasiconvex subgroups
(`CubeComplex.IsSpecial.exists_injective_toRightAngledArtinGroup_and_isVirtualRetract_proved`), by
which the group is large (`Hyperbolic.isLarge_fundamentalGroup_proved`). So a finite orientable
covering has positive first Betti number; it is irreducible, and the class gives a two-sided
incompressible surface of positive genus
(`Hyperbolic.CompleteStructure.exists_finite_covering_isHaken_of_isLarge`). Departure: the Tameness
Theorem and Agol's criterion for virtual fibring, which the source cites for all parts of its
corollary together, are not used here. -/
theorem exists_finite_covering_isHaken_proved (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (hM : Nonempty (CompleteStructure M)) :
    ∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanHalfSpace 3) M')
      (_ : IsManifold (𝓡∂ 3) ∞ M') (p : M' → M),
      ConnectedSpace M' ∧ IsCoveringMap p ∧ Function.Surjective p ∧
        (∀ x, (p ⁻¹' {x}).Finite) ∧ IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ p ∧
        Manifold3.IsHaken M' ∧
        ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
          (_ : IsManifold (𝓡 2) ∞ F) (g : ℕ) (f : F → M'),
          Surface.IsOfType F g 0 0 ∧ 1 ≤ g ∧
            Manifold.IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ f ∧
            Manifold3.IsPi1Injective (Set.range f) := by
  obtain ⟨S⟩ := hM
  obtain ⟨x⟩ : Nonempty M := ConnectedSpace.toNonempty
  exact S.exists_finite_covering_isHaken_of_isLarge x (isLarge_fundamentalGroup_proved M ⟨S⟩ x)

end Hyperbolic
