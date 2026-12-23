/-
The Chebyshev–Frobenius map of a closed surface is an isomorphism onto the centre: proof.
-/
import Canon.Export.Skein.ChebyshevFrobeniusCentre.Statements
import Canon.Bridge.Proofs.Export.Skein.ClosedSurfaceType
import Canon.Lemmas.Export.Skein.ClosedSurfaceCentre
import Canon.Lemmas.Skein.ChebyshevFrobenius.Existence

/-!
# The Chebyshev–Frobenius map of a closed surface: proof

The existence of the map, its injectivity, its image and the resulting isomorphism onto the
centre.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

attribute [local instance 2000] ContMDiffAdd.toIsManifold

/-- Route: Bonahon–Wong's threading map, in the library's form
`Skein.KCF.exists_algHom_isChebyshevFrobenius`, and Frohman–Kania-Bartoszyńska–Lê's theorem on
the centre, in the forms `Skein.SkeinAlgebra.injective_and_center_le_range_of_isOfType` and
`Skein.SkeinAlgebra.center_eq_adjoin_of_isOfType_closed`, a closed surface having no peripheral
loop, joined in `Export.injective_and_range_eq_center_of_isOfType`.  The
classification of closed surfaces is used in `Export.exists_isOfType_of_compactSpace`. -/
theorem chebyshevFrobenius_injective_and_range_eq_center_proved {S : Type*} [TopologicalSpace S]
    [T2Space S] [CompactSpace S] [ConnectedSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S) (ζ : ℂˣ) (hζ : IsOfFinOrder ζ)
    (h4 : ¬ 4 ∣ orderOf ζ) (N : ℕ) (ε : ℂˣ) (hN : orderOf (ζ ^ 4) = N) (hε : ε = ζ ^ (N ^ 2)) :
    (∃ Ch : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ ε →ₐ[ℂ]
        Skein.SkeinModule (Skein.thickenedOrientation o) ℂ ζ,
      Skein.IsChebyshevFrobenius N Ch.toLinearMap) ∧
    ∀ Ch : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ ε →ₐ[ℂ]
        Skein.SkeinModule (Skein.thickenedOrientation o) ℂ ζ,
      Skein.IsChebyshevFrobenius N Ch.toLinearMap →
        Function.Injective Ch ∧
          Ch.range = Subalgebra.center ℂ (Skein.SkeinModule (Skein.thickenedOrientation o) ℂ ζ) ∧
          ∃ e : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ ε ≃ₐ[ℂ]
              Subalgebra.center ℂ (Skein.SkeinModule (Skein.thickenedOrientation o) ℂ ζ),
            ∀ x, (e x : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ ζ) = Ch x := by
  obtain ⟨g, hg⟩ := exists_isOfType_of_compactSpace o
  refine ⟨?_, fun Ch hCh => ?_⟩
  · subst hN hε
    refine Skein.KCF.exists_algHom_isChebyshevFrobenius finrank_euclideanSpace_fin o ζ
      (orderOf_pos_iff.mpr hζ.pow) ?_
    rw [← Units.val_pow_eq_pow_val, IsPrimitiveRoot.coe_units_iff]
    exact IsPrimitiveRoot.orderOf _
  · obtain ⟨hi, hr⟩ := injective_and_range_eq_center_of_isOfType o hg h4 hN.symm hε Ch hCh
    exact ⟨hi, hr, (AlgEquiv.ofInjective Ch hi).trans (Subalgebra.equivOfEq _ _ hr), fun _ => rfl⟩

end Export
