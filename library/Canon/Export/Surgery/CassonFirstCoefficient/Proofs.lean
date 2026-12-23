/-
Proof that the first coefficient of the Ohtsuki series is six times the Casson invariant.
-/
import Canon.Bridge.Proofs.Export.Surgery.CassonCoefficient
import Canon.Casson.Proofs.Existence
import Canon.Export.Surgery.CassonFirstCoefficient.Statements
import Canon.WRT.Unified.Proofs.OhtsukiSeries

/-!
# The unified invariant and the Casson invariant: proof
-/

open scoped Manifold ContDiff

namespace Export

/-- **Murakami, Ohtsuki**, proved.

Route: there is exactly one Casson invariant (`Casson.existsUnique_invariant_proved`).
Habiro's formula has a value (`WRT.exists_isUnifiedSurgeryValue`), every value gives the
invariants of Witten, Reshetikhin and Turaev at the roots of unity
(`WRT.IsUnifiedSurgeryValue.isValue_iff`), and its expansion is the Ohtsuki series, which exists
(`WRT.map_eq_map_taylor_of_isOhtsukiSeries_proved`).  The value is the unified invariant of the
copy of the sphere in the other development (`Export.isUnifiedWRTInvariant_toOther`) and a Casson
invariant is the one there (`Casson.IsCassonInvariant.eq_toOurs`), whose surgery formula gives
the coefficient (`Canon.IsCassonInvariant.coeff_one_taylorOne`, combined in
`Export.coeff_one_taylor_eq_six_mul`). -/
theorem cassonInvariant_eq_firstCoefficient_proved :
    ∃ lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
        Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ,
      (Casson.IsCassonInvariant lam ∧ ∀ lam', Casson.IsCassonInvariant lam' → lam' = lam) ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
        (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M),
      (∃ J : HabiroRingB, WRT.IsUnifiedSurgeryValue M o J) ∧
        ∀ J : HabiroRingB, WRT.IsUnifiedSurgeryValue M o J →
          (∀ (ζ : ℂ) (hζ : IsOfFinOrder ζ) (A : ℂˣ), (A : ℂ) ^ 4 = ζ →
            IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ) →
              ∀ t : ℂ, WRT.IsValue (orderOf ζ) A M o t ↔ t = HabiroRingB.eval ζ hζ J) ∧
          WRT.IsOhtsukiSeries M o (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J) ∧
          PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J) =
            6 * lam M o hM := by
  obtain ⟨lam, hlam, huniq⟩ := Casson.existsUnique_invariant_proved
  refine ⟨lam, ⟨hlam, huniq⟩, fun M _ _ _ _ o hM => ?_⟩
  obtain ⟨hJ, ⟨x, hx⟩, heq⟩ := WRT.map_eq_map_taylor_of_isOhtsukiSeries_proved M o hM
  refine ⟨hJ, fun J hJ => ⟨fun ζ hζ A hA hprim t => hJ.isValue_iff ζ hζ A hA hprim t, ?_,
    coeff_one_taylor_eq_six_mul hlam hM hJ⟩⟩
  rwa [← PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective (heq J x hJ hx)]

end Export
