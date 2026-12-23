/-
The idempotent-completed framed HOMFLY-PT skein category is ribbon: proof.
-/
import Canon.Homfly.SkeinCategory.Statements
import Canon.Lemmas.CategoryTheory.KaroubiRibbon
import Canon.Lemmas.Hecke.SkeinDescent
import Canon.Lemmas.Homfly.SkeinCategory.HeckeSurjective
import Canon.Lemmas.Homfly.SkeinCategory.Injective

/-!
# Proof that the Hecke category of Andersen–Ueno is a ribbon category

The twist of framed tangles is a ribbon structure and descends to the skein category and to its
idempotent completion.  The Hecke algebra maps onto the endomorphisms of upward points because
braids span them, and injectively by the evaluations in vector representations.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Homfly

/-- **The Hecke category is ribbon, with the Hecke algebras as endomorphisms.**

Route: the source takes Proposition 3.1 from Blanchet, notes that framed braids span and
states the identification with the Hecke algebra. The ribbon structure is
`Homfly.SkeinCategory.isRibbon_skeinTwist`, carried to the completion by
`CategoryTheory.Idempotents.Karoubi.isRibbon_natIsoId`; the spanning is
`Homfly.SkeinCategory.heckeEnd_surjective`; injectivity is
`Homfly.SkeinCategory.heckeEnd_injective`.
Departure: injectivity, which the source does not prove, is reduced to generic parameters, where
the vector functors of `sl(M)` for odd `M ≥ n` separate the algebra. -/
theorem isRibbon_skeinCategory_and_end_eq_hecke_proved (N : ℕ) (hN : 2 ≤ N) (v : ℂˣ) :
    let s : ℂˣ := v ^ N
    let z : ℂ := (s : ℂ) - (↑s⁻¹ : ℂ)
    letI : Invertible (1 : ℂ) := invertibleOne
    let δ : ℂ := ∑ i ∈ Finset.range N, ((s ^ ((N : ℤ) - 1 - 2 * i) : ℂˣ) : ℂ)
    TensorCat.IsRibbon (TensorCat.karoubiTwist (SkeinCategory.twist v⁻¹ (s ^ N)⁻¹ z δ)) ∧
      ∀ n : ℕ,
        ∃ φ : HeckeAlgebraB ℂ z 1 n ≃ₐ[ℂ]
            End (BraidRep.tensorPow (SkeinCategory.obj v⁻¹ (s ^ N)⁻¹ z δ [false]) n),
          ∀ i : Fin (n - 1), φ (HeckeAlgebraB.braidHom z 1 n (Braid.BraidGroup.σ i)) =
            (v : ℂ) • (BraidRep.rep (SkeinCategory.obj v⁻¹ (s ^ N)⁻¹ z δ [false]) n
              (Braid.BraidGroup.σ i)).hom := by
  intro s z δ
  refine ⟨Idempotents.Karoubi.isRibbon_natIsoId
    (SkeinCategory.isRibbon_skeinTwist v⁻¹ (s ^ N)⁻¹ z δ), fun n => ?_⟩
  have hinj : Function.Injective (heckeEnd v⁻¹ z (SkeinCategory.obj v⁻¹ (s ^ N)⁻¹ z δ [false])
      (SkeinCategory.crossing_point v⁻¹ (s ^ N)⁻¹ z δ) n) :=
    SkeinCategory.heckeEnd_injective (show N ≠ 0 by omega) v rfl rfl n
  refine ⟨AlgEquiv.ofBijective _ ⟨hinj, SkeinCategory.heckeEnd_surjective _ _ _ _ n⟩, fun i => ?_⟩
  refine (congrArg _ (@HeckeAlgebraB.braidHom_σ ℂ _ z 1 invertibleOne n i)).trans ?_
  refine (heckeEnd_T v⁻¹ z _ _ n i).trans ?_
  rw [inv_inv]

end Homfly

end
