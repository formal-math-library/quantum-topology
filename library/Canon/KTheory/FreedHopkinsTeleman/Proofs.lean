/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.FreedHopkinsTeleman.Statements
import Canon.Lemmas.FurtherTheory.CompactFormDifferential
import Canon.Lemmas.LowDimensionalTopology.FHT.Conclusion
import Canon.Lemmas.KTheory.FHT.FactorDecomposition
import Canon.Lemmas.KTheory.FHT.PushforwardFromOne
import Canon.Lemmas.KTheory.FHT.TripleProducts
import Canon.Lemmas.KTheory.FHT.TubeProductIff
import Canon.Lemmas.KTheory.Spinors.SpinOrientation
import Canon.Lemmas.KTheory.Transgression.TransgressedTwisting

/-!
# The theorem of Freed, Hopkins and Teleman: proof

## Main results

* `KTheory.ConjugationTwisting.exists_ringEquiv_twistedKDegree_proved`: the theorem.
-/

noncomputable section

open Supplements Module LieAlgebra.IsKilling QuantumGroup FurtherNotions.PontryaginProduct
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

/-- **The theorem of Freed, Hopkins and Teleman.**

Route: the published proof computes the group by a Mayer-Vietoris argument and an equivariant Thom
isomorphism, and gives the isomorphism by families of Dirac operators. Here it is given by the
push-forwards from the identity, and the group is filtered by the faces of the alcove
(`LieStrata.IsFactorFrame.exists_thetaData`), so that it is the cokernel of the complex of
invariants of the affine Weyl groups. That the Verlinde ring is this cokernel, on which the classes
of representations have their characters as values, is
`Verlinde.AlcoveComplex.exists_addEquiv_productRing`. Weyl's formula gives the values of the
push-forwards on the maximal torus (`LowDimensionalTopology.FHT.exists_restrictClass_pushforwardFromOne`);
restriction to the torus is injective, and products of push-forwards are those of representations
(`KTheory.ConjugationTwisting.exists_ringEquiv_of_alcoveData`). Spinors and twistings of each level
are constructed (`KTheory.Spinors.nonempty_spinOrientation`,
`KTheory.ConjugationTwisting.exists_twisting_multiplication`); the level from which a twisting is
transgressed is read on the maximal torus (`Supplements.isTransgressedTwisting_iff_hasLevel`). A
highest weight is read on the differential (`FurtherTheory.highest_of_differential`). -/
theorem exists_ringEquiv_twistedKDegree_proved {n : Type} [Fintype n] [DecidableEq n]
    (G : Subgroup (Matrix.unitaryGroup n ℂ)) [CompactSpace G] (L : Type) [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L]
    (φ : L →ₗ[ℂ] Matrix n n ℂ) (hG : IsSimplyConnectedCompactForm
      (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ) :
    (∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (_ : LieModule.IsTriangularizable ℂ H L) (b : (rootSystem H).Base) (r : ℕ) (N : Fin r → ℕ)
      (C : ∀ j, CartanDatum (Fin (N j))) (e : (Σ j, Fin (N j)) ≃ ↥b.support),
      IsFactorDecomposition H b C e ∧ ∀ x, (2 * Real.pi * Complex.I : ℂ) •
        φ ((rootSystem H).coroot (e x : H.root) : H) ∈
          Gauge.lieAlgebra (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype)) ∧
    ∀ (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
      (b : (rootSystem H).Base) (r : ℕ) (N : Fin r → ℕ) (C : ∀ j, CartanDatum (Fin (N j)))
      (e : (Σ j, Fin (N j)) ≃ ↥b.support),
      IsFactorDecomposition H b C e →
      (∀ x, (2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H) ∈
        Gauge.lieAlgebra (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype)) →
    ∀ k : Fin r → ℕ,
      Nonempty (SpinOrientation G (finrank ℂ L)) ∧
      (∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (_ : Nontrivial K) (P : Type) (_ : TopologicalSpace P) (_ : MulAction G P)
        (τ : CompactOperatorBundle G (Conjugation G) K P),
        IsTransgressedTwisting φ H C e τ (fun j => (k j : ℤ) + (C j).dualCoxeterNumber) ∧
          Nonempty (MultiplicationIso τ)) ∧
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
        (P : Type) [TopologicalSpace P] [MulAction G P]
        (τ : CompactOperatorBundle G (Conjugation G) K P),
        IsTransgressedTwisting φ H C e τ (fun j => (k j : ℤ) + (C j).dualCoxeterNumber) →
      ∀ (μ : MultiplicationIso τ) (S : SpinOrientation G (finrank ℂ L)),
        (∀ u v : τ.TwistedKDegree (finrank ℂ L), ∃! w, IsPontryaginProduct τ μ S u v w) ∧
        ∃ Φ : Verlinde.productRing C k ≃+ τ.TwistedKDegree (finrank ℂ L),
          (∀ u v, IsPontryaginProduct τ μ S (Φ u) (Φ v) (Φ (u * v))) ∧
          ∀ (x : ∀ j, {x // x ∈ Verlinde.levelWeights (C j) (k j)}) (m : ℕ)
            (V : G →* Matrix (Fin m) (Fin m) ℂ)
            (V' : G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype →* Matrix (Fin m) (Fin m) ℂ)
            (lam : Dual ℂ H),
            (∀ j i, lam ((rootSystem H).coroot (e ⟨j, i⟩ : H.root)) = ((x j).1 i : ℂ)) →
            (∀ (g : G) (h : G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype),
              (h : Matrix n n ℂ) = ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) →
              V' h = V g) →
            Representation.IsIrreducible (Matrix.toLinAlgEquiv'.toMonoidHom.comp V') →
            ∀ ρ : L →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ,
            FurtherTheory.IsDifferentialRepresentation
              (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ V' ρ →
            IsHighestWeightModule H b (Matrix.toLin'.toLinearMap ∘ₗ ρ) lam →
            ∀ y, IsPushforwardFromOne μ S V y ↔ y = Φ (Verlinde.levelClass C k x) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨H, i₁, i₂, b, r, N, C, e, h⟩ := exists_isFactorDecomposition hG
    exact ⟨H, i₁, i₂, b, r, N, C, e, h.toIsFactorDecomposition, h.coroot_mem⟩
  intro H _ _ b r N C e hdec hco k
  have : SimplyConnectedSpace (matrixSubmonoid G) := hG.simplyConnectedSpace
  have := locallyPathConnectedSpace_group (G := G)
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  refine ⟨Spinors.nonempty_spinOrientation hG, ?_, fun K _ _ _ _ P _ _ τ hτ μ S => ?_⟩
  · obtain ⟨K, i₁, i₂, i₃, i₄, P, i₅, i₆, τ, hτ, hμ⟩ :=
      exists_twisting_multiplication ⟨hdec, hco⟩ hG k
    exact ⟨K, i₁, i₂, i₃, i₄, P, i₅, i₆, τ,
      (isTransgressedTwisting_iff_hasLevel hG hdec hco).2 hτ, hμ⟩
  replace hτ := (isTransgressedTwisting_iff_hasLevel hG hdec hco).1 hτ
  have hiff := fun u v w => isPontryaginProduct_iff (S := S) (a := u) (b := v) (y := w)
    μ.isAssociative (Spinors.finrank_adjointSubspace hG).symm
  obtain ⟨hprod, Φ, hΦ, hV⟩ :=
    LowDimensionalTopology.FHT.exists_ringEquiv_of_hasLevel ⟨hdec, hco⟩ hG hτ μ S
  refine ⟨fun u v => ?_, Φ, fun u v => (hiff _ _ _).2 (hΦ u v),
    fun x m V V' lam hlam hVV hirr ρ hρ hm y =>
      (isPushforwardFromOne_iff (fun _ hχ => monoidHom_circle_eq_one hχ) μ).trans
        (hV x m V V' lam hlam hVV (FurtherTheory.highest_of_differential hG hρ hirr hm) y)⟩
  obtain ⟨w, hw, huniq⟩ := hprod u v
  exact ⟨w, (hiff _ _ _).2 hw, fun w' hw' => huniq w' ((hiff _ _ _).1 hw')⟩

end KTheory.ConjugationTwisting

end
