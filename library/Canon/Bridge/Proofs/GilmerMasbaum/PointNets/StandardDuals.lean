/-
The dual systems of all colourings from the standard pair.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointAssembly
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Duals
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.StandardKill
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Tangles

/-!
# The standard dual systems

For a connected surface with banded points whose reverse is the standard surface of genus `g`, the
standard tangles of the lower halves of the pictures with legs, and those of the upper halves with
meridians, give every colouring by even numbers its dual system indexed by the paths with legs,
the combinations over morphisms fixed by the idempotents of the rows killing turnbacks.

## Main results

* `WRT.PointStateSpace.exists_dual_standard`
-/

noncomputable section

open Set Function CategoryTheory
open Canon.PlanarMatching (petalSize bundleSize)
open scoped Manifold ContDiff

namespace WRT.PointStateSpace

open Canon Canon.BHMVPlanar
open Canon.Skein.GraphModel
open GilmerMasbaum (innerPiece outerPiece connectedSpace_innerPiece connectedSpace_outerPiece)

variable {S : BordismB.ExtendedSurface}

theorem exists_dual_standard [ConnectedSpace S.surface.carrier] {m : ℕ} [Fact (2 * m + 1).Prime]
    {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hm : 1 ≤ m) {g : ℕ}
    (e₀ : S.surface.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Canon.HandlebodyProfile.Surface g)
    (he₀ : Canon.IsOrientationPreserving S.surface.toOther.reverse.orientation
      (Canon.StandardCollar.orientation g) e₀)
    (P : BandedPoints S) (c : Fin P.count → ℕ) (hc : ∀ i, Even (c i) ∧ c i + 2 ≤ 2 * m) :
    ∃ (X : LegPath (2 * m - 1) m g c → PointStateSpace (2 * m + 1) A (P.recolour c))
      (Y : LegPath (2 * m - 1) m g c →
        PointStateSpace (2 * m + 1) A (P.recolour c) →ₗ[ℂ] ℂ)
      (u : LegPath (2 * m - 1) m g c → ℂ) (k : ℤ)
      (E' : {E' : BordismB.ExtendedSurface // IsEmpty E'.surface.carrier})
      (N : BordismB.ExtendedBordismB S E'.1) (J : LegPath (2 * m - 1) m g c → ℕ)
      (r : ∀ z, Fin (J z) → localizedRing A)
      (K : ∀ z, Fin (J z) → {K : Set N.toBordismB.carrier //
        (P.recolour c).IsTangle N.toBordismB.inCollar K}),
      ConnectedSpace N.toBordismB.carrier ∧
      (∀ z, X z ∈ Submodule.span (localizedRing A)
        {v | ∃ F : PointFilling (P.recolour c), ConnectedSpace F.2.1.toBordismB.carrier ∧
          mk (2 * m + 1) A F = v}) ∧
      (∀ z, u z ≠ 0 ∧ (u z)⁻¹ ∈ localizedRing A) ∧
      (∀ z z', Y z (X z') =
        if z = z' then eta (2 * m + 1) A * kappa (2 * m + 1) A ^ k * u z else 0) ∧
      ∀ F z, Y z (mk (2 * m + 1) A F) =
        ∑ j, (r z j : ℂ) * PointFilling.testValue (2 * m + 1) A ⟨E', N, K z j⟩ F := by
  classical
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨-, -, hu, -⟩ := qInt_chebyshevS_gramMatrix_ne_zero hm hA hδ
  have hδ0 : δ ≠ 0 := by
    have := hu 1 le_rfl (by omega)
    simpa using this
  choose G hG using fun j : Fin g => exists_petalBox_chart (four_le_netHeight g) (petalCentre j)
  have hτ : ∀ (jv : Fin g → Fin ((probePoly A m).natDegree + 1)) (j : Fin g),
      ∀ t ∈ probeLevels jv j, |t| < 3 / 4 :=
    fun jv j => (Skein.GraphModel.bandLevels_spec (jv j : ℕ)).2
  obtain ⟨ε, e, he, w, p₀, hp₀, k, hε, hpos, hw, hK⟩ :=
    exists_standardTangles (P.recolour c) e₀ he₀ hG (m - 1) probeLevels hτ
      (show 3 ≤ 2 * m + 1 by omega) hA
  have ha : ∀ z : LegPath (2 * m - 1) m g c, ∀ j, loopRow z j ≤ m - 1 := fun z j => by
    have := (z.1.1 j).isLt
    simp only [loopRow]
    omega
  choose hroom hbands hKt hL using fun z : LegPath (2 * m - 1) m g c => hK (loopRow z) (ha z)
  choose hLt hv using fun (z w : LegPath (2 * m - 1) m g c) D =>
    hL z D (loopRow w) (ha w)
  have : ConnectedSpace
      (innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀ w).toBordismB.carrier :=
    connectedSpace_innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) w hp₀
  obtain ⟨X, Y, u, k', J, r, K', h⟩ := exists_dual_of_tests hm hA hδ (P.recolour c)
    (fun i => (hc i).2) hG ⟨BordismB.ExtendedSurface.empty, inferInstance⟩
    (innerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) p₀ w) this k
    (fun z D => ⟨_, hKt z D⟩)
    (fun w' E jv => ⟨⟨BordismB.ExtendedSurface.empty, inferInstance⟩,
      outerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) hp₀ w,
      ⟨_, hLt w' w' E E jv⟩⟩)
    (fun _ _ _ => connectedSpace_outerPiece (GilmerMasbaum.isBoundaryCollar_rimCollar e he) hp₀ w)
    (fun z w' D E jv => by
      obtain ⟨M, -, hM⟩ := exists_meridianLink hG (probeLevels jv) (hτ jv)
      have hfam := (isPieceFamily_framedPiece D E).sum_link M fun p s u hu =>
        proj_framedPiece_notMem D E hG (hτ jv) hM p s (Ico_subset_Icc_self hu)
      obtain ⟨L, hL'⟩ := hfam.exists_framedLink 1
      have hsupp := (hL'.trans (IsPieceFamily.iUnion_sum_link M 1)).trans (congrArg _ hM)
      exact ⟨L, hsupp, hv z w' D E jv L hsupp⟩)
    (fun z r hr F hF => GilmerMasbaum.sum_testValue_lowerPart_eq_zero (N := 2 * m - 1)
      (show 3 ≤ 2 * m + 1 by omega) hA (hδ.trans (by ring)) hδ0 hε hpos hw (hbands z) (hKt z) hu
      (fun i => Nat.le_sub_of_add_le
        (by have := (hc i).2; simp only [BandedPoints.recolour]; omega))
      r hr F hF)
  exact ⟨X, Y, u, k', ⟨BordismB.ExtendedSurface.empty, inferInstance⟩, _, J, r, K', h⟩

end WRT.PointStateSpace

end
