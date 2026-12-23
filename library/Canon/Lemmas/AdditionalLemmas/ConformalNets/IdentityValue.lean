/-
The `1 ⊠ 1` isomorphism for an identity defect.
-/
import Canon.Lemmas.AdditionalLemmas.ConformalNets.QuasiIdentityNatural
import Canon.Lemmas.AdditionalLemmas.ConformalNets.VacuumFusionSign
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeForms

/-!
# The `1 ⊠ 1` isomorphism for an identity defect

If one of two composable defects is an identity, the `1 ⊠ 1` isomorphism is the unit isomorphism of
Connes fusion: followed by the closing of the gap between the two defect points it sends `U ⊠ η` to
`m η m*`, where `U` reads the vacuum sector of the identity defect as the standard space over which
the sectors are fused, and the unitary `m` of the net moves the seam.

## Main results

* `AdditionalLemmas.ConformalNets.hom_identity_left`: if the first defect is an identity.
* `AdditionalLemmas.ConformalNets.hom_identity_right`: if the second one is.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra
open FieldTheoryResults FieldTheoryResults.ConformalNets FurtherTheory.ConformalNets
open Supplements Supplements.ConformalNets
open BiInterval (standard isUpper_standard)

noncomputable section

namespace AdditionalLemmas.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {O : FieldTheoryResults.ConformalNets.Operations} {Φ : ℝ → ℝ} {A B : FiniteNet} {D : Defect A B}

/-- **If the first defect is an identity, the `1 ⊠ 1` isomorphism is the unit isomorphism of Connes
fusion**: followed by the closing of the gap it sends `U ⊠ η` to `m η m*`. -/
theorem hom_identity_left (Ω : VacuumFusion O) {q} (h : IsLeftQuasiIdentity O Φ (O.vacuum D) q) :
    ∃ (σ : _) (c : _ →L[ℂ] _)
      (U : (O.middle A).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity A)).sector.space) (K : Interval)
      (j : BiInterval.WhiteEmb K standard) (m : (A.net.alg K).Elements),
      (IsLeftCollapseIso O Φ D σ ∧ IsVacuumMap (X := (O.vacuum _).sector.toBimodule)
        (X' := (O.vacuum D).sector.toBimodule) σ (O.vacuumIso _) (O.vacuumIso D) c) ∧
      (IsTurnedVacuum O U ∧ ∀ y w, U (((O.middle A).right y).unop w) =
        ((O.vacuum (Defect.identity A)).sector.firstBimodule.right y).unop (U w)) ∧
      m ∈ unitary (A.net.alg K).Elements ∧
        ∀ (ξ : (O.middle A).boundedVectors (O.vacuum (Defect.identity A)).sector.firstBimodule) η,
          (∀ w, ξ.1 w = U w) →
            c ((Ω.hom (Defect.identity A) D).toCLM (vacuumProduct O (Defect.identity A) D ξ η)) =
              (O.vacuum D).sector.upper _ isUpper_standard (D.net.white j m)
                (((O.vacuum D).sector.toBimodule.right (D.net.white j (star m))).unop η) := by
  obtain ⟨σ, c, hσ, hc, I, hI, hq⟩ := exists_left_natural h Ω
  obtain ⟨-, -, U, K, j, m, hU, hm, hξ⟩ := h
  have e : (q : _ →L[ℂ] (O.vacuum D).sector.space) =
      c ∘L (Ω.hom (Defect.identity A) D).toCLM :=
    hq (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
      (isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl) (isPairMap_id _))
  exact ⟨σ, c, U, K, j, m, ⟨hσ, hc⟩, hU, hm, fun ξ η h =>
    (DFunLike.congr_fun e _).symm.trans (hξ ξ η h)⟩

/-- **If the second defect is an identity, the `1 ⊠ 1` isomorphism is the unit isomorphism of Connes
fusion**: followed by the closing of the gap it sends `ξ ⊠ U w` to `m (ξ w) m*`. -/
theorem hom_identity_right (Ω : VacuumFusion O) {q} (h : IsRightQuasiIdentity O Φ (O.vacuum D) q) :
    ∃ (σ : _) (c : _ →L[ℂ] _)
      (U : (O.middle B).space ≃ₗᵢ[ℂ] (O.vacuum (Defect.identity B)).sector.space) (K : Interval)
      (j : BiInterval.BlackEmb K standard) (m : (B.net.alg K).Elements),
      (IsRightCollapseIso O Φ D σ ∧ IsVacuumMap (X := (O.vacuum _).sector.toBimodule)
        (X' := (O.vacuum D).sector.toBimodule) σ (O.vacuumIso _) (O.vacuumIso D) c) ∧
      (IsTurnedVacuum O U ∧ ∀ n w, U ((O.middle B).rep n w) =
        (O.vacuum (Defect.identity B)).sector.secondBimodule.left n (U w)) ∧
      m ∈ unitary (B.net.alg K).Elements ∧
        ∀ (ξ : (O.middle B).boundedVectors (O.vacuum D).sector.firstBimodule) w,
          c ((Ω.hom D (Defect.identity B)).toCLM (vacuumProduct O D (Defect.identity B) ξ (U w))) =
            (O.vacuum D).sector.upper _ isUpper_standard (D.net.black j m)
              (((O.vacuum D).sector.toBimodule.right (D.net.black j (star m))).unop (ξ.1 w)) := by
  obtain ⟨σ, c, hσ, hc, I, hI, hq⟩ := exists_right_natural h Ω
  obtain ⟨-, -, U, K, j, m, hU, hm, hξ⟩ := h
  have e : (q : _ →L[ℂ] (O.vacuum D).sector.space) =
      c ∘L (Ω.hom D (Defect.identity B)).toCLM :=
    hq (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
      (isFusedMap_of_isPairMap (commutesFirst_id _) (fun _ => rfl) (isPairMap_id _))
  exact ⟨σ, c, U, K, j, m, ⟨hσ, hc⟩, hU, hm, fun ξ w =>
    (DFunLike.congr_fun e _).symm.trans (hξ ξ w)⟩

end AdditionalLemmas.ConformalNets

end
