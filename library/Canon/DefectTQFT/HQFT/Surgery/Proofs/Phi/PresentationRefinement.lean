/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Erase.Value
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.RefinementEmpty
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.ValueTraces
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Regroup.Retrack
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Regroup.Transport
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Sphere.BandImage
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Sphere.BandValue

/-!
# A refinement has a presentation with the value of a presentation of the filling

If presentations without link components of one closed connected filling have one value, then
for every refinement of a filling of empty boundary and every presentation of the filling there is
a presentation of the refinement with the same signature and the same value: the link becomes
bands in the sphere, where the refinement is erased.

## Main results

* `ShortProofs.SurgeryHQFT.exists_presentation_refinement`: the presentation of the refinement.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {D : k} {N : G → ℕ} {R : ∀ a, Fin (N a) → C}

/-- **Every refinement has a presentation of equal signature and value**, if presentations
without link components of a closed connected filling have one value. -/
theorem exists_presentation_refinement [PathConnectedSpace X] (hD : D ≠ 0)
    (hR : ∀ a i, S.grading.component a (R a i))
    (hind : ∀ P₁ : Filling S φ, IsEmpty P₁.surface.M → ConnectedSpace P₁.bare.W →
      ∀ Q₁ Q₂ : SurgeryPresentation P₁, Q₁.components = 0 → Q₂.components = 0 →
        Q₁.value D N R hR = Q₂.value D N R hR)
    {P : Filling S φ} (h : IsEmpty P.surface.M) (Q : SurgeryPresentation P) (ρ : Refinement P) :
    ∃ Qu : SurgeryPresentation ρ.toFilling,
      linkSignature Qu = linkSignature Q ∧ Qu.value D N R hR = Q.value D N R hR := by
  rcases Nat.eq_zero_or_pos (ρ.graph.coupons + Q.components) with h0 | hpos
  · obtain ⟨Qu, -, hs, hv⟩ :=
      exists_presentation_refinement_of_coupons_eq_zero ρ (by omega) Q
    exact ⟨Qu, hs, hv D N R hR⟩
  obtain ⟨γ, hγ⟩ := exists_tethers (x := x)
  let τ := bandTrack Q γ fun c => (Q.topAt (Q.componentSlot c)).1
  have htie : ∀ c, trackTie Q τ γ c = 1 := fun c => by
    rw [trackTie, trackShift_bandTrack Q γ hγ, inv_mul_cancel]
  obtain ⟨Qu, e, τu, Ξ, g, H, hΞ, hsig, hdeg, himage⟩ :=
    exists_bandImage Q ρ h hpos γ hγ τ
  let Qt := retiedPresentation Qu (trackTie Qu τu γ)
  have hband : ∀ c, trackDegree φ (bandMap Q) (bandArcTrack Q τ) (bandArc Q (.inr c)) =
      Q.linkDegree c := fun c => by
    rw [trackDegree_band Q τ γ hγ, htie, inv_one, one_mul, mul_one]
  have hbandu : ∀ c, trackDegree φ (bandMap Qu) (bandArcTrack Qu τu)
      (bandArc Qu (.inr c)) = Qt.linkDegree c := fun c => by
    rw [trackDegree_band Qu τu γ hγ]
    rfl
  refine ⟨Qt, hsig,
    value_eq_of_drawnTrace_eq Q Qt e (fun c => ?_) hR ?_⟩
  · exact (hbandu (e c)).symm.trans ((hdeg c).trans (hband c))
  intro B hB B' hB' he
  let Bu : Fin Qu.components → C := B'
  have hBu : ∀ c, S.grading.component
      (trackDegree φ (bandMap Qu) (bandArcTrack Qu τu) (bandArc Qu (.inr c))) (Bu c) := fun c => by
    rw [hbandu]
    exact hB' _
  have hBQ : ∀ c, S.grading.component
      (trackDegree φ (bandMap Q) (bandArcTrack Q τ) (bandArc Q (.inr c))) (B c) := fun c =>
    (hband c).symm ▸ hB c
  obtain ⟨A, T, hA, hT, Im, hone, hunit⟩ := himage B hBQ Bu hBu he
  obtain ⟨Qm, hQm, -, hvm⟩ :=
    exists_presentation_moved (bandFilling Qu τu γ hγ Bu hBu) (fun p => p.elim) H
      (bandPresentation Qu τu γ hγ Bu hBu)
  have : IsEmpty sphereBare.base₁.M := inferInstanceAs (IsEmpty Empty)
  obtain ⟨ρ', hΞ', hρ⟩ := @exists_refinement_of_image X _ x k _ G _ C _ _ _ _ S φ
    (retrackedFilling (bandFilling Q τ γ hγ B hBQ) A T hA hT) ‹_› Ξ hΞ _ g (fun p => p.elim) _
    Im hone hunit
  obtain ⟨Qc, hQc, -, hvc⟩ := @exists_presentation_carried X _ x k _ G _ C _ _ _ _ S φ
    (movedFilling (bandFilling Qu τu γ hγ Bu hBu) (fun p => p.elim) H) Ξ.symm hΞ' ‹_› _ _ Qm
  obtain ⟨Qr, hQr0, hQrv⟩ : ∃ Qr : SurgeryPresentation ρ'.toFilling, Qr.components = 0 ∧
      Qr.value D N R hR = (bandPresentation Qu τu γ hγ Bu hBu).value D N R hR := by
    rw [hρ]
    exact ⟨Qc, hQc.trans hQm, (hvc D N R hR).trans (hvm D N R hR)⟩
  obtain ⟨Qe, hQe0, hve⟩ := exists_presentation_of_refinement Qr hQr0
  obtain ⟨Q₀, hQ₀, -, hv₀⟩ := exists_presentation_retracked _ A T hA hT Qe
  have hkey := hind (bandFilling Q τ γ hγ B hBQ) (inferInstanceAs (IsEmpty Empty))
    (connectedSpace_sphereCobordism PUnit.unit.{1}) Q₀ (bandPresentation Q τ γ hγ B hBQ)
    (hQ₀.trans hQe0) rfl
  rw [hv₀, hve, hQrv] at hkey
  have hone' : trackTie Q τ γ = fun _ => (1 : G) := funext htie
  have hB₁ : ∀ c, S.grading.component ((retiedPresentation Q fun _ => 1).linkDegree c) (B c) :=
    fun c => by
      show S.grading.component ((1 : G)⁻¹ * Q.linkDegree c * 1) (B c)
      rw [inv_one, one_mul, mul_one]
      exact hB c
  have key : ∀ t, t = (fun _ => (1 : G)) → ∀ hB₂,
      (retiedPresentation Q t).drawnTrace P.colouring.colour_mem (B := B) hB₂ P.colouring.hom =
        Q.drawnTrace P.colouring.colour_mem hB P.colouring.hom := by
    rintro _ rfl hB₂
    exact drawnTrace_retiedPresentation_one Q _ hB hB₂ _
  rw [value_bandPresentation Qu τu γ hγ Bu hBu D N R hR hB',
    value_bandPresentation Q τ γ hγ B hBQ D N R hR (fun c => by
      show S.grading.component ((trackTie Q τ γ c)⁻¹ * Q.linkDegree c * trackTie Q τ γ c) (B c)
      exact (congrArg (fun t => S.grading.component (t⁻¹ * Q.linkDegree c * t) (B c)) (htie c)).mpr
        (hB₁ c)),
    key _ hone'] at hkey
  exact mul_left_cancel₀ (inv_ne_zero hD) hkey

end ShortProofs.SurgeryHQFT
