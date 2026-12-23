/-
The exterior of a tame tube about a smooth knot of the 3-sphere.
-/
import Canon.Other.Proofs.Lemmas.Knot.Tube.TameUniqueness
import Canon.Other.Proofs.Lemmas.Knot.Tube.Uniqueness
import Canon.Other.Proofs.Lemmas.Knot.Tube.Narrowed
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.SmoothTube

/-!
# Tame tubes about smooth knots

A tube that is only continuous, about the core of a smooth tube of the 3-sphere, has the exterior
of that smooth tube up to homeomorphism.

## Main results

* `Canon.IsTube.nonempty_homeomorph_knotExterior_of_isSmoothTube`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

/-- The exterior of a smooth tube of the 3-sphere is that of an oriented Seifert-framed tube
about the same core. -/
private theorem exists_seifertFramedTube_exterior {σ : SolidTorus → SphereThree}
    (hσ : IsSmoothTube σ) :
    ∃ T, IsSeifertFramedTube (ManifoldOrientation.sphere 3) (tubeCore σ) T ∧
      Nonempty (knotExterior σ ≃ₜ knotExterior (closedUnitTube T)) := by
  obtain ⟨f, hf, hfs, hfd, hfσ⟩ := id hσ
  obtain ⟨T, hT⟩ := exists_isSeifertFramedTube (o := ManifoldOrientation.sphere 3)
    (K := tubeCore σ) isIntegralHomologySphere_sphereThree hf hfs hfd
    (congrArg range (funext fun z => (hfσ (SolidTorus.core z)).symm))
  have hTs : IsSmoothTube (closedUnitTube T) :=
    ⟨T, hT.1.isOpenEmbedding, hT.1.isLocalDiffeomorph.contMDiff,
      fun p => ((hT.1.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)).injective,
      fun _ => rfl⟩
  exact ⟨T, hT, nonempty_homeomorph_knotExterior_of_smooth hσ hTs hT.isSeifertFramed_restrict.2⟩

/-- A tube about the core of a smooth tube of the 3-sphere, with no smoothness asked of it, has
an exterior homeomorphic to that of the smooth tube. -/
theorem IsTube.nonempty_homeomorph_knotExterior_of_isSmoothTube {τ σ : SolidTorus → SphereThree}
    (hτ : IsTube τ) (hσ : IsSmoothTube σ) (hK : tubeCore τ = tubeCore σ) :
    Nonempty (knotExterior τ ≃ₜ knotExterior σ) := by
  obtain ⟨f, hf, hfτ⟩ := id hτ
  obtain ⟨Φ, hΦi, r, ⟨hr0, hr1⟩, hsm⟩ :=
    IsTube.exists_isSmoothTube Smoothing.handleStraightens hf
  obtain ⟨H, hHo, -⟩ := exists_homeomorph_narrow hf hr0 hr1.le
  set ρ : SolidTorus → SphereThree :=
    fun p => Φ (f (squeezeTube r (squeezeTube 1 (p.1, p.2)))) with hρd
  -- the motion carries the open tube onto the open smooth tube
  have himage : H.trans Φ '' (τ '' SolidTorus.openPart) = ρ '' SolidTorus.openPart := by
    rw [show τ = fun p : SolidTorus => f (p.1, p.2) from funext hfτ,
      show ⇑(H.trans Φ) = Φ ∘ H from rfl, image_comp, hHo, ← image_comp]
    rfl
  let eτ : knotExterior τ ≃ₜ knotExterior ρ := (H.trans Φ).subtype fun x => by
    simp only [tubeExterior, iUnion_const, mem_compl_iff, ← himage,
      (H.trans Φ).injective.mem_set_image]
  have hcore : tubeCore ρ = Φ '' tubeCore τ := by
    rw [tubeCore, tubeCore, ← range_comp]
    refine congrArg range (funext fun z => ?_)
    simp [hρd, hfτ, SolidTorus.core]
  obtain ⟨T, hT, ⟨eσ⟩⟩ := exists_seifertFramedTube_exterior hσ
  obtain ⟨T', hT', ⟨eρ⟩⟩ := exists_seifertFramedTube_exterior (σ := ρ) hsm
  have hTt : IsTube (closedUnitTube T) := ⟨T, hT.1.isOpenEmbedding, fun _ => rfl⟩
  have hTt' : IsTube (closedUnitTube T') := ⟨T', hT'.1.isOpenEmbedding, fun _ => rfl⟩
  obtain ⟨eΦ, -⟩ := hTt.exists_exteriorHomeomorph Φ
  obtain ⟨e, -⟩ := exists_homeomorph_knotExterior_eq (hTt.homeomorph_comp Φ) hTt'
    (hT.1.isOrientationPreservingTube_restrict.homeomorph_comp
      hΦi.isOrientationPreservingEmbedding)
    hT'.1.isOrientationPreservingTube_restrict
    (hT.isSeifertFramed_restrict.1.homeomorph_comp Φ) hT'.isSeifertFramed_restrict.1
    ((hT'.isSeifertFramed_restrict.2.trans (hcore.trans (congrArg (Φ '' ·)
      (hK.trans hT.isSeifertFramed_restrict.2.symm)))).trans
      (tubeCore_homeomorph_comp _ Φ).symm)
  exact ⟨eτ.trans (eρ.trans (e.symm.trans (eΦ.symm.trans eσ.symm)))⟩

end Canon

end
