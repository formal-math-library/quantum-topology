/-
Classes of traces of surgeries on arbitrary framed tubes in the sphere which give the sphere.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.LinkClass
import Canon.Other.Proofs.Lemmas.Manifold.IsotopyDifferential

/-!
# Traces of surgeries on tubes in the sphere

Framed tubes in the sphere are moved off the pole by an isotopy; so the class of the trace of any
surgery on tubes in the sphere with result the sphere lies in every group which contains the twist
classes and the classes of the traces of the unit circle.

## Main results

* `BordismPresentation.Signature.exists_isIsotopicToIdIn_tubes_northPole`.
* `BordismPresentation.Signature.delta_traceFilling_map_mem_of_le`.
-/

open scoped Manifold ContDiff
open Set Function Canon Canon.CircleSurgery
open Canon.Link.IsOpenTubeFamily (sphereTube)

noncomputable section

namespace BordismPresentation.Signature

open Filling

/-- Framed tubes do not fill the sphere, so an isotopy moves them off the pole. -/
theorem exists_isIsotopicToIdIn_tubes_northPole {o : ManifoldOrientation (𝓡 3) SphereThree}
    {ι : Type*} {τ : ι → Circle × ℂ → SphereThree} (h : IsFramedLinkTubes o τ) :
    ∃ f, IsIsotopicToIdIn (𝓡 3) univ f ∧ SphereThree.northPole ∉ f '' ⋃ i, range (τ i) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace SphereThree := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have hu : (⋃ i, range (τ i)) ≠ univ := fun hu => by
    have hopen : ∀ i, IsOpen (range (τ i)) := fun i => (h.tube i).isOpenEmbedding.isOpen_range
    obtain ⟨q⟩ : Nonempty SphereThree := ⟨SphereThree.northPole⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hu.symm ▸ mem_univ q)
    have hc : IsClosed (range (τ i)) := by
      rw [← isOpen_compl_iff, show (range (τ i))ᶜ = ⋃ j : {j // j ≠ i}, range (τ j) from ?_]
      · exact isOpen_iUnion fun j => hopen j
      ext p
      simp only [mem_compl_iff, mem_iUnion]
      refine ⟨fun hp => ?_, fun ⟨j, hj⟩ hp => disjoint_left.1 (h.disjoint j.2) hj hp⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hu.symm ▸ mem_univ p)
      exact ⟨⟨j, fun e => hp (e ▸ hj)⟩, hj⟩
    have hr : range (τ i) = univ := IsClopen.eq_univ ⟨hc, hopen i⟩ ⟨q, hi⟩
    have hk : IsCompact (univ : Set (Circle × ℂ)) :=
      (h.tube i).isOpenEmbedding.isInducing.isCompact_iff.2
        (by rw [image_univ, hr]; exact isCompact_univ)
    have hC : IsCompact (univ : Set ℂ) := by
      simpa [image_univ] using hk.image continuous_snd
    exact noncompact_univ ℂ hC
  obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem _).1 hu
  obtain ⟨f, hf, e⟩ := exists_isIsotopicToIdIn_apply_eq (n := 3) isOpen_univ isPreconnected_univ
    (mem_univ q) (mem_univ SphereThree.northPole)
  exact ⟨f, hf, fun ⟨p, hp, hpe⟩ => hq (hf.bijective.1 (hpe.trans e.symm) ▸ hp)⟩

/-- An isotopy of the sphere to the identity ends in a map which preserves orientation. -/
theorem exists_diffeomorph_preserves_of_isIsotopicToIdIn {h : SphereThree → SphereThree}
    (hh : IsIsotopicToIdIn (𝓡 3) univ h) :
    ∃ D : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree, ⇑D = h ∧
      IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) D := by
  obtain ⟨Φ, h₁, -, h0, h1, -⟩ := hh
  exact ⟨Φ 1, h1, fun y => Manifold.preservesOrientation_slice (I := 𝓡 3)
    (ManifoldOrientation.sphere 3) (G := fun p : ℝ × SphereThree => Φ p.1 p.2) (S := univ)
    isOpen_univ h₁.contMDiffOn (fun z _ => h0 z)
    (fun s z _ => (((Φ s).isLocalDiffeomorph z).mfderivToContinuousLinearEquiv
      (by simp)).bijective) 1 (mem_univ y)⟩

/-- **Classes of traces with result the sphere**: they lie in every group with the twist classes
and the classes of the traces of the unit circle. -/
theorem delta_traceFilling_map_mem_of_le {S : AddSubgroup (BordismB.BordismGroup 4)}
    (hS : twistClasses ≤ S)
    (hU : ∀ (b : Bool) (C : Fin (Link.unlink 1).numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (σ : Fin (Link.unlink 1).numComponents → Circle × ℂ → SphereThree)
      (p : SphereThree → SphereThree)
      (g : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
          (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation (sphereTube C)
        σ p),
      (Link.unlink 1).HasTubeFramings C (fun _ => twistFraming b) →
        (traceFilling g).delta ball ∈ S)
    {N : BordismB.ClosedOrientedManifold 3} [Nonempty N.carrier] {ι : Type}
    {τ : ι → Circle × ℂ → (BordismB.ClosedOrientedManifold.sphere 3).carrier}
        {σ : ι → Circle × ℂ → N.carrier}
    {ψ : (BordismB.ClosedOrientedManifold.sphere 3).carrier → N.carrier}
    (g : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
        N.toOther.orientation τ σ ψ)
    (e : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (BordismB.ClosedOrientedManifold.sphere 3).carrier)
    (he : N.orientation.Preserves (BordismB.ClosedOrientedManifold.sphere 3).orientation e) :
    ((traceFilling g).map e he).delta ball ∈ S := by
  have : Finite ι := g.link.finite
  obtain ⟨n, ⟨k⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨h, hh, hN⟩ := exists_isIsotopicToIdIn_tubes_northPole
    (orientation_toOther_sphere ▸ g.link)
  obtain ⟨D, rfl, hD⟩ := exists_diffeomorph_preserves_of_isIsotopicToIdIn hh
  have hD' : (BordismB.ClosedOrientedManifold.sphere 3).orientation.Preserves
      (BordismB.ClosedOrientedManifold.sphere 3).orientation D :=
    (Manifold.Orientation.preserves_toOther_iff (Manifold.sphereOrientation 3)
      (Manifold.sphereOrientation 3) D).1 (by rw [Manifold.toOther_sphereOrientation]; exact hD)
  have g₁ := (orientation_toOther_sphere ▸ g.reindex k.symm).comp_diffeomorph D hD
  obtain ⟨L, hn, T, hT, -, htube⟩ := g₁.exists_spatialFramedLink_tubes fun i q hq =>
    hN ⟨_, mem_iUnion.2 ⟨_, q, rfl⟩, hq⟩
  subst hn
  have htube' : sphereTube T = fun i => D ∘ τ (k.symm i) := funext fun i => htube i
  have g₂ : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
      N.toOther.orientation (sphereTube T)
      (σ ∘ k.symm) (ψ ∘ D.symm) := by
    rw [orientation_toOther_sphere, htube']
    exact g₁
  obtain ⟨F⟩ := nonempty_iso_handleCobordism ball g g₂ D hD' (Diffeomorph.refl (𝓡 3) _ ∞)
    (Manifold.Orientation.Preserves.id _) k (fun _ => false) (fun _ => false) (fun i q => by
      rw [htube']
      simp [circleFlip, Link.discFlip]
      rfl) fun p _ => congrArg ψ (D.symm_apply_apply p).symm
  have h₁ : IsNear S (traceFilling g₂) (traceFilling g) :=
    ((isNear_extend_map_ball hS _ D hD').trans (.of_iso S F)).trans (IsNear.of_map S _ _ _).symm
  have h₂ := delta_traceFilling_map_mem_of_hasTubeFramings hS hU hT g₂ e he
  refine (h₁.symm.trans (IsNear.of_map S (traceFilling g₂) e he) |>.trans
    (.of_delta_mem h₂)).delta_map_mem ball (fun φ hφ => ?_) e he
  rw [delta_symm]
  exact S.neg_mem (hS (delta_map_mem_twistClasses φ hφ))

end BordismPresentation.Signature

end
