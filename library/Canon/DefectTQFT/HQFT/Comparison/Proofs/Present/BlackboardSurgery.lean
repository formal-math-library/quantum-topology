/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Braid.ClosureSurgeryExists
import Canon.Bridge.Proofs.Surgery.Presentation
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Tube
import Canon.Lemmas.Kirby.SurgeryIsotopy
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Ambient

/-!
# Closed manifolds are surgery on closed braids

A closed connected oriented 3-manifold is the image of the sphere under a surgery map along a
closed braid with the blackboard framing.  A motion of space carries the link and the surgery map
along.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_closedBraid_isSurgeryMap`: the surgery map.
* `FieldTheoryResults.SurgeryHQFT.exists_isSurgeryMap_moved`: a surgery map along a moved link.
-/

open Function Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- **A closed connected oriented 3-manifold is surgery on a closed braid** with the blackboard
framing. -/
theorem exists_closedBraid_isSurgeryMap {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (m : ℕ) (f : Fin m → Fin n)
      (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (T : Knot.Tube L.toSphere)
      (σ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      Braid.IsClosedBraidFrom w f L ∧
      (∀ c, (T.corePair c).sphereLinkingNumber 0 1 = ReshetikhinTuraev.linkingMatrix w
        (ReshetikhinTuraev.Component.mk w (f c)) (ReshetikhinTuraev.Component.mk w (f c))) ∧
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o σ := by
  obtain ⟨n, w, m, L₀, e, ⟨f, L, hL, hiso, he, hfr⟩, hM⟩ := Braid.exists_isClosureSurgery o
  -- surgery along a tube with the blackboard framing
  obtain ⟨T, -, -, -, hT, hlk, -⟩ := DefectTQFT.SurgeryHQFT.OpenBook.exists_roundTube hL
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      orientation := Manifold.sphereOrientation 3 }
    T.toSphere hT (p := 0) (q := fun _ => 1) fun _ => isCoprime_one_right
  -- it is the given manifold
  have hNs : Kirby.IsSurgery ⟨L.toSphere, L₀.framing⟩ N.carrier N.orientation := by
    obtain ⟨h, g, h1, h2, h3⟩ :=
      Kirby.Trace.exists_homeomorph_boundary_twist_of_isOrientedDehnSurgery hN
    refine ⟨inferInstance, T.toSphere.twist 0, fun i => ?_, h, g, h1, h2, h3⟩
    rw [Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hT, hlk, hfr, he]
    exact add_zero _
  have : ConnectedSpace N.carrier := hNs.connectedSpace
  obtain ⟨g, hg⟩ := hNs.areOrientedHomeomorphic
    (hM.of_isotopicB ⟨Equiv.refl _, fun _ => false, hiso, fun _ => rfl⟩)
  obtain ⟨Φ, hΦ⟩ := Canon.exists_diffeomorph_of_homeomorph N.orientation.toOther o.toOther g hg
  obtain ⟨σ, hσ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hN
  exact ⟨n, w, m, f, L, T.toSphere, fun y => Φ (σ y), hL, hlk,
    hσ.comp_diffeomorph Φ ((Manifold.Orientation.preserves_toOther_iff _ _ Φ).1 hΦ)⟩

/-- **A surgery map along a moved link.**  An embedding of space with positive Jacobian carries the
link of a surgery map, with its framing, to that of another. -/
theorem exists_isSurgeryMap_moved {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) N} {m : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {T : Knot.Tube L.toSphere} {p q : Fin m → ℤ}
    {σ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N}
    (hσ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T p q o σ)
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : ContDiff ℝ ∞ F)
    (hi : Injective F) (hdet : ∀ x, 0 < (fderiv ℝ F x).det) :
    ∃ (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (T' : Knot.Tube L'.toSphere)
      (σ' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N), (∀ c t, L' c t = F (L c t)) ∧
      (∀ c, (T'.corePair c).sphereLinkingNumber 0 1 = (T.corePair c).sphereLinkingNumber 0 1) ∧
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T' p q o σ' := by
  obtain ⟨R, hR, hLR⟩ := L.isCompact_carrier.isBounded.exists_pos_norm_le
  obtain ⟨Ξ, hΞ, hΞF⟩ := FieldTheoryResults.Orbifold.exists_sphereDiffeomorph hF hi hdet hR
  have hΞL : ∀ c t, Ξ (L.toSphere c t) = Knot.stereoInv (F (L c t)) := fun c t =>
    hΞF _ (hLR _ (L.apply_mem_carrier c t))
  obtain ⟨L', hL', -⟩ := Knot.Link.exists_toSphere_eq (L.toSphere.mapDiffeo Ξ) fun c t h =>
    Knot.stereoInv_ne_spherePole _ ((hΞL c t).symm.trans h)
  obtain ⟨T', hT'⟩ : ∃ T' : Knot.Tube L'.toSphere, ∀ c x, T' c x = Ξ (T c x) :=
    hL' ▸ ⟨T.mapDiffeo Ξ, fun _ _ => rfl⟩
  refine ⟨L', T', σ ∘ Ξ.symm, fun c t => Knot.stereoInv_injective ?_, fun c => ?_,
    DefectTQFT.SurgeryHQFT.OpenBook.isSurgeryMap_comp_symm hσ Ξ
      (hΞ.of_inverse Ξ.apply_symm_apply (Ξ.mdifferentiable (by simp))
        (Ξ.symm.mdifferentiable (by simp))) hΞ T' hT'⟩
  · exact (congrArg (fun K => K c t) hL').trans (hΞL c t)
  · rw [show T'.corePair c = (T.corePair c).mapDiffeo Ξ from Knot.Link.ext fun _ _ => hT' c _,
      Knot.Link.sphereLinkingNumber_mapDiffeo _ Ξ hΞ]

end FieldTheoryResults.SurgeryHQFT

end
