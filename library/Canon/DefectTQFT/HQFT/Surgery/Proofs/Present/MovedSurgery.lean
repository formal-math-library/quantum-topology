/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.Straight.Moved
import Canon.Lemmas.Knot.SphereLinkingClass

/-!
# Surgery maps moved by embeddings of space

An embedding of space into itself agrees on the link of a surgery map, and on a given compact set,
with a diffeomorphism of compact support.  So it carries the link and its framing to those of
another surgery map onto the same manifold.

## Main results

* `ShortProofs.SurgeryHQFT.exists_isSurgeryMap_comp`: the moved surgery map.
-/

open Set Function FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.SurgeryHQFT

/-- **A surgery map moved by an embedding of space** with positive Jacobian: the link and its
framing are carried along, and on a given compact set the new map follows the old one. -/
theorem exists_isSurgeryMap_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {m : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {T : Knot.Tube L.toSphere} {p q : Fin m → ℤ}
    {σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hσ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T p q o σ)
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : ContDiff ℝ ∞ F)
    (hi : Injective F) (hd : ∀ y, 0 < (fderiv ℝ F y).det) {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsCompact S) :
    ∃ (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (T' : Knot.Tube L'.toSphere)
      (σ' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T' p q o σ' ∧
      (∀ c t, L' c t = F (L c t)) ∧
      (∀ c, (T'.corePair c).sphereLinkingNumber 0 1 = (T.corePair c).sphereLinkingNumber 0 1) ∧
      ∀ y ∈ S, σ' (Knot.stereoInv (F y)) = σ (Knot.stereoInv y) := by
  obtain ⟨R, hR⟩ := (hS.union (isCompact_iUnion fun c => (L.periodic c).compact_of_continuous
    Real.two_pi_pos.ne' (L.contMDiff c).continuous)).isBounded.subset_closedBall 0
  obtain ⟨D, K, hK, hDK, hDo, hD⟩ := exists_compactlySupported_eqOn hF hi hd R
  have hΦ := preserves_stereoExtendDiffeo hK hDK hDo
  set Φ := Knot.stereoExtendDiffeo D hK hDK
  have hΦD : ∀ y, Φ (Knot.stereoInv y) = Knot.stereoInv (D y) := Knot.stereoExtend_stereoInv D
  obtain ⟨T', hT'⟩ : ∃ T' : Knot.Tube (L.mapDiffeo D).toSphere, ∀ c z, T' c z = Φ (T c z) :=
    ⟨(T.mapDiffeo Φ).copy _ fun c t => (hΦD (L c t)).symm, fun _ _ => rfl⟩
  refine ⟨L.mapDiffeo D, T', σ ∘ Φ.symm,
    DefectTQFT.SurgeryHQFT.OpenBook.isSurgeryMap_comp_symm hσ Φ hΦ.diffeomorph_symm hΦ T' hT',
    fun c t => hD (hR (Or.inr (mem_iUnion.2 ⟨c, t, rfl⟩))), fun c => ?_, fun y hy => ?_⟩
  · rw [show T'.corePair c = (T.corePair c).mapDiffeo Φ from Knot.Link.ext fun j t => hT' c _,
      Knot.Link.sphereLinkingNumber_mapDiffeo _ Φ hΦ]
  · rw [← hD (hR (Or.inl hy)), ← hΦD, comp_apply, Φ.symm_apply_apply]

end ShortProofs.SurgeryHQFT

end
