import Canon.Bridge.Proofs.Hyperbolic.ComplementHomeomorph
import Canon.Bridge.Proofs.Hyperbolic.FiniteVolumeInvariance
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Hyperbolic.Volume
import Canon.Knot.Hyperbolic
import Canon.Lemmas.Hyperbolic.OrientationCharacter
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset

/-!
# Hyperbolic volume of link complements in the two senses

On an orientable space a hyperbolic volume in the sense of fundamental domains is the hyperbolic
volume of the space (`Hyperbolic.volume_eq_ofReal_of_hasHyperbolicVolume`). A link of the 3-sphere
whose complement has such a volume is hyperbolic
(`Knot.Link.isHyperbolic_of_hasHyperbolicVolume`).
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace Hyperbolic

variable {X : Type*} [TopologicalSpace X]

/-- On an orientable space a hyperbolic volume given by a fundamental domain is the hyperbolic
volume of the space. -/
theorem volume_eq_ofReal_of_hasHyperbolicVolume (hX : Canon.IsOrientableManifold 3 X) {v : ℝ}
    (h : Canon.HasHyperbolicVolume X v) : Hyperbolic.volume X = ENNReal.ofReal v := by
  obtain ⟨S, hS⟩ := CompleteStructure.exists_volume_eq_of_hasHyperbolicVolume h
  have hS' : S.volume < ⊤ := hS ▸ ENNReal.ofReal_lt_top
  refine le_antisymm (hS ▸ iInf_le _ S) (le_iInf fun S' => ?_)
  rw [S.volume_eq_of_isOrientableManifold S' hX hS', hS]

/-- On an orientable space a hyperbolic volume given by a fundamental domain is the hyperbolic
volume of the space, read as a real number. -/
theorem toReal_volume_of_hasHyperbolicVolume (hX : Canon.IsOrientableManifold 3 X) {v : ℝ}
    (h : Canon.HasHyperbolicVolume X v) : (Hyperbolic.volume X).toReal = v := by
  rw [volume_eq_ofReal_of_hasHyperbolicVolume hX h, ENNReal.toReal_ofReal h.1]

end Hyperbolic

namespace Knot.Link

variable {n : ℕ} [NeZero n] {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Seen from one of its points, the complement of a link of the 3-sphere is an open subset of
3-space. -/
theorem exists_isOpenEmbedding_complement :
    ∃ f : ↥L.complement → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding f := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let st := stereographic' 3 (L 0 0)
  have hsub : (L.complement : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ⊆
      st.source := fun x hx => by
    rw [show st.source = {L 0 0}ᶜ from stereographic'_source _]
    exact fun h => (L.mem_complement x).1 hx 0 0 (Set.mem_singleton_iff.1 h).symm
  exact ⟨_, st.isOpenEmbedding_restrict.comp (IsOpenEmbedding.inclusion hsub
    (L.complement.2.preimage continuous_subtype_val))⟩

/-- The complement of a link of the 3-sphere is an orientable manifold. -/
theorem isOrientableManifold_complement : Canon.IsOrientableManifold 3 ↥L.complement :=
  let ⟨_, hf⟩ := exists_isOpenEmbedding_complement (L := L)
  Canon.isOrientableManifold_of_isOpenEmbedding hf

/-- A link of the 3-sphere whose complement has a hyperbolic volume is hyperbolic. -/
theorem isHyperbolic_of_hasHyperbolicVolume {v : ℝ}
    (h : Canon.HasHyperbolicVolume ↥L.complement v) : L.IsHyperbolic := by
  obtain ⟨S, hS⟩ := Hyperbolic.CompleteStructure.exists_volume_eq_of_hasHyperbolicVolume h
  obtain ⟨f, hf⟩ := exists_isOpenEmbedding_complement (L := L)
  let c : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
  exact ⟨S,
    S.Γ_le_orientationPreserving_of_isOpenEmbedding (c.toHomeomorph.isOpenEmbedding.comp hf),
    hS ▸ ENNReal.ofReal_lt_top⟩

omit [NeZero n] in
/-- The complement of the image in the 3-sphere of a link of space is the complement of its form
of period one. -/
theorem nonempty_homeomorph_complement_toSphere (L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    Nonempty (↥(L₀.toPeriodOne.sphereImage)ᶜ ≃ₜ ↥L₀.toSphere.complement) :=
  ⟨Homeomorph.setCongr (congrArg compl (sphereImage_toPeriodOne L₀))⟩

/-- A link of the 3-sphere isotopic to the image of a link of space whose complement in period
one has hyperbolic volume `v` is hyperbolic of volume `v`. -/
theorem isHyperbolic_and_volume_of_toPeriodOne
    {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hiso : L₀.toSphere.IsotopicB L) {v : ℝ}
    (h : Canon.HasHyperbolicVolume ↥(L₀.toPeriodOne.sphereImage)ᶜ v) :
    L.IsHyperbolic ∧ Hyperbolic.volume ↥L.complement = ENNReal.ofReal v := by
  obtain ⟨e⟩ := nonempty_homeomorph_complement_toSphere L₀
  obtain ⟨e'⟩ := hiso.nonempty_homeomorph_complement
  have hv := h.congr (e.trans e')
  exact ⟨isHyperbolic_of_hasHyperbolicVolume hv,
    Hyperbolic.volume_eq_ofReal_of_hasHyperbolicVolume isOrientableManifold_complement hv⟩

end Knot.Link

end
