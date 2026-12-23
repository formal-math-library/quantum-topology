/-
The manifold of a mapping class is unique.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Extension
import Canon.Lemmas.FiniteTypeFoundations.Regluing.IsotopicGluing
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt.Sides
import Canon.Surface.MappingClassRegluing

/-!
# Uniqueness of the manifold of a mapping class

Regluings of a Heegaard splitting by isotopic gluing maps are oriented diffeomorphic, so the
manifold of a mapping class is determined by the class.

## Main results

* `IsRegluingData.diffeomorphic_of_isotopy`: isotopic gluings;
* `diffeomorphic_of_isMappingClassRegluing`: one mapping class, one manifold.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Regluing

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {N' : Type} [TopologicalSpace N'] [T2Space N']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {oN' : Manifold.Orientation (𝓡 3) N'} {H₁ H₂ : Set M} {g : ℕ}
  {ψ ψ' : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)} {j₁ j₂ : M → N} {j₁' j₂' : M → N'}

omit [T2Space M] [T2Space N] in
/-- The first map of a regluing preserves orientation in the topological sense inside. -/
theorem IsRegluingData.topPreservesAt (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂) {x : M}
    (hx : x ∈ interior H₁) :
    Canon.IsTopologicallyOrientationPreservingAt oM.toOther oN.toOther j₁ x :=
  Canon.isTopologicallyOrientationPreservingAt_of_preservesOrientation isOpen_interior hx
    (h.continuousOn_fst.mono interior_subset) (h.injOn_fst.mono interior_subset)
    ((h.smooth_fst x hx).mdifferentiableAt (by simp))
    ((oM.preservesAt_iff_other oN j₁ x).1 (h.preservesAt x hx))

/-- Regluings by isotopic gluing maps are oriented diffeomorphic. -/
theorem IsRegluingData.diffeomorphic_of_isotopy (hH : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (h : IsRegluingData oM H₁ H₂ ψ oN j₁ j₂) (h' : IsRegluingData oM H₁ H₂ ψ' oN' j₁' j₂')
    (Γ : ℝ → (↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)))
    (hΓ : Continuous fun p : ℝ × ↥(H₁ ∩ H₂) => Γ p.1 p.2) (h0 : Γ 0 = ψ) (h1 : Γ 1 = ψ') :
    oN.Diffeomorphic oN' := by
  have := hH.compactSpace
  have hs := isTwoSidedSplitting hH
  have := h.compactSpace hs
  have := h'.compactSpace hs
  have := h.connectedSpace hH
  have := h'.connectedSpace hH
  obtain ⟨Φ, hΦ⟩ := h.exists_homeomorph_of_isotopy hs h' Γ hΓ h0 h1
  obtain ⟨c, hc⟩ := exists_isBicollar hs
  obtain ⟨z⟩ : Nonempty ↥(H₁ ∩ H₂) := hH.isConnected_inter.nonempty.to_subtype
  have hx : c (z, -1) ∈ interior H₁ := by
    rw [interior_fst_eq hs]
    exact ⟨(hc.mem_fst_iff z _).2 (by norm_num),
      fun hh => absurd ((hc.mem_snd_iff z _).1 hh) (by norm_num)⟩
  have hΦo : Canon.IsTopologicallyOrientationPreserving oN.toOther oN'.toOther Φ := by
    refine Canon.isTopologicallyOrientationPreserving_of_at Φ.continuous Φ.injective
      (x := j₁ (c (z, -1))) ?_
    refine (Canon.isTopologicallyOrientationPreservingAt_comp_iff (f := j₁) (g := Φ)
      isOpen_interior hx (h.continuousOn_fst.mono interior_subset)
      (h.injOn_fst.mono interior_subset) isOpen_univ (mem_univ _) Φ.continuous.continuousOn
      Φ.injective.injOn (h.topPreservesAt hx)).1 ?_
    refine (h'.topPreservesAt hx).congr ?_
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact (hΦ y (interior_subset hy)).symm
  obtain ⟨D, hD⟩ := Canon.exists_diffeomorph_of_homeomorph _ _ Φ hΦo
  exact ⟨D, (Manifold.Orientation.preserves_toOther_iff _ _ D).1 hD⟩

/-- Two manifolds of one mapping class are oriented diffeomorphic. -/
theorem diffeomorphic_of_isMappingClassRegluing {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {e : S → M} {φ : Surface.Mod o (∅ : Set S)}
    (h : Surface.IsMappingClassRegluing o oM H₁ H₂ e φ oN)
    (h' : Surface.IsMappingClassRegluing o oM H₁ H₂ e φ oN') : oN.Diffeomorphic oN' := by
  obtain ⟨-, ⟨g, hH⟩, he, he', f, ψ, hf, hψ, hψo, hr⟩ := h
  obtain ⟨-, -, -, -, f', ψ', hf', hψ', hψo', hr'⟩ := h'
  obtain ⟨-, -, j₁, j₂, hd⟩ := isOrientedRegluing_iff.1 hr
  obtain ⟨-, -, j₁', j₂', hd'⟩ := isOrientedRegluing_iff.1 hr'
  obtain ⟨F, hFG, hFc, hF0, hF1⟩ := Surface.Mod.mk_eq_mk_iff.1 (hf.trans hf'.symm)
  have hfix : ∀ t, ∀ x ∈ (𝓡∂ 2).boundary S, F t x = x := fun t => (hFG t).1.2
  refine hd.diffeomorphic_of_isotopy hH hd'
    (fun t => extendHomeomorph he' hH he (F t) (hfix t))
    (continuous_surfaceExtend he' hH he hFc.continuous hfix) ?_ ?_
  · refine Homeomorph.ext fun y => ?_
    show surfaceExtend he' (F 0) y = ψ y
    rw [hF0, ← eq_surfaceExtend he' he.injective hψ hψo]
  · refine Homeomorph.ext fun y => ?_
    show surfaceExtend he' (F 1) y = ψ' y
    rw [hF1, ← eq_surfaceExtend he' he.injective hψ' hψo']

end FiniteTypeFoundations.Regluing
