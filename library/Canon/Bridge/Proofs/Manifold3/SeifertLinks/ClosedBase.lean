import Canon.Bridge.Proofs.Manifold3.SeifertLinks.Basic
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.BaseLift
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.Orbifold
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SphereClassification
import Canon.Other.Proofs.Lemmas.Topology.MovePoint
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# The base of a Seifert fibration of the three-sphere

The base is a compact simply connected surface, hence a sphere; at most two given points of it
can be moved to `0` and `∞`.

## Main results

* `Manifold3.SeifertFibration.nonempty_fibreSpace_homeomorph_onePoint`;
* `Manifold3.SeifertFibration.exists_fibreSpace_homeomorph_onePoint`: the irregular points, at
  most two, go to `0` and `∞`.
-/

open Set Topology

namespace Manifold3

/-- Two different points of the Riemann sphere move to `0` and `∞`. -/
theorem exists_homeomorph_onePoint_zero_infty {a b : OnePoint ℂ} (hab : a ≠ b) :
    ∃ h : OnePoint ℂ ≃ₜ OnePoint ℂ, h a = ((0 : ℂ) : OnePoint ℂ) ∧ h b = OnePoint.infty := by
  obtain ⟨e⟩ : Nonempty (OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])⟩
  have hmove : ∀ (W : Set (OnePoint ℂ)), IsOpen W → IsPreconnected W → ∀ x ∈ W, ∀ y ∈ W,
      ∃ h : OnePoint ℂ ≃ₜ OnePoint ℂ, h x = y ∧ ∀ z ∉ W, h z = z := by
    intro W hW hWc x hx y hy
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    obtain ⟨h, h1, h2⟩ := Canon.exists_homeomorph_move (E := EuclideanSpace ℝ (Fin 2))
      (e.isOpenMap W hW) (hWc.image e e.continuous.continuousOn) (mem_image_of_mem e hx)
      (mem_image_of_mem e hy)
    refine ⟨(e.trans h).trans e.symm, by simp [h1], fun z hz => ?_⟩
    simp [h2 (e z) fun hz' => hz (e.injective.mem_set_image.1 hz')]
  obtain ⟨h₁, h₁b, -⟩ := hmove univ isOpen_univ isPreconnected_univ b trivial OnePoint.infty trivial
  have ha : h₁ a ≠ OnePoint.infty := h₁b ▸ h₁.injective.ne hab
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 ha
  obtain ⟨h₂, h₂a, h₂f⟩ := hmove (range ((↑) : ℂ → OnePoint ℂ)) OnePoint.isOpen_range_coe
    (isPreconnected_range OnePoint.continuous_coe) _ ⟨z, hz⟩ _ ⟨0, rfl⟩
  exact ⟨h₁.trans h₂, h₂a, by simp [h₁b, h₂f OnePoint.infty OnePoint.infty_notMem_range_coe]⟩

namespace SeifertFibration

variable {U : Set Canon.SphereThree}

/-- The base of a Seifert fibration of the whole sphere is a sphere. -/
theorem nonempty_fibreSpace_homeomorph_onePoint (hU : U = univ) (S : SeifertFibration ↥U) :
    Nonempty (Quotient S.fibres ≃ₜ OnePoint ℂ) := by
  subst hU
  have hM := boundary_eq_empty_of_isOpen_sphere (U := (univ : Set Canon.SphereThree)) isOpen_univ
  have : SimplyConnectedSpace Canon.SphereThree :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : SimplyConnectedSpace ↥(univ : Set Canon.SphereThree) :=
    (Homeomorph.Set.univ Canon.SphereThree).toHomotopyEquiv.simplyConnectedSpace
  have := S.simplyConnectedSpace_fibreSpace hM
  have := S.t2Space_fibreSpace
  have := S.secondCountableTopology_fibreSpace
  have : CompactSpace ↥(univ : Set Canon.SphereThree) :=
    isCompact_iff_compactSpace.1 isCompact_univ
  have : CompactSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.compactSpace S.continuous_fibreMk
  have hint : Canon.manifoldInterior 2 (Quotient S.fibres) = univ := eq_univ_of_forall fun x => by
    obtain ⟨c, hc⟩ := S.exists_plane_chart hM x
    exact ⟨c.transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph, by simpa using hc⟩
  obtain ⟨e⟩ := Canon.nonempty_homeomorph_sphere_of_simplyConnected hint
  exact ⟨e.trans (onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])).symm⟩

/-- The base of a Seifert fibration of the sphere is a sphere with the irregular points among `0`
and `∞`. -/
theorem exists_fibreSpace_homeomorph_onePoint (hU : U = univ) (S : SeifertFibration ↥U) :
    ∃ ψ : Quotient S.fibres ≃ₜ OnePoint ℂ, ∀ x, ψ (S.fibreMk x) ≠ ((0 : ℂ) : OnePoint ℂ) →
      ψ (S.fibreMk x) ≠ OnePoint.infty → S.fibreMk x ∈ S.regularPart := by
  obtain ⟨e⟩ := nonempty_fibreSpace_homeomorph_onePoint hU S
  obtain ⟨a, b, hab⟩ : ∃ a b, ∀ c ∉ S.regularPart, c = a ∨ c = b := by
    have h2 := encard_compl_regularPart_le_two_of_univ hU S e
    by_cases h : (S.regularPartᶜ).Nonempty
    · obtain ⟨a, ha⟩ := h
      by_cases h' : ∃ b ∈ S.regularPartᶜ, b ≠ a
      · obtain ⟨b, hb, hba⟩ := h'
        refine ⟨a, b, fun c hc => by_contra fun hcon => ?_⟩
        rw [not_or] at hcon
        have hsub : ({a, b, c} : Set (Quotient S.fibres)) ⊆ S.regularPartᶜ := by
          simp [insert_subset_iff, ha, hb, hc]
        have h3 := (encard_le_encard hsub).trans h2
        rw [encard_insert_of_notMem (by simp [hba.symm, Ne.symm hcon.1]),
          encard_insert_of_notMem (by simp [Ne.symm hcon.2]), encard_singleton] at h3
        norm_num at h3
      · push Not at h'
        exact ⟨a, a, fun c hc => Or.inl (h' c hc)⟩
    · exact ⟨e.symm OnePoint.infty, e.symm OnePoint.infty, fun c hc => (h ⟨c, hc⟩).elim⟩
  have key : ∀ a' b', e a' ≠ e b' → (∀ c ∉ S.regularPart, c = a' ∨ c = b') →
      ∃ ψ : Quotient S.fibres ≃ₜ OnePoint ℂ, ∀ x, ψ (S.fibreMk x) ≠ ((0 : ℂ) : OnePoint ℂ) →
        ψ (S.fibreMk x) ≠ OnePoint.infty → S.fibreMk x ∈ S.regularPart := by
    intro a' b' hne hc
    obtain ⟨h, ha, hb⟩ := exists_homeomorph_onePoint_zero_infty hne
    refine ⟨e.trans h, fun x h0 hi => by_contra fun hx => ?_⟩
    rcases hc _ hx with hx' | hx'
    · exact h0 (by simp [hx', ha])
    · exact hi (by simp [hx', hb])
  rcases eq_or_ne a b with rfl | hne
  · obtain ⟨y, hy⟩ := exists_ne (e a)
    refine key a (e.symm y) (by simpa using hy.symm) fun c hc => ?_
    rcases hab c hc with h | h <;> exact Or.inl h
  · exact key a b (e.injective.ne hne) hab

end SeifertFibration

end Manifold3
