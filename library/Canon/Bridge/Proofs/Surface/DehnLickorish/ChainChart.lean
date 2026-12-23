/-
A curve off a chain is the unit circle of a plane chart.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.Capping
import Canon.Bridge.Proofs.Surface.DehnLickorish.ChainDisc
import Canon.Bridge.Proofs.Surface.DehnLickorish.DiscChart

/-!
# A curve off a chain of full length

* `Canon.SimpleClosedCurve.exists_planeChart_off_chain`: on a surface of genus `n` a curve that
  misses a chain of `2 n` curves is the unit circle of a plane chart.
* `Canon.SimpleClosedCurve.exists_band_off_two`: a positive band missing two given curves.
-/

noncomputable section

open Set Function Filter
open scoped Topology Manifold ContDiff

namespace Canon

variable {S : ClosedOrientedManifold 2}

/-- On a connected surface of genus `n` a curve that misses a chain of `2 n` curves is the unit
circle of a plane chart. -/
theorem SimpleClosedCurve.exists_planeChart_off_chain [ConnectedSpace S.carrier] {n : ℕ}
    (hS : homTwoCard S.carrier = 2 ^ (2 * n)) (β : SimpleClosedCurve (𝓡 2) S.carrier)
    {d : ℕ → SimpleClosedCurve (𝓡 2) S.carrier} (hd : IsTransverseChain d (2 * n))
    (hβ : ∀ i, 1 ≤ i → i ≤ 2 * n → Disjoint β.range (d i).range) {z : S.carrier}
    (hz : z ∉ β.range) :
    ∃ g : ℂ → S.carrier, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ g ∧ Injective g ∧
      g '' Metric.sphere 0 1 = β.range := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨h⟩ := nonempty_homeomorph_sphere_of_hasEulerChar (S := S)
      (by simpa using ClosedOrientedManifold.hasEulerChar_of_homTwoCard hS)
    set σ := h.toOpenPartialHomeomorph.trans (Sphere2.complexChart (h z)) with hσ
    have hsrc : σ.source = ({z} : Set S.carrier)ᶜ := by
      ext x
      simp [hσ, Sphere2.complexChart_source, h.injective.eq_iff]
    have htgt : σ.target = univ := by
      ext x
      simp [hσ, Sphere2.complexChart_target]
    have Θ : ℂ ≃ₜ ↥(({z} : Set S.carrier)ᶜ) :=
      (((Homeomorph.setCongr hsrc).symm.trans σ.toHomeomorphSourceTarget).trans
        ((Homeomorph.setCongr htgt).trans (Homeomorph.Set.univ ℂ))).symm
    exact β.exists_planeChart_of_plane isOpen_compl_singleton Θ fun y hy h => hz (h ▸ hy)
  · obtain ⟨Θ⟩ := hd.nonempty_homeomorph_complex hn hS
    refine β.exists_planeChart_of_plane
      (IsTransverseChain.isCompact_support _).isClosed.isOpen_compl Θ
      fun y hy h => ?_
    obtain ⟨i, h1, h2, hi⟩ := mem_chainSupport.1 h
    exact disjoint_left.1 (hβ i h1 h2) hy hi

/-- A curve that misses two others is the core of a positive band that misses them. -/
theorem SimpleClosedCurve.exists_band_off_two (δ : SimpleClosedCurve (𝓡 2) S.carrier)
    {γ γ' : SimpleClosedCurve (𝓡 2) S.carrier} (h : Disjoint δ.range γ.range)
    (h' : Disjoint δ.range γ'.range) :
    ∃ b : ℝ × ℝ → S.carrier, IsAnnularBand (𝓡 2) b ∧
      IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation b ∧
      (∀ t, b (t, 0) = δ t) ∧ Set.range b ⊆ γ.rangeᶜ ∧ Set.range b ⊆ γ'.rangeᶜ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨b, hb, hbc, hbp⟩ := δ.exists_band S.orientation Skein.Torus.planeOrientation
  obtain ⟨b₁, hb₁, hb₁c, hb₁o, -, hb₁p, -⟩ := SimpleClosedCurve.exists_band_off (γ := γ) hb
    fun t => hbc t ▸ fun ht => disjoint_left.1 h ⟨t, rfl⟩ ht
  obtain ⟨b₂, hb₂, hb₂c, hb₂o, hb₂s, hb₂p, -⟩ := SimpleClosedCurve.exists_band_off (γ := γ') hb₁
    fun t => by
      rw [hb₁c, hbc]
      exact fun ht => disjoint_left.1 h' ⟨t, rfl⟩ ht
  exact ⟨b₂, hb₂, hb₂p (hb₁p hbp), fun t => by rw [hb₂c, hb₁c, hbc], hb₂s.trans hb₁o, hb₂o⟩

end Canon

end
