import Canon.Bridge.Proofs.Surface.CutSystem.Parity
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappedCurves
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappingSurface
import Canon.Bridge.Proofs.Surface.DehnLickorish.StandardCurves
import Mathlib.Order.CompletePartialOrder

/-!
# Curves in Humphries' pattern on a closed surface

* `Canon.ClosedOrientedManifold.isConnected_compl_of_isTransverse`: a curve which another crosses
  once has a connected complement.
* `Canon.ClosedOrientedManifold.exists_humphriesCurves`: humphries' curves. A closed oriented
  surface of genus `g ≥ 1` carries non-separating curves in Humphries' pattern, those of a
  crossing pair transverse with one common point.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.ClosedOrientedManifold

open _root_.Surface (humphriesIndices humphriesMeets)

/-- A curve which another crosses once has a connected complement. -/
theorem isConnected_compl_of_isTransverse (T : ClosedOrientedManifold 2)
    [ConnectedSpace T.carrier] {γ δ : SimpleClosedCurve (𝓡 2) T.carrier} (ht : γ.IsTransverse δ)
    (h1 : (γ.range ∩ δ.range).ncard = 1) : IsConnected γ.rangeᶜ := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := ncard_eq_one.1 h1
    by_contra hne
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
    rw [hne, univ_inter] at hx
    have hδ : ∀ s, δ s = x := fun s => (hx ▸ ⟨s, rfl⟩ : δ s ∈ ({x} : Set T.carrier))
    obtain ⟨m, hm⟩ := δ.injective_mod 0 (1 / 2) ((hδ 0).trans (hδ _).symm)
    have h2 : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective h2
    omega
  · rw [compl_eq_univ_sdiff]
    exact isPreconnected_diff_of_odd T.orientation isOpen_univ isPreconnected_univ (subset_univ _)
      (subset_univ _) ht (by rw [h1]; exact odd_one)

/-- **Humphries' curves.** A closed oriented surface of genus `g ≥ 1` carries non-separating
curves in Humphries' pattern, those of a crossing pair transverse with one common point. -/
theorem exists_humphriesCurves (T : ClosedOrientedManifold 2) {g : ℕ} (hg : 1 ≤ g)
    (hT : IsSurfaceOfType g 0 T.carrier) :
    ∃ c : ℕ → SimpleClosedCurve (𝓡 2) T.carrier,
      (∀ i ∈ humphriesIndices g, IsConnected (c i).rangeᶜ) ∧
      ∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g,
        (humphriesMeets i j →
          (c i).IsTransverse (c j) ∧ ((c i).range ∩ (c j).range).ncard = 1) ∧
        (i ≠ j → ¬humphriesMeets i j → Disjoint (c i).range (c j).range) := by
  have := hT.connectedSpace
  obtain ⟨e, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType T hT
  obtain ⟨c, hc⟩ := StandardSurface.exists_humphriesCurves (g := g)
  let φ : HandlebodyProfile.Surface g ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.carrier := e.symm
  have hr : ∀ i, ((c i).mapDiffeomorph φ).range = φ '' (c i).range := fun i =>
    (c i).range_mapDiffeomorph φ
  have hd : ∀ i ∈ humphriesIndices g, ∀ j ∈ humphriesIndices g,
      (humphriesMeets i j →
        ((c i).mapDiffeomorph φ).IsTransverse ((c j).mapDiffeomorph φ) ∧
        (((c i).mapDiffeomorph φ).range ∩ ((c j).mapDiffeomorph φ).range).ncard = 1) ∧
      (i ≠ j → ¬humphriesMeets i j →
        Disjoint ((c i).mapDiffeomorph φ).range ((c j).mapDiffeomorph φ).range) :=
    fun i hi j hj => by
    refine ⟨fun h => ⟨((hc i hi j hj).1 h).1.mapDiffeomorph φ, ?_⟩, fun hne h => ?_⟩
    · rw [hr, hr, ← image_inter (f := ⇑φ) φ.injective,
        ncard_image_of_injective _ (f := ⇑φ) φ.injective]
      exact ((hc i hi j hj).1 h).2
    · rw [hr, hr]
      exact disjoint_image_of_injective φ.injective ((hc i hi j hj).2 hne h)
  refine ⟨fun i => (c i).mapDiffeomorph φ, fun i hi => ?_, hd⟩
  obtain ⟨j, hj, hij⟩ : ∃ j ∈ humphriesIndices g, humphriesMeets i j := by
    refine ⟨if i = 0 then 4 else if i % 2 = 1 then i + 1 else i - 1, ?_, ?_⟩ <;>
    · simp only [humphriesIndices, humphriesMeets] at hi ⊢
      split_ifs at hi ⊢ <;> simp at hi ⊢ <;> omega
  exact isConnected_compl_of_isTransverse T ((hd i hi j hj).1 hij).1 ((hd i hi j hj).1 hij).2

end Canon.ClosedOrientedManifold
