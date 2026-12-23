/-
Circle parameters of the fibres of the triangles of a row.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.SettingRow

/-!
# The circles over the triangles

The angle at a corner of a triangle is a homeomorphism of the fibre of the triangle onto the circle,
so its inverse runs through the fibre.

## Main results

* `Canon.ShadowRow.IsSetting.exists_fibreParameters`: the parameters.
-/

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Topology

noncomputable section

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E} {T K : SimplicialComplex ℝ E}
  {g : E → (Fin 4 → ℝ) → E}

/-- **The circles over the triangles.**  The fibre of each triangle has a parameter on the
circle. -/
theorem IsSetting.exists_fibreParameters (h : IsSetting oW X T K g) :
    ∃ φ : Triangle (restrict K X) → Circle → E,
      ∀ Δ, Continuous (φ Δ) ∧ BijOn (φ Δ) univ (levelFibre K X Δ.1) := by
  have hφ : ∀ Δ : Triangle (restrict K X), ∃ φ : Circle → E,
      Continuous φ ∧ BijOn φ univ (levelFibre K X Δ.1) := by
    rintro ⟨t, ht, hc⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < t.card)
    have hcut := h.isVertexCut ((restrict K X).down_closed ht
      (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))
    obtain ⟨θ, hθ, hθb, -⟩ := hcut.exists_halfAngle ⟨ht, hv, hc⟩
    have hi := Canon.continuousOn_invFunOn 
      (isCompact_levelFibre hcut.finite ht.2 ⟨v, hv⟩ h.card_le) hθ hθb.injOn
    rw [hθb.image_eq, continuousOn_univ] at hi
    exact ⟨_, hi, hθb.invOn_invFunOn.symm.bijOn
      hθb.surjOn.mapsTo_invFunOn hθb.mapsTo⟩
  choose φ hφ using hφ
  exact ⟨φ, hφ⟩

end Canon.ShadowRow

end
