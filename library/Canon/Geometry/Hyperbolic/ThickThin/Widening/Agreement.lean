import Canon.Geometry.Hyperbolic.ThickThin


namespace UpperHalfSpace

theorem setOf_height_eq_subset_range_coe_iff (h : ℝ) :
    {x : EuclideanSpace ℝ (Fin 3) | x 2 = h} ⊆ Set.range UpperHalfSpace.coe ↔ 0 < h := by
  constructor
  · intro hsub
    obtain ⟨p, hp⟩ := hsub (show (EuclideanSpace.single 2 h : EuclideanSpace ℝ (Fin 3)) 2 = h by
      simp)
    have := p.height_pos
    rw [hp] at this
    simpa using this
  · intro hh x hx
    exact ⟨⟨x, hx ▸ hh⟩, rfl⟩

theorem image_coe_horoballAtInfty {h : ℝ} (hh : 0 < h) :
    UpperHalfSpace.coe '' horoballAtInfty h = {x : EuclideanSpace ℝ (Fin 3) | h ≤ x 2} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro hx
    exact ⟨⟨x, lt_of_lt_of_le hh hx⟩, hx, rfl⟩

theorem horoballAtInfty_eq_univ_of_nonpos {h : ℝ} (hh : h ≤ 0) :
    horoballAtInfty h = Set.univ :=
  Set.eq_univ_of_forall fun p => le_of_lt (lt_of_le_of_lt hh p.height_pos)

theorem horoballAtInfty_eq_univ_iff (h : ℝ) : horoballAtInfty h = Set.univ ↔ h ≤ 0 := by
  refine ⟨fun hu => ?_, horoballAtInfty_eq_univ_of_nonpos⟩
  by_contra hh'
  have hh : 0 < h := not_le.1 hh'
  have hpos : (0 : ℝ) < (EuclideanSpace.single 2 (h / 2) : EuclideanSpace ℝ (Fin 3)) 2 := by
    simp [hh]
  have hmem : (⟨EuclideanSpace.single 2 (h / 2), hpos⟩ : UpperHalfSpace) ∈ horoballAtInfty h :=
    hu ▸ Set.mem_univ _
  have : h ≤ h / 2 := by simpa [horoballAtInfty] using hmem
  linarith

end UpperHalfSpace
