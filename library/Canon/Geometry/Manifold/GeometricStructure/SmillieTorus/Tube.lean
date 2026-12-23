import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.Fibres

namespace SmillieAffine

open Set Filter Topology

variable {v : Fin 4 → ℂ}

/-- A segment of the plane is compact. -/
theorem isCompact_segment_ℂ (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

/-- `σ₁` is continuous. -/
theorem continuous_σ₁ : Continuous (σ₁ v) := by
  show Continuous fun u => v 3 + (v 2 - v 3) / (v 1 - v 0) * (u - v 0)
  fun_prop

/-- `σ₂` is continuous. -/
theorem continuous_σ₂ : Continuous (σ₂ v) := by
  show Continuous fun u => v 1 + (v 2 - v 1) / (v 3 - v 0) * (u - v 0)
  fun_prop

/-- The edge `[v i, v (i+1)]` lies in the region. -/
theorem segment_subset_region (i : Fin 4) :
    segment ℝ (v i) (v (i + 1)) ⊆ quadrilateralRegion v :=
  fun _ h => edgePath_subset_region (mem_iUnion.2 ⟨i, h⟩)

/-- The saturation of a set `K` of the plane, as a set of the plane: `K`, the vertices if `K` holds
one, and the images and preimages of `K` under the two gluing maps on their edges. -/
def saturationSet (v : Fin 4 → ℂ) (K : Set ℂ) : Set ℂ :=
  K ∪ ((range v ∩ {_p | ∃ i, v i ∈ K}) ∪ (σ₁ v '' (K ∩ segment ℝ (v 0) (v 1)) ∪
    ((segment ℝ (v 0) (v 1) ∩ σ₁ v ⁻¹' K) ∪ (σ₂ v '' (K ∩ segment ℝ (v 0) (v 3)) ∪
      (segment ℝ (v 0) (v 3) ∩ σ₂ v ⁻¹' K)))))

/-- The saturation set of a closed set is closed. -/
theorem isClosed_saturationSet {K : Set ℂ} (hK : IsClosed K) : IsClosed (saturationSet v K) := by
  have hB : IsClosed (range v ∩ {_p | ∃ i, v i ∈ K}) :=
    ((finite_range v).subset inter_subset_left).isClosed
  refine hK.union (hB.union (IsClosed.union ?_ (IsClosed.union ?_ (IsClosed.union ?_ ?_))))
  · exact (((isCompact_segment_ℂ _ _).inter_left hK).image continuous_σ₁).isClosed
  · exact (isCompact_segment_ℂ _ _).isClosed.inter (hK.preimage continuous_σ₁)
  · exact (((isCompact_segment_ℂ _ _).inter_left hK).image continuous_σ₂).isClosed
  · exact (isCompact_segment_ℂ _ _).isClosed.inter (hK.preimage continuous_σ₂)

/-- On a simple quadrilateral, a point `w` of the region lies in the saturation set of `K` exactly
when some point of its fibre lies in `K`. -/
theorem mem_saturationSet_iff (hv : IsSimpleQuadrilateral v) (K : Set ℂ)
    (w : quadrilateralRegion v) :
    (w : ℂ) ∈ saturationSet v K ↔
      ∃ z : quadrilateralRegion v, proj v z = proj v w ∧ (z : ℂ) ∈ K := by
  have h₃ : v 3 ≠ v 0 := vertex_ne hv (by decide)
  constructor
  · rintro (h | ⟨hr, i, hi⟩ | ⟨p, ⟨hpK, hp⟩, e⟩ | ⟨hw, hK'⟩ | ⟨p, ⟨hpK, hp⟩, e⟩ | ⟨hw, hK'⟩)
    · exact ⟨w, rfl, h⟩
    · refine ⟨⟨v i, vertex_mem_region i⟩, fibres_mpr h₃ (Or.inr (Or.inl ⟨⟨i, rfl⟩, hr⟩)), hi⟩
    · refine ⟨⟨p, segment_subset_region 0 hp⟩, ?_, hpK⟩
      exact fibres_mpr h₃ (Or.inr (Or.inr (Or.inl ⟨hp, e.symm⟩)))
    · have hm : σ₁ v w ∈ quadrilateralRegion v := by
        have h := σ₁_mem hv hw
        exact segment_subset_region 2 h
      refine ⟨⟨σ₁ v w, hm⟩, ?_, hK'⟩
      exact fibres_mpr h₃ (Or.inr (Or.inr (Or.inr (Or.inl ⟨hw, rfl⟩))))
    · have hp' : p ∈ segment ℝ (v 3) (v (3 + 1)) := by
        rw [segment_symm]; exact hp
      refine ⟨⟨p, segment_subset_region 3 hp'⟩, ?_, hpK⟩
      exact fibres_mpr h₃ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, e.symm⟩)))))
    · have hm : σ₂ v w ∈ quadrilateralRegion v := by
        have h := σ₂_mem hv hw
        exact segment_subset_region 1 h
      refine ⟨⟨σ₂ v w, hm⟩, ?_, hK'⟩
      exact fibres_mpr h₃ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hw, rfl⟩)))))
  · rintro ⟨z, hzw, hz⟩
    rcases fibres_mp hv z w hzw with rfl | ⟨hzr, hwr⟩ | ⟨hs, e⟩ | ⟨hs, e⟩ | ⟨hs, e⟩ | ⟨hs, e⟩
    · exact Or.inl hz
    · obtain ⟨i, hi⟩ := hzr
      exact Or.inr (Or.inl ⟨hwr, i, hi ▸ hz⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨z, ⟨hz, hs⟩, e.symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hs, show σ₁ v w ∈ K from e ▸ hz⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, ⟨hz, hs⟩, e.symm⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hs, show σ₂ v w ∈ K from e ▸ hz⟩))))

/-- (H2) on a simple quadrilateral: an open set of the region about a fibre contains the fibres
near it. -/
theorem tubeLemma (hv : IsSimpleQuadrilateral v) : TubeLemma v := by
  intro x U hU hx
  obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.1 hU
  let N : Set (SmillieTorus v) := {y | ∀ w, proj v w = y → (w : ℂ) ∈ t}
  have hpre : proj v ⁻¹' N = ((↑) : quadrilateralRegion v → ℂ) ⁻¹' (saturationSet v tᶜ)ᶜ := by
    ext w
    simp only [mem_preimage, mem_compl_iff, mem_saturationSet_iff hv, not_exists, not_and,
      mem_ofPred_eq, N]
    constructor
    · intro h z hzw hz
      exact hz (h z hzw)
    · intro h z hzw
      by_contra hz
      exact h z hzw hz
  have hN : IsOpen N := by
    refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
    show IsOpen (proj v ⁻¹' N)
    rw [hpre]
    exact (isClosed_saturationSet ht.isClosed_compl).isOpen_compl.preimage continuous_subtype_val
  exact Filter.mem_of_superset (hN.mem_nhds fun w hw => hx w hw) fun y hy w hw => hy w hw

end SmillieAffine
