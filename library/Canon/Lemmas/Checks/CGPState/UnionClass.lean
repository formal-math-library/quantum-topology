/-
The class of a disjoint union of decorated surfaces.
-/
import Canon.Lemmas.CGP.IdentityUnion
import Canon.Lemmas.CGP.UnionUnique

/-!
# The class of a disjoint union

The class of the disjoint union of two decorated surfaces is the only class whose restrictions to
the two surfaces are their classes.

## Main results

* `CGP.DecoratedSurface.eq_cohomologyClass_sum_iff`.
-/

open AlgebraicTopology BordismB Set

noncomputable section

namespace CGP.DecoratedSurface

variable {r : ℕ} (S S' : DecoratedSurface r)

/-- **The class of a disjoint union is determined by its restrictions** to the two surfaces. -/
theorem eq_cohomologyClass_sum_iff
    (c : relativeCohomology ℤ ↥(MarkedPoint.pt '' (S.sum S').marks)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Subtype.val ⁻¹' range (S.sum S').base) 1) :
    c = (S.sum S').cohomologyClass ↔
      relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (S.sumInl S')
          (S.mapsTo_sumInl S') c = S.cohomologyClass ∧
        relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (S.sumInr S')
          (S.mapsTo_sumInr S') c = S'.cohomologyClass := by
  refine ⟨fun h => h ▸ ⟨S.map_sumInl_cohomologyClass S', S.map_sumInr_cohomologyClass S'⟩,
    fun h => sub_eq_zero.1 ?_⟩
  refine relativeCohomology.eq_zero_of_map_eq_zero_of_disjoint
    (ι₁ := S.sumInl S') (ι₂ := S.sumInr S')
    ⟨S.isEmbedding_sumInl S', (S.isClopen_range_sumInl S').2⟩
    ⟨S.isEmbedding_sumInr S', (S.isClopen_range_sumInr S').2⟩
    (S.mapsTo_sumInl S') (S.mapsTo_sumInr S') ?_ ?_ ?_ _ ?_ ?_
  · refine eq_univ_of_forall ?_
    rintro ⟨a | a, ha⟩
    · exact Or.inl ⟨⟨a, fun h => ha ((S.inl_mem_pt_sumMarks S' a).2 h)⟩, rfl⟩
    · exact Or.inr ⟨⟨a, fun h => ha ((S.inr_mem_pt_sumMarks S' a).2 h)⟩, rfl⟩
  · exact fun w₁ w₂ h => Sum.inl_ne_inr (congrArg Subtype.val h)
  · rintro ⟨a | a, ha⟩ hz
    · exact Or.inl ⟨⟨a, fun h => ha ((S.inl_mem_pt_sumMarks S' a).2 h)⟩,
        (S.inl_mem_range_sumBase S' a).1 hz, rfl⟩
    · exact Or.inr ⟨⟨a, fun h => ha ((S.inr_mem_pt_sumMarks S' a).2 h)⟩,
        (S.inr_mem_range_sumBase S' a).1 hz, rfl⟩
  · exact (map_sub _ _ _).trans (sub_eq_zero.2 (h.1.trans (S.map_sumInl_cohomologyClass S').symm))
  · exact (map_sub _ _ _).trans (sub_eq_zero.2 (h.2.trans (S.map_sumInr_cohomologyClass S').symm))

end CGP.DecoratedSurface

end
