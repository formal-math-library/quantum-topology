/-
Degree shifts of disjoint unions of decorated cobordisms.
-/
import Canon.Lemmas.CGP.UnionGluing

/-!
# Degree shifts of disjoint unions

A function on the components of a disjoint union of two surfaces is a pair of functions on the
components of the two.  The degree shift of a disjoint union of decorated cobordisms by such a
pair is a disjoint union of their shifts by the two functions: on each piece the coboundary
class of the pair restricts to that of the function of the piece.

## Main results

* `CGP.DecoratedSurface.componentIndex_sum_inl`, `CGP.DecoratedSurface.componentIndex_sum_inr`:
  the components of a disjoint union at the base points.
* `CGP.DecoratedCobordism.IsDisjointUnion.degreeShift_append`: degree shifts of disjoint unions.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB Set

noncomputable section

namespace CGP

variable {r : ℕ}

namespace DecoratedSurface

/-- The index in a disjoint union of a base point of the first surface. -/
theorem componentIndex_sum_inl (S T : DecoratedSurface r) (i : Fin S.numComponentsB) :
    (S.sum T).componentIndex (Sum.inl (S.base i)) = Fin.castAdd T.numComponentsB i := by
  refine (S.sum T).componentIndex_eq ?_
  show S.sumBase T (Fin.castAdd _ i) ∈ _
  rw [sumBase_castAdd]
  exact mem_connectedComponent

/-- The index in a disjoint union of a base point of the second surface. -/
theorem componentIndex_sum_inr (S T : DecoratedSurface r) (i : Fin T.numComponentsB) :
    (S.sum T).componentIndex (Sum.inr (T.base i)) = Fin.natAdd S.numComponentsB i := by
  refine (S.sum T).componentIndex_eq ?_
  show S.sumBase T (Fin.natAdd _ i) ∈ _
  rw [sumBase_natAdd]
  exact mem_connectedComponent

end DecoratedSurface

namespace DecoratedCobordism

variable [NeZero r] {S₁ S₁' S₂ S₂' : DecoratedSurface r}

/-- **Degree shifts of disjoint unions.**  A shift of a disjoint union by a pair of functions is a
disjoint union of the shifts by the two functions. -/
theorem IsDisjointUnion.degreeShift_append {M₁ : DecoratedCobordism S₁ S₁'}
    {M₂ : DecoratedCobordism S₂ S₂'} {X : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')}
    (hX : M₁.IsDisjointUnion M₂ X)
    (φ₁ : Fin S₁'.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (φ₂ : Fin S₂'.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (M₁.degreeShift φ₁).IsDisjointUnion (M₂.degreeShift φ₂)
      (X.degreeShift (Fin.append φ₁ φ₂)) := by
  obtain ⟨ψ, hψ, hf₁, hf₂, ⟨a, ha, hav, hac⟩, ⟨b, hb, hbv, hbc⟩, hw⟩ := hX
  refine ⟨ψ, hψ, hf₁, hf₂, ⟨a, ha, hav, ?_⟩, ⟨b, hb, hbv, ?_⟩, hw⟩
  · show relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 a ha
        (X.cohomologyClass + X.shiftClass _) =
      M₁.cohomologyClass + M₁.shiftClass φ₁
    rw [map_add, hac]
    unfold shiftClass
    rw [relativeCohomology.map_coboundaryClass ℤ M₁.graph.eq_of_joined_basePoints]
    refine congrArg _ (relativeCohomology.coboundaryClass_congr ℤ _ ?_)
    rintro x (⟨y, -, hx⟩ | ⟨_, ⟨j, rfl⟩, hx⟩)
    · refine (X.outFunction_inEnd (y := Sum.inl y) _ ?_).trans (M₁.outFunction_inEnd φ₁ hx).symm
      rw [hav, ← hx]
      exact (hψ.apply_inEnd (Sum.inl y)).symm
    · refine (X.outFunction_outEnd (y := Sum.inl (S₁'.base j)) _ ?_).trans ?_
      · rw [hav, ← hx]
        exact (hψ.apply_outEnd (Sum.inl (S₁'.base j))).symm
      · rw [DecoratedSurface.componentIndex_sum_inl, M₁.outFunction_outEnd φ₁ hx,
          DecoratedSurface.componentIndex_base]
        exact Fin.append_left φ₁ φ₂ j
  · show relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 b hb
        (X.cohomologyClass + X.shiftClass _) =
      M₂.cohomologyClass + M₂.shiftClass φ₂
    rw [map_add, hbc]
    unfold shiftClass
    rw [relativeCohomology.map_coboundaryClass ℤ M₂.graph.eq_of_joined_basePoints]
    refine congrArg _ (relativeCohomology.coboundaryClass_congr ℤ _ ?_)
    rintro x (⟨y, -, hx⟩ | ⟨_, ⟨j, rfl⟩, hx⟩)
    · refine (X.outFunction_inEnd (y := Sum.inr y) _ ?_).trans (M₂.outFunction_inEnd φ₂ hx).symm
      rw [hbv, ← hx]
      exact (hψ.apply_inEnd (Sum.inr y)).symm
    · refine (X.outFunction_outEnd (y := Sum.inr (S₂'.base j)) _ ?_).trans ?_
      · rw [hbv, ← hx]
        exact (hψ.apply_outEnd (Sum.inr (S₂'.base j))).symm
      · rw [DecoratedSurface.componentIndex_sum_inr, M₂.outFunction_outEnd φ₂ hx,
          DecoratedSurface.componentIndex_base]
        exact Fin.append_right φ₁ φ₂ j

end DecoratedCobordism

end CGP
