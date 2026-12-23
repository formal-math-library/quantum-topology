/-
Incoming shifts of disjoint unions of decorated cobordisms.
-/
import Canon.Lemmas.CGP.DegreeShiftUnion

/-!
# Incoming shifts of disjoint unions

The incoming shift of a disjoint union by a pair of functions on the components of the incoming
ends is a disjoint union of the incoming shifts of the two pieces, and the shift by `0` changes
nothing.  So a degree cylinder beside an identity cylinder is again a degree cylinder.

## Main results

* `CGP.DecoratedCobordism.inShift_zero`: the shift by `0`.
* `CGP.DecoratedCobordism.IsDisjointUnion.inShift_append`: incoming shifts of disjoint unions.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB Set

noncomputable section

namespace CGP.DecoratedCobordism

variable {r : ℕ} [NeZero r] {S₁ S₁' S₂ S₂' : DecoratedSurface r}

/-- The incoming shift by `0` changes nothing. -/
theorem inShift_zero (N : DecoratedCobordism S₁ S₁') : N.inShift 0 = N := by
  refine N.addClass_eq_self _ _ _ (relativeCohomology.coboundaryClass_eq_zero ℤ _ fun x y _ => ?_)
  simp [inFunction]

/-- **Incoming shifts of disjoint unions.**  An incoming shift of a disjoint union by a pair of
functions is a disjoint union of the incoming shifts by the two functions. -/
theorem IsDisjointUnion.inShift_append {M₁ : DecoratedCobordism S₁ S₁'}
    {M₂ : DecoratedCobordism S₂ S₂'} {X : DecoratedCobordism (S₁.sum S₂) (S₁'.sum S₂')}
    (hX : M₁.IsDisjointUnion M₂ X)
    (φ₁ : Fin S₁.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (φ₂ : Fin S₂.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (M₁.inShift φ₁).IsDisjointUnion (M₂.inShift φ₂) (X.inShift (Fin.append φ₁ φ₂)) := by
  obtain ⟨ψ, hψ, hf₁, hf₂, ⟨a, ha, hav, hac⟩, ⟨b, hb, hbv, hbc⟩, hw⟩ := hX
  refine ⟨ψ, hψ, hf₁, hf₂, ⟨a, ha, hav, ?_⟩, ⟨b, hb, hbv, ?_⟩, hw⟩
  · show relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 a ha (X.cohomologyClass +
      relativeCohomology.coboundaryClass ℤ X.graph.eq_of_joined_basePoints _) =
      M₁.cohomologyClass + relativeCohomology.coboundaryClass ℤ M₁.graph.eq_of_joined_basePoints _
    rw [map_add, hac, relativeCohomology.map_coboundaryClass ℤ M₁.graph.eq_of_joined_basePoints]
    refine congrArg _ (relativeCohomology.coboundaryClass_congr ℤ _ ?_)
    rintro x (⟨_, ⟨j, rfl⟩, hx⟩ | ⟨y, -, hx⟩)
    · refine (X.inFunction_inEnd _ (y := Sum.inl (S₁.base j)) ?_).trans ?_
      · rw [hav, ← hx]
        exact (hψ.apply_inEnd (Sum.inl (S₁.base j))).symm
      · rw [DecoratedSurface.componentIndex_sum_inl, M₁.inFunction_inEnd φ₁ hx,
          DecoratedSurface.componentIndex_base]
        exact Fin.append_left φ₁ φ₂ j
    · refine (X.inFunction_outEnd _ (y := Sum.inl y) ?_).trans (M₁.inFunction_outEnd φ₁ hx).symm
      rw [hav, ← hx]
      exact (hψ.apply_outEnd (Sum.inl y)).symm
  · show relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 b hb (X.cohomologyClass +
      relativeCohomology.coboundaryClass ℤ X.graph.eq_of_joined_basePoints _) =
      M₂.cohomologyClass + relativeCohomology.coboundaryClass ℤ M₂.graph.eq_of_joined_basePoints _
    rw [map_add, hbc, relativeCohomology.map_coboundaryClass ℤ M₂.graph.eq_of_joined_basePoints]
    refine congrArg _ (relativeCohomology.coboundaryClass_congr ℤ _ ?_)
    rintro x (⟨_, ⟨j, rfl⟩, hx⟩ | ⟨y, -, hx⟩)
    · refine (X.inFunction_inEnd _ (y := Sum.inr (S₂.base j)) ?_).trans ?_
      · rw [hbv, ← hx]
        exact (hψ.apply_inEnd (Sum.inr (S₂.base j))).symm
      · rw [DecoratedSurface.componentIndex_sum_inr, M₂.inFunction_inEnd φ₂ hx,
          DecoratedSurface.componentIndex_base]
        exact Fin.append_right φ₁ φ₂ j
    · refine (X.inFunction_outEnd _ (y := Sum.inr y) ?_).trans (M₂.inFunction_outEnd φ₂ hx).symm
      rw [hbv, ← hx]
      exact (hψ.apply_outEnd (Sum.inr y)).symm

end CGP.DecoratedCobordism

end
