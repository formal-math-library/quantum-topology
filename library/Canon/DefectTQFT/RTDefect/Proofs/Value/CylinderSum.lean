/-
The cylinder over a disjoint union.
-/
import Canon.Bordism.Monoidal

/-!
# The cylinder over a disjoint union

The cylinders over two closed oriented manifolds are together the cylinder over their disjoint
union: the point `(u, x)` of either cylinder is the point `(u, x)` of the new one.

## Main definitions and results

* `FurtherNotions.RTDefect.cylinderSum`: the diffeomorphism.
* `FurtherNotions.RTDefect.cylinderSum_inCollar`, `FurtherNotions.RTDefect.cylinderSum_outCollar`: it
  respects the collars.
* `FurtherNotions.RTDefect.preserves_cylinderSum`: it preserves the orientations.
-/

open Set Function Manifold BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RTDefect

variable {m : ℕ} (M N : ClosedOrientedManifold m)

/-- The disjoint union of the cylinders over `M` and `N` is the cylinder over their disjoint
union. -/
def cylinderSum : ((cylinder M).sum (cylinder N)).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯
    (cylinder (M.sum N)).carrier :=
  (Diffeomorph.sumCongrModel (cylinderDiffeomorph M) (cylinderDiffeomorph N)).trans
    ((Diffeomorph.prodSumDistrib (𝓡 m) (𝓡∂ 1) M.carrier N.carrier (Icc (0 : ℝ) 1) ∞).symm.trans
      (cylinderDiffeomorph (M.sum N)).symm)

/-- A point of the first cylinder keeps its height and its place. -/
theorem cylinderSum_inl (c : (cylinder M).carrier) : cylinderSum M N (Sum.inl c) =
    (cylinderDiffeomorph (M.sum N)).symm
      ((cylinderDiffeomorph M c).1, Sum.inl (cylinderDiffeomorph M c).2) := rfl

/-- A point of the second cylinder keeps its height and its place. -/
theorem cylinderSum_inr (c : (cylinder N).carrier) : cylinderSum M N (Sum.inr c) =
    (cylinderDiffeomorph (M.sum N)).symm
      ((cylinderDiffeomorph N c).1, Sum.inr (cylinderDiffeomorph N c).2) := rfl

/-- The collars of the incoming ends agree. -/
theorem cylinderSum_inCollar (q : EuclideanHalfSpace 1 × (M.sum N).carrier) :
    cylinderSum M N (((cylinder M).sum (cylinder N)).inCollar q) =
      (cylinder (M.sum N)).inCollar q := by
  obtain ⟨t, x | x⟩ := q <;> rfl

/-- The collars of the outgoing ends agree. -/
theorem cylinderSum_outCollar (q : EuclideanHalfSpace 1 × (M.sum N).carrier) :
    cylinderSum M N (((cylinder M).sum (cylinder N)).outCollar q) =
      (cylinder (M.sum N)).outCollar q := by
  obtain ⟨t, x | x⟩ := q <;> rfl

/-- The comparison with the cylinder over a disjoint union preserves the orientations. -/
theorem preserves_cylinderSum : ((cylinder M).sum (cylinder N)).orientation.Preserves
    (cylinder (M.sum N)).orientation (cylinderSum M N) := by
  have key : ∀ {P : ClosedOrientedManifold m} {i : P.carrier → (M.sum N).carrier}
      (hi : P.orientation.Preserves (M.sum N).orientation i) (hd : MDifferentiable (𝓡 m) (𝓡 m) i),
      (cylinder P).orientation.Preserves (cylinder (M.sum N)).orientation
        ((cylinderDiffeomorph (M.sum N)).symm ∘ Prod.map id i ∘ cylinderDiffeomorph P) := by
    intro P i hi hd c
    have hp := (Orientation.Preserves.id (Orientation.icc 0 1)).prodMap hi mdifferentiable_id hd
    exact (preserves_cylinderDiffeomorph_symm (M.sum N) _).comp
      ((hp _).comp (preserves_cylinderDiffeomorph P c) ((mdifferentiable_id.prodMap hd) _)
        ((cylinderDiffeomorph P).mdifferentiable (by simp) c))
      ((cylinderDiffeomorph (M.sum N)).symm.mdifferentiable (by simp) _)
      (((mdifferentiable_id.prodMap hd) _).comp c
        ((cylinderDiffeomorph P).mdifferentiable (by simp) c))
  exact (Orientation.preserves_sum_iff _ _ _ _).2
    ⟨key (Orientation.preserves_inl M.orientation N.orientation)
      (ContMDiff.inl.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)),
      key (Orientation.preserves_inr M.orientation N.orientation)
        (ContMDiff.inr.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0))⟩

end FurtherNotions.RTDefect

end
