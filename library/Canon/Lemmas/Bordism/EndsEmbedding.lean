/-
The two ends of a collared bordism embed the disjoint union of the ends onto the boundary.
-/
import Canon.Bordism.Cylinder
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# The ends of a collared bordism as an embedding of the disjoint union

For a collared oriented bordism `W` from `M` to `N` the two ends `x ↦ W.inCollar (0, x)` and
`y ↦ W.outCollar (0, y)` together map the disjoint union of `M` and `N` into `W`.  This map is a
smooth closed embedding with injective differentials, and its image is the boundary of `W`.
For the cylinder over `M` the identity onto the product manifold `M × [0, 1]` carries the two
ends to the bottom and to the top.

## Main definitions

* `BordismB.cylinderDiffeomorphSwap M`: the identity map from the carrier of the cylinder over `M`
  to the product manifold `M × [0, 1]`, segment last, as a diffeomorphism.

## Main results

* `BordismB.contMDiff_inEnd`, `BordismB.injective_mfderiv_inEnd` and the same for the outgoing
  end: the ends of a bordism are smooth with injective differentials.
* `BordismB.isClosedEmbedding_sumElim_ends`, `BordismB.contMDiff_sumElim_ends`,
  `BordismB.injective_mfderiv_sumElim_ends`, `BordismB.range_sumElim_ends`: the two ends together
  are a smooth closed embedding of the disjoint union with injective differentials, onto the
  boundary.
* `BordismB.cylinderDiffeomorphSwap_inEnd`, `BordismB.cylinderDiffeomorphSwap_outEnd`: the ends
  of the cylinder are `M × {0}` and `M × {1}`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N)

/-- The inclusion of the incoming end of a bordism is smooth. -/
theorem contMDiff_inEnd : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ W.inEnd :=
  W.isLocalDiffeomorph_inCollar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- The inclusion of the outgoing end of a bordism is smooth. -/
theorem contMDiff_outEnd : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ W.outEnd :=
  W.isLocalDiffeomorph_outCollar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- A local diffeomorphism of `[0, ∞) × Y` restricted to the slice `{0} × Y` has injective
differentials. -/
theorem injective_mfderiv_comp_prodMk_zero {Y A : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y] [IsManifold (𝓡 m) ∞ Y] [TopologicalSpace A]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) A] [IsManifold (𝓡∂ (m + 1)) ∞ A]
    {c : EuclideanHalfSpace 1 × Y → A}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (x : Y) :
    Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) (fun y : Y => c (Manifold.halfLineMk 0, y)) x) := by
  have hιs : ContMDiff (𝓡 m) ((𝓡∂ 1).prod (𝓡 m)) ∞
      (fun y : Y => (Manifold.halfLineMk 0, y)) :=
    contMDiff_const.prodMk contMDiff_id
  have hι : MDifferentiableAt (𝓡 m) ((𝓡∂ 1).prod (𝓡 m))
      (fun y : Y => (Manifold.halfLineMk 0, y)) x :=
    (hιs.mdifferentiable (by simp)) x
  have hcd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (Manifold.halfLineMk 0, x) :=
    (hc.contMDiff.mdifferentiable (by simp)) _
  have hd : mfderiv (𝓡 m) (𝓡∂ (m + 1)) (fun y : Y => c (Manifold.halfLineMk 0, y)) x =
      (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (Manifold.halfLineMk 0, x)).comp
        (mfderiv (𝓡 m) ((𝓡∂ 1).prod (𝓡 m)) (fun y : Y => (Manifold.halfLineMk 0, y)) x) :=
    mfderiv_comp x hcd hι
  rw [hd]
  have h1 : Injective
      (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (Manifold.halfLineMk 0, x)) := by
    rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe
      (hc (Manifold.halfLineMk 0, x)) (by simp)]
    exact ContinuousLinearEquiv.injective _
  have h2 : Injective
      (mfderiv (𝓡 m) ((𝓡∂ 1).prod (𝓡 m)) (fun y : Y => (Manifold.halfLineMk 0, y)) x) := by
    rw [mfderiv_prod_right]
    intro v w hvw
    exact (Prod.mk.inj hvw).2
  exact h1.comp h2

/-- The inclusion of the incoming end of a bordism has injective differentials. -/
theorem injective_mfderiv_inEnd (x : M.carrier) :
    Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) W.inEnd x) :=
  injective_mfderiv_comp_prodMk_zero W.isLocalDiffeomorph_inCollar x

/-- The inclusion of the outgoing end of a bordism has injective differentials. -/
theorem injective_mfderiv_outEnd (y : N.carrier) :
    Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) W.outEnd y) :=
  injective_mfderiv_comp_prodMk_zero W.isLocalDiffeomorph_outCollar y

/-- The two ends of a bordism together are a closed embedding of the disjoint union of the
ends. -/
theorem isClosedEmbedding_sumElim_ends :
    Topology.IsClosedEmbedding (Sum.elim W.inEnd W.outEnd) :=
  (W.inEnd.continuous.sumElim W.outEnd.continuous).isClosedEmbedding
    (W.isClosedEmbedding_inCollar_zero.injective.sumElim
      W.isClosedEmbedding_outCollar_zero.injective fun _ _ => W.inCollar_ne_outCollar _ _)

/-- The two ends of a bordism together are a smooth map of the disjoint union of the ends. -/
theorem contMDiff_sumElim_ends :
    ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ (Sum.elim W.inEnd W.outEnd) :=
  W.contMDiff_inEnd.sumElim W.contMDiff_outEnd

/-- The two ends of a bordism together have injective differentials. -/
theorem injective_mfderiv_sumElim_ends (y : M.carrier ⊕ N.carrier) :
    Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) (Sum.elim W.inEnd W.outEnd) y) := by
  rcases y with x | y
  · rw [← Manifold.mfderiv_comp_inl]
    exact W.injective_mfderiv_inEnd x
  · rw [← Manifold.mfderiv_comp_inr]
    exact W.injective_mfderiv_outEnd y

/-- The image of the two ends of a bordism is its boundary. -/
theorem range_sumElim_ends :
    range (Sum.elim W.inEnd W.outEnd) = (𝓡∂ (m + 1)).boundary W.carrier := by
  rw [Set.Sum.elim_range, W.boundary_eq, W.image_inCollar_zero, W.image_outCollar_zero]
  rfl

/-- The identity map from the carrier of the cylinder over `M` to the product manifold
`M × [0, 1]`, with the segment as second factor, as a diffeomorphism. -/
def cylinderDiffeomorphSwap (M : ClosedOrientedManifold m) :
    (cylinder M).carrier ≃ₘ⟮𝓡∂ (m + 1), (𝓡 m).prod (𝓡∂ 1)⟯ M.carrier × Icc (0 : ℝ) 1 :=
  (cylinderDiffeomorph M).trans (Diffeomorph.prodComm (𝓡∂ 1) (𝓡 m) (Icc (0 : ℝ) 1) M.carrier ∞)

/-- The diffeomorphism of the cylinder over `M` onto `M × [0, 1]` carries the incoming end to
`M × {0}`. -/
theorem cylinderDiffeomorphSwap_inEnd (M : ClosedOrientedManifold m) (y : M.carrier) :
    cylinderDiffeomorphSwap M ((cylinder M).inEnd y) = (y, ⊥) := by
  show ((cylinderInCollar M.carrier (Manifold.halfLineMk 0, y)).2,
    (cylinderInCollar M.carrier (Manifold.halfLineMk 0, y)).1) = (y, ⊥)
  refine Prod.ext rfl (Subtype.ext ?_)
  simp [cylinderInCollar, collarProfile]

/-- The diffeomorphism of the cylinder over `M` onto `M × [0, 1]` carries the outgoing end to
`M × {1}`. -/
theorem cylinderDiffeomorphSwap_outEnd (M : ClosedOrientedManifold m) (y : M.carrier) :
    cylinderDiffeomorphSwap M ((cylinder M).outEnd y) = (y, ⊤) := by
  show ((cylinderOutCollar M.carrier (Manifold.halfLineMk 0, y)).2,
    (cylinderOutCollar M.carrier (Manifold.halfLineMk 0, y)).1) = (y, ⊤)
  refine Prod.ext rfl (Subtype.ext ?_)
  simp [cylinderOutCollar, collarProfile]

end BordismB
