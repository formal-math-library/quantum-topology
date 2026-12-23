/-
Relative tensor products at collar-gluings give colimit cocones of preimages.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Gaps.RelativeTensor
import Canon.FactorizationHomology.SurfacePreimage

/-!
# The colimit of the preimages at a collar-gluing

If the cocone of the preimages exhibits a relative tensor product, then every cocone in the
underlying infinity-category over it is a colimit cocone on the subsets that contain both end
points.

## Main results

* `FactorizationHomology.Bridge.isColimitCocone_containsEnds_of_lift`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

/-- A cocone in the underlying infinity-category over one that exhibits a relative tensor product
is a colimit cocone on the subsets that contain both end points. -/
theorem isColimitCocone_containsEnds_of_lift {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    {B : (IntervalOp.{u} Set.univ).1 ⟶ V}
    {T : (IntervalOp.{u} (Set.Icc (-1 : ℝ) 1)).1 ⟶ V}
    {c : nerve (IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ V}
    (hc : IsRelativeTensorProduct q B T c)
    {k : nerve (IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶
      (underlying q : SSet.{u + 1})} {x : (underlying q : SSet.{u + 1}) _⦋0⦌}
    (hk : k ≫ (underlying q).ι = c) (hx : ι₁ ≫ k = SSet.const x) :
    IsColimitCocone (nerveMap IntervalOp.Disc.containsEnds.ι ▷ Δ[1] ≫ k) x := by
  obtain ⟨k', x', hk', hx', hcol⟩ := isColimitCocone_containsEnds_of_isRelativeTensorProduct hc
  obtain rfl : k = k' := (cancel_mono (underlying q).ι).1 (hk.trans hk'.symm)
  have e := congrArg (fun g ↦ g.app (Opposite.op ⦋0⦌)
    (nerveEquiv.symm (show (IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1) : Type (u + 1)) from
      ⟨⟨_, IntervalOp.isDiscLike_empty _⟩⟩))) (hx.symm.trans hx')
  simp only [SSet.const_app, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply] at e
  exact (show x = x' from e) ▸ hcol

end FactorizationHomology.Bridge

end
