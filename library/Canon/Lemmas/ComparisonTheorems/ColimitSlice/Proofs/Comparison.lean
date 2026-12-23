import Canon.InfinityCat.Colimit.JoinSlice
import Canon.Lemmas.ComparisonTheorems.ColimitSlice.Proofs.SliceUnderIso

/-!
# The comparison of the slices as the collapse of the slim slice

The natural map from the slice `C_{p/}` under a diagram `p : K ⟶ C` to the alternative slice is the
isomorphism with the slim slice followed by the collapse of the slim slice.

## Main results

* `ComparisonTheorems.ColimitSlice.toSlim_comp_collapseMap`: the equality.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat Opposite

namespace ComparisonTheorems.ColimitSlice

variable {K C : SSet.{u}}

/-- The two descriptions of the operator `[m] ⟶ [m] ⋆ [n]` of a pair of operators agree. -/
theorem relativeJoin_collapse_eq {a : SimplexCategory} {n : ℕ} (s : a ⟶ ⦋n⦌) (t : a ⟶ ⦋1⦌) :
    Canon.RelativeJoin.collapse s t = collapse s t := by
  refine Canon.RelativeJoin.hom_ext fun i ↦ ite_congr rfl (fun _ ↦ ?_) fun _ ↦ ?_
  · exact congrArg (fun φ ↦ φ.toOrderHom i) (leftIncl_eq n a)
  · exact congrArg (fun φ ↦ φ.toOrderHom (s.toOrderHom i)) (rightIncl_eq n a)

/-- **The comparison map is the isomorphism with the slim slice followed by its collapse.** -/
theorem toSlim_comp_collapseMap (p : K ⟶ C) :
    toSlim p ≫ slimSlice.collapseMap p = comparison p := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun η ↦ ?_
  refine Subtype.ext (Prod.ext ?_ rfl)
  refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_
  exact congrArg (fun φ ↦ C.map φ (onJoin η q.1.1))
    (congrArg Quiver.Hom.op (relativeJoin_collapse_eq _ _))

end ComparisonTheorems.ColimitSlice
