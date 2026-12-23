import Canon.Lemmas.InfinityCat.TwistedArrow.InitialVertex
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexTerminal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SliceQuasicategory

/-!
# The twisted arrows into an object have an initial one

In a quasicategory the twisted arrows with a fixed target `c` have the identity of `c` as
strongly initial vertex: the slice over `c` is right fibred over the quasicategory and its
identity vertex is strongly final, as the slice contracts onto it.

See more: Lurie, *Higher algebra*, Proposition 5.2.1.10.

## Main results

* `SSet.overVertex.isStronglyFinal_idVertex`.
* `SSet.TwistedArrow.isStronglyInitial_of_isPullback`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet

variable {X : SSet.{u}} [Quasicategory X]

/-- The degenerate edge is a strongly final vertex of the slice over a vertex. -/
theorem overVertex.isStronglyFinal_idVertex (x : X _⦋0⦌) :
    InfinityCat.IsStronglyFinal (overVertex.idVertex x) := by
  have := quasicategory_overVertex x
  refine InfinityCat.isStronglyFinal_of_contraction (overVertex.collapse x) ?_ ?_ ?_
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun w => Subtype.ext ?_
    change X.map _ w.1 = w.1
    refine (congrArg (fun f => X.map (Quiver.Hom.op f) w.1) ?_).trans (X.map_id_apply _ _)
    ext i : 3
    induction i using Fin.lastCases with
    | last => exact overVertex.collapseExtend_last _
    | cast i => exact (overVertex.collapseExtend_castSucc _ i).trans (if_pos rfl)
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun w => ?_
    refine (overVertex.collapse_app_one x w
      (stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋1⦌ 1)) fun _ => rfl).trans ?_
    rfl
  · refine ⟨(Edge.InvStruct.invStructId (overVertex.idVertex x)).ofEq ?_⟩
    rw [Edge.id_edge]
    refine Subtype.ext ?_
    change X.map _ (X.map _ x) = X.map _ (X.map _ (X.map _ x))
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
    exact congrArg (fun g => X.map g x)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- Among the twisted arrows of a quasicategory with target `c` the identity of `c` is strongly
initial. -/
theorem TwistedArrow.isStronglyInitial_of_isPullback {Z : SSet.{u}} {c : X _⦋0⦌}
    {i : Z ⟶ edgewiseSubdivision.obj X} {t : Z ⟶ Δ[0]}
    (h : IsPullback i t (X.twistedDiagonal ≫ snd _ _) (SSet.const c))
    {v : Z _⦋0⦌} (hv : i.app _ v = TwistedArrow.idArrow c) :
    InfinityCat.IsStronglyInitial v := by
  have hr : InfinityCat.IsRightFibration (overVertex.forget c) := fun n k hk σ₀ τ w => by
    have := isRightFibration_overVertex_forget c n k hk
    have sq : CommSq σ₀ Λ[n + 1, k].ι (overVertex.forget c) τ := ⟨w⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  rw [← overVertex.forget_idVertex c] at h hv
  exact TwistedArrow.isStronglyInitial_idArrow hr (overVertex.isStronglyFinal_idVertex c) h hv

end SSet
