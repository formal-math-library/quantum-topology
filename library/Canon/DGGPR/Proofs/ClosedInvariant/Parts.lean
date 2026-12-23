/-
The clopen parts of admissible closed decorated cobordisms.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.Exists
import Canon.Lemmas.DGGPR.Parts

/-!
# Parts of closed decorated cobordisms

A part of a closed admissible decorated cobordism is admissible, and its embedding has a local
inverse.

## Main results

* `DGGPR.DecoratedCobordism.IsPart.invFun_spec`: the inverse of the embedding.
* `DGGPR.DecoratedCobordism.IsPart.isAdmissible`: parts of admissible cobordisms.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory Set Filter Function

noncomputable section

universe v u

namespace DGGPR.DecoratedCobordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}

/-- The inverse of a part is a local diffeomorphism that preserves orientations. -/
theorem IsPart.invFun_spec
    {P : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    {j : P.toBordismB.carrier → X.toBordismB.carrier} [Nonempty P.toBordismB.carrier]
    (h : X.IsPart P j) {w : X.toBordismB.carrier} (hw : w ∈ range j) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (invFun j) w ∧
      X.toBordismB.orientation.PreservesAt P.toBordismB.orientation (invFun j) w := by
  obtain ⟨z, rfl⟩ := hw
  have he : invFun j ∘ j = id := funext fun u => leftInverse_invFun h.injective u
  have hl := (h.isLocalDiffeomorph z).of_comp_right
    (((Diffeomorph.refl (𝓡∂ (2 + 1)) P.toBordismB.carrier ∞).isLocalDiffeomorph z)
      |>.congr_of_eventuallyEq (Eventually.of_forall (congrFun he)))
  exact ⟨hl, Manifold.Orientation.PreservesAt.of_comp_right (h.preserves z)
    (he ▸ P.toBordismB.orientation.preservesAt_id z) (hl.mdifferentiableAt (by simp))
    (h.isLocalDiffeomorph.mdifferentiable (by simp) z)⟩

/-- A part of an admissible closed cobordism is admissible. -/
theorem IsPart.isAdmissible (hX : X.IsAdmissible)
    {P : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    {j : P.toBordismB.carrier → X.toBordismB.carrier} (h : X.IsPart P j) : P.IsAdmissible := by
  refine P.isAdmissible_iff.2 fun x _ => ?_
  have hj := h.isLocalDiffeomorph.contMDiff.continuous
  have hr : IsClopen (range j) :=
    ⟨(isCompact_range hj).isClosed, h.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.isOpen_range⟩
  have hcc : connectedComponent (j x) ⊆ range j :=
    hr.connectedComponent_subset (mem_range_self x)
  obtain ⟨z, hz, hc, hP⟩ := X.isAdmissible_iff.1 hX (j x)
    (disjoint_right.2 fun _ ⟨p, _⟩ => isEmptyElim p)
  obtain ⟨z₀, hz₀, rfl⟩ := (congrArg Prod.fst h.figure).subset
    (show z ∈ (X.graph.figure.part (range j)).1 from ⟨hz, hcc hc⟩)
  refine ⟨z₀, hz₀, ?_, hP⟩
  exact (isPreconnected_connectedComponent.preimage_of_isOpenMap h.injective
    h.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap hcc).subset_connectedComponent
      mem_connectedComponent hc

end DGGPR.DecoratedCobordism

end
