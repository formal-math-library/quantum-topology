import Canon.CobordismLow.DimensionOne.Proofs.Evaluation
import Canon.CobordismProgram.Collapse.Proofs.PointImage

/-!
# The base case of the collapse

Vertices of one component generate a diagram up to group-local maps together.  So over a
contractible set with a section the collapse is group-local as soon as the plane with the value
of a frame generates the loops over that set.

## Main results

* `CobordismProgram.Collapse.isGroupLocal_elementMap_of_π₀_mk_eq`
* `CobordismProgram.Collapse.isGroupLocal_bordismToLoops_of_frameVertex`
-/

open CategoryTheory Simplicial Opposite Bundle Canon.Bordism HigherCat CobordismLow
open CobordismLow.Slices (elementMap)
open CobordismProgram.Excision (IsGroupLocal realisedSub)

noncomputable section

namespace CobordismProgram.Collapse

/-- Vertices of one component generate together. -/
theorem isGroupLocal_elementMap_of_π₀_mk_eq {N : ℕ} {F : Local.Diagram N} {i : Local.Index N}
    {x y : (F.obj i) _⦋0⦌} (h : SSet.π₀.mk x = SSet.π₀.mk y) (hx : IsGroupLocal (elementMap x)) :
    IsGroupLocal (elementMap y) := fun C hC ↦
  (CobordismGeneral.Slices.isWeakEquivalence_evalAt_iff_precomp y).1
    (((CobordismGeneral.Slices.isWeakEquivalence_evalAt_iff_precomp x).2 (hx C hC)
      ).of_homotopyClass_eq (DimensionOne.evalAt_eq_of_π₀_mk_eq i h))

variable {d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- Over a contractible set with a section the collapse is group-local when the plane with the
value of a frame over the set generates the loops there. -/
theorem isGroupLocal_bordismToLoops_of_frameVertex
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin d) ℝ)
      (⟨OrthonormalFrameB.proj, OrthonormalFrameB.continuous_proj⟩ : C(Frames θ, X)))
    {S : Set X} [ContractibleSpace S]
    (hsec : ∃ s : S → Frames θ, Continuous s ∧ ∀ x, (s x).proj = x) {p₀ : Frames θ}
    (hp : p₀.proj ∈ S) (hgen : IsGroupLocal (elementMap (frameVertex p₀ hp))) :
    IsGroupLocal (Local.Sub.restrictMap (bordismToLoops θ) _ _ (mapsInto_bordismToLoops θ S)) :=
  Excision.IsGroupLocal.of_elementMap _ _
    (Excision.isGroupLocal_elementMap_pointOver
      (⟨OrthonormalFrameB.proj, OrthonormalFrameB.continuous_proj⟩ : C(Frames θ, X))
      (fun _ _ ↦ rfl) hp h hsec)
    (isGroupLocal_elementMap_of_π₀_mk_eq (π₀_mk_bordismToLoops_pointOver p₀ hp).symm hgen)

end CobordismProgram.Collapse
