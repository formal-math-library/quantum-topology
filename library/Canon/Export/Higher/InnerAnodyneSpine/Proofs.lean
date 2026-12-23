import Canon.Bridge.Proofs.Export.Higher.InnerAnodyneSpine
import Canon.Export.Higher.InnerAnodyneSpine.Statements

/-!
# Proof that two consecutive faces are inner anodyne in their simplex
-/

universe u

open CategoryTheory Simplicial

namespace Export

/-- The union of an initial and a final face of a simplex is inner anodyne in it.

Route: the induction of `Canon.SimplicialSpace.innerAnodyne_spine` (filling one facet at a time),
run for any class with the closure properties of the text (`Higher.mem_facets`); inner anodyne
extensions form one such class; the faces meet by `SSet.stdSimplex.face_inter_face`. -/
theorem innerAnodyne_initialFace_sup_finalFace_proved (m l : ℕ) :
    let v : Fin (m + l + 1) := ⟨m,
      Decidable.byContradiction fun h ↦ innerAnodyne_initialFace_sup_finalFace._proof_1 m l h⟩
    (SSet.stdSimplex.face.{u} (Finset.Iic v) ⊓ SSet.stdSimplex.face (Finset.Ici v) =
        SSet.stdSimplex.face {v}) ∧
      SSet.innerAnodyneExtensions
        (SSet.stdSimplex.face.{u} (Finset.Iic v) ⊔ SSet.stdSimplex.face (Finset.Ici v)).ι ∧
      innerHornSaturation
        (SSet.stdSimplex.face.{u} (Finset.Iic v) ⊔ SSet.stdSimplex.face (Finset.Ici v)).ι := by
  intro v
  refine ⟨?_, Higher.mem_initialFace_sup_finalFace _ ?_ v, ?_⟩
  rotate_left 2
  · intro W _ _ _ hW
    exact Higher.mem_initialFace_sup_finalFace W hW v
  · rw [SSet.stdSimplex.face_inter_face]
    refine congrArg SSet.stdSimplex.face (Finset.ext fun x ↦ ?_)
    simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_Iic, Finset.mem_Ici,
      Finset.mem_singleton]
    exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩
  · intro _ _ g hg
    exact MorphismProperty.le_llp_rlp _ g hg

end Export
