/-
The empty link of the 3-sphere and the surgery on it.
-/
import Canon.Manifold3.SurgeryMap
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# The empty link of the 3-sphere

* `CGP.emptyLink`, `CGP.emptyTube`: the empty link of the 3-sphere and its tube.
* `CGP.isSurgeryMap_id_emptyTube`: surgery on the empty link is the 3-sphere, through the
  identity.

This file contains lemmas and the auxiliary objects they are about.
-/

open Set Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace CGP

/-- The empty link of the 3-sphere. -/
def emptyLink : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0 where
  toFun i := i.elim0
  contMDiff' i := i.elim0
  periodic' i := i.elim0
  mfderiv_ne_zero' i := i.elim0
  injective' i := i.elim0

/-- The tube of the empty link. -/
def emptyTube : Knot.Tube emptyLink where
  toFun i := i.elim0
  contMDiff' i := i.elim0
  periodic' i := i.elim0
  mfderiv_injective' i := i.elim0
  injective' i := i.elim0
  core' i := i.elim0

/-- Surgery on the empty link of the 3-sphere is the 3-sphere: the identity is a surgery map. -/
theorem isSurgeryMap_id_emptyTube :
    Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) emptyTube 0 1
      (Manifold.sphereOrientation 3) id := by
  have hmem : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, y ∈ emptyLink.complement :=
    fun y => by
      rw [Knot.Link.mem_complement]
      exact fun i => i.elim0
  refine ⟨inferInstance, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    ?_, ?_, ⟨(Manifold.sphereOrientation 3).restrictOpens emptyLink.complement,
      Manifold.Orientation.restrictOpens_preserves _ _,
      Manifold.Orientation.restrictOpens_preserves _ _⟩, fun i => i.elim0, fun i => i.elim0, ?_,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  · exact emptyLink.complement.isOpen.isOpenEmbedding_subtypeVal
  · exact contMDiff_subtype_val
  · ext m
    simp only [mem_union, mem_range, mem_univ, iff_true]
    exact Or.inl ⟨⟨m, hmem m⟩, rfl⟩

end CGP
