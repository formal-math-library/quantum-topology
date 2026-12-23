/-
Connected two-dimensional bordisms are surfaces of finite type.
-/
import Canon.Lemmas.Bordism.SurfaceTypeStep

/-!
# The type of a connected bordism

A two-dimensional oriented bordism has components of finite type, so it has one type if it is
connected.

## Main results

* `BordismB.exists_isOfType_of_connectedSpace`: a connected space homeomorphic to a
  two-dimensional bordism is a surface of finite type without puncture.
-/

open Set

namespace BordismB

/-- **A connected oriented smooth surface with boundary circles is standard.**  A connected
space homeomorphic to a two-dimensional bordism is a compact orientable surface of finite type:
of some genus, with some number of boundary circles and no puncture. -/
theorem exists_isOfType_of_connectedSpace {M N : ClosedOrientedManifold 1} (W : BordismB M N)
    {F : Type*} [TopologicalSpace F] [ConnectedSpace F] (e : W.carrier ≃ₜ F) :
    ∃ g n' : ℕ, Surface.IsOfType F g n' 0 := by
  have : ConnectedSpace W.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨y⟩ : Nonempty F := inferInstance
  have hfib : (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (e.symm y)} :
      Set W.carrier) = univ := eq_univ_of_forall fun z => Subsingleton.elim _ _
  exact ⟨_, _, ((isTyped W (ConnectedComponents.mk (e.symm y))).of_homeomorph
    ((Homeomorph.setCongr hfib).trans (Homeomorph.Set.univ W.carrier))).of_homeomorph e⟩

end BordismB
