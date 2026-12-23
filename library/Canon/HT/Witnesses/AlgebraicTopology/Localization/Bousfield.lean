import Canon.AlgebraicTopology.Localization.Bousfield
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Analysis.InnerProductSpace.PiL2


open scoped Topology Topology.Homotopy

namespace HT.Witnesses.AlgebraicTopology.Localization.Bousfield

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module ℝ E] [ContinuousSMul ℝ E]

theorem genLoop_homotopic_of_vectorSpace {N : Type*} {x : E} (f g : Ω^ N E x) :
    GenLoop.Homotopic f g :=
  ⟨{ toHomotopy := ContinuousMap.Homotopy.affine f.1 g.1
     prop' := fun t y hy => by
       simp [GenLoop.boundary f y hy, GenLoop.boundary g y hy] }⟩

theorem subsingleton_homotopyGroup_of_vectorSpace (N : Type*) (x : E) :
    Subsingleton (HomotopyGroup N E x) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun f g =>
    Quotient.sound (genLoop_homotopic_of_vectorSpace f g)⟩

theorem nilpotentSpace_of_vectorSpace : NilpotentSpace E := by
  refine ⟨fun x n => ⟨fun i => if i = 0 then ⊤ else ⊥, if_pos rfl, ⟨1, if_neg one_ne_zero⟩,
    fun i => ?_⟩⟩
  have := subsingleton_homotopyGroup_of_vectorSpace (E := E) (Fin (n + 1)) x
  have hmem : ∀ (H : Subgroup (π_ (n + 1) E x)) (a : π_ (n + 1) E x), a ∈ H := fun H a => by
    rw [Subsingleton.elim a 1]; exact H.one_mem
  exact ⟨fun a _ => hmem _ a,
    fun _ _ _ _ => hmem _ _, fun _ _ _ _ => hmem _ _, fun _ _ _ _ _ => ⟨hmem _ _, hmem _ _⟩⟩

theorem nilpotentSpace_real : NilpotentSpace ℝ :=
  nilpotentSpace_of_vectorSpace

theorem nilpotentSpace_euclideanPlane : NilpotentSpace (EuclideanSpace ℝ (Fin 2)) :=
  nilpotentSpace_of_vectorSpace

end HT.Witnesses.AlgebraicTopology.Localization.Bousfield
