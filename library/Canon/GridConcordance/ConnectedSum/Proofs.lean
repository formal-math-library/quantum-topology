/-
Connected sums, mirror images and reverses of knots and their filtered hat complexes: proof.
-/
import Canon.GridConcordance.ConnectedSum.Statements
import Canon.Lemmas.Grid.PresentationExists
import Canon.Lemmas.GridConcordance.Hat.FiniteModel
import Canon.Lemmas.GridConcordance.Invariance.HatEquivalence
import Canon.Lemmas.GridConcordance.Kunneth.ConnectedSum
import Canon.Lemmas.GridConcordance.Mirror.MirrorComplex
import Canon.Lemmas.GridConcordance.Symmetry.Reverse
import Canon.Lemmas.Knot.SphereConnectedSum

/-!
# Proof of the Künneth formula for the knot filtration

## Main results

* `GridConcordance.isHatKnotComplex_connectedSum_mirror_reverse_proved`
-/

namespace GridConcordance

open scoped Manifold
open Metric

/-- **The Künneth formula.**

Route: departs from the proofs of Theorem 7.1 and Propositions 3.7 and 3.9 of Ozsváth and Szabó
by working on grid diagrams throughout.  Complexes exist by
`Grid.Diagram.exists_presents_of_smooth`, `exists_hatModel` and `isHatKnotComplex_of_presents`,
which also stands for invariance under the handleslide.  Sums exist by
`Knot.exists_isSphereConnectedSum`.  In place of the connected sum of Heegaard diagrams, the sum
is presented by a block sum (`exists_swapMarks_blockSum_presents`); in place of the map counting
triangles, its block states carry the hat complex (`exists_homotopyInverse_blockPhi`) and form
the tensor product (`blockDiff_blockTensorEquiv`, with the levels adding by `hatLevel_glueGen`,
the source's equation (18)), so `equivalent_tensor_of_isSphereConnectedSum`.  Mirror: in place of
the Heegaard surface with the opposite orientation, the reflected diagram, whose tilde complex is
the dual up to factors that cancel (`IsHatKnotComplex.equivalent_dual_sphereMirror`).  Reverse:
in place of exchanging the basepoints, the transpose (`IsHatKnotComplex.equivalent_reverse`). -/
theorem isHatKnotComplex_connectedSum_mirror_reverse_proved :
    (∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        ∃ C, IsHatKnotComplex K C) ∧
      (∀ K₁ K₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        (∃ K, Knot.IsSphereConnectedSum K₁ K₂ K) ∧
          ∀ K C₁ C₂ C, Knot.IsSphereConnectedSum K₁ K₂ K → IsHatKnotComplex K₁ C₁ →
            IsHatKnotComplex K₂ C₂ → IsHatKnotComplex K C → C.Equivalent (C₁.tensor C₂)) ∧
      (∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) C C',
        IsHatKnotComplex K C → IsHatKnotComplex K.sphereMirror C' → C'.Equivalent C.dual) ∧
      ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) C C',
        IsHatKnotComplex K C → IsHatKnotComplex K.reverse C' → C'.Equivalent C := by
  refine ⟨fun K => ?_, fun K₁ K₂ => ⟨Knot.exists_isSphereConnectedSum K₁ K₂,
    fun K C₁ C₂ C => equivalent_tensor_of_isSphereConnectedSum⟩,
    fun K C C' h h' => IsHatKnotComplex.equivalent_dual_sphereMirror h h',
    fun K C C' h h' => h.equivalent_reverse h'⟩
  obtain ⟨n, G, -, hG⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl K
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  obtain ⟨C, hC, -⟩ := exists_hatModel hG 0
  exact ⟨C, isHatKnotComplex_of_presents hG 0 hC⟩

end GridConcordance
