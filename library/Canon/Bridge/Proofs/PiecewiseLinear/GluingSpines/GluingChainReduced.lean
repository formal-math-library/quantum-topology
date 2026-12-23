/-
Gluings homeomorphic off their vertices are joined by 2–3 and 3–2 moves.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.GluingChain
import Canon.Lemmas.Topology.TetrahedralGluing.RootedReduction

/-!
# From marked moves to 2–3 and 3–2 moves

A chain of moves keeping all vertices reduces to 2–3 and 3–2 moves by arching away the points
added on the way.  The reduction rests on certificates for arches, which are slow to check, so it
has its own file.

## Main results

* `TetrahedralGluing.moveEquivalent_of_markedEquivalent`: from marked moves.
* `TetrahedralGluing.moveEquivalent_of_homeomorph`: from a homeomorphism off the vertices.
-/

open Set Geometry Canon Canon.Ends

noncomputable section

namespace TetrahedralGluing

variable {σ σ' : Type} {K : TetrahedralGluing σ} {K' : TetrahedralGluing σ'}

/-- Gluings joined by the four moves keeping all vertices, the first without reversed edges and
in one piece, are joined by 2–3 and 3–2 moves. -/
theorem moveEquivalent_of_markedEquivalent [Finite σ] [Nontrivial σ] (hK : K.HasNoReversedEdge)
    (hj : K.IsJoined) (h : MarkedEquivalent ⟨K, fun _ => True⟩ ⟨K', fun _ => True⟩) :
    K.MoveEquivalent K' := by
  have h' := h.rootedEquivalent_of_respectsGluing.2 fun _ _ _ _ => Iff.rfl
  simp only [MarkedGluing.rooted, markRoots_true] at h'
  exact moveEquivalent_of_rootedEquivalent hK hj h'

/-- **From homeomorphisms to moves.**  Two gluings of several tetrahedra without reversed edges,
the first in one piece, are joined by 2–3 and 3–2 moves when their complements of the vertices
are homeomorphic three-manifolds. -/
theorem moveEquivalent_of_homeomorph [Finite σ] [Nontrivial σ] [Finite σ'] [Nontrivial σ']
    (hK : K.HasNoReversedEdge) (hK' : K'.HasNoReversedEdge) (hj : K.IsJoined)
    [ChartedSpace (EuclideanSpace ℝ (Fin 3))
      ↥(Set.range fun x : σ × Fin 4 => K.vertex x.1 x.2)ᶜ]
    (e : ↥(Set.range fun x : σ × Fin 4 => K.vertex x.1 x.2)ᶜ ≃ₜ
      ↥(Set.range fun x : σ' × Fin 4 => K'.vertex x.1 x.2)ᶜ) :
    K.MoveEquivalent K' :=
  moveEquivalent_of_markedEquivalent hK hj (markedEquivalent_of_homeomorph hK hK' e)

end TetrahedralGluing

end
