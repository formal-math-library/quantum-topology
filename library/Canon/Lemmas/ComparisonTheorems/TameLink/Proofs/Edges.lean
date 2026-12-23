/-
A tame link of a closed 3-manifold is a union of edges of a triangulation.
-/
import Canon.Lemmas.Links2.Proofs.QuantumHyperbolic.LinkEdges

/-!
# Tame links as unions of edges of a triangulation

A tame link of a closed 3-manifold consists of edges of a finite triangulation of the manifold, two
of them at each of its vertices.  The triangulation is that of the barycentric weights in which the
link is a union of edges, with the vertices numbered.

## Main results

* `ComparisonTheorems.TameLink.exists_realizesLink_of_isLinkEdges`: edges of finite weights are edges of a
  triangulation.
* `ComparisonTheorems.TameLink.exists_realizesLink`: a tame link consists of edges of a triangulation.
-/

open Manifold3 Published2 Published2.Links

namespace ComparisonTheorems.TameLink

variable {X : Type*} [TopologicalSpace X] [Nonempty X] {L : Set X}

/-- A link formed by edges of barycentric weights with finitely many simplices is formed by edges
of a triangulation. -/
theorem exists_realizesLink_of_isLinkEdges {V : Type*} [DecidableEq V] {W : Weights X V}
    (hW : W.faces.Finite) {H : Finset (Finset V)} (hH : QuantumHyperbolic.IsLinkEdges W H L) :
    ∃ (T : TriangulationB X) (P : Finset (Finset (Fin T.numVertices))),
      Triangulation.RealizesLink T P L := by
  -- number the vertices
  let S : Finset V := hW.toFinset.biUnion id
  have hS {v : V} : v ∈ S ↔ ∃ s ∈ W.faces, v ∈ s := by simp [S]
  obtain ⟨v₀, hv₀⟩ := W.nonempty _ (W.carrier_mem (Classical.arbitrary X))
  let f (v : V) : Fin S.card :=
    if hv : v ∈ S then S.equivFin ⟨v, hv⟩ else S.equivFin ⟨v₀, hS.2 ⟨_, W.carrier_mem _, hv₀⟩⟩
  let g (i : Fin S.card) : V := S.equivFin.symm i
  have hfg (i : Fin S.card) : f (g i) = i := by simp [f, g]
  have hgf : ∀ s ∈ W.faces, ∀ v ∈ s, g (f v) = v := fun s hs v hv => by
    simp [f, g, hS.2 ⟨s, hs, hv⟩]
  have hvert (i : Fin S.card) : {i} ∈ (W.relabel f g hgf).faces := by
    obtain ⟨s, hs, hi⟩ := hS.1 (S.equivFin.symm i).2
    exact ⟨{g i}, W.mono s hs _ (Finset.singleton_subset_iff.2 hi) (Finset.singleton_nonempty _),
      by rw [Finset.image_singleton, hfg]⟩
  exact ⟨_, _, (QuantumHyperbolic.isLinkEdges_iff_toTriangulation _ hvert _ L).1
    (hH.relabel f g hgf)⟩

/-- **A tame link consists of edges.** A tame link of a closed 3-manifold is formed by edges of a
finite triangulation of the manifold. -/
theorem exists_realizesLink [T2Space X] [CompactSpace X]
    (hX : ∀ y : X, ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), y ∈ φ.source)
    (hL : _root_.QuantumHyperbolic.IsTameLink L) :
    ∃ (T : TriangulationB X) (P : Finset (Finset (Fin T.numVertices))),
      Triangulation.RealizesLink T P L := by
  obtain ⟨W, -, H, hW, hH⟩ := hL.exists_isLinkEdges hX
  exact exists_realizesLink_of_isLinkEdges hW hH

end ComparisonTheorems.TameLink
