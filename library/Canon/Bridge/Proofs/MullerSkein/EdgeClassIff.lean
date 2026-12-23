import Canon.Bridge.Proofs.MullerSkein.EdgeClass
import Canon.Bridge.Proofs.MullerSkein.SeedBounds.BalancedTrace
import Canon.Lemmas.Surface.CornerCycle
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.Transport
import Canon.Skein.Muller.Cluster

/-!
# The links on one edge have one class, and every edge has a class

All links on one edge have one class in the Muller algebra, the generator of this edge in the
torus of the edges, and each edge of a triangulation of a marked surface has a class. So the
class of an edge, which is the image of one of these links, is the image of each of them.

## Main results

* `Canon.IdealTriangulation.IsEdgeLink.mk_eq_mk`: the links on one edge have one class;
* `Surface.IdealTriangulation.exists_isEdgeClass`: each edge has a class.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

open Canon.MarkedSurface

variable {S : MarkedSurface} {T : IdealTriangulation S} {i : Fin T.numEdges}
  {L L' : MarkedSurface.Link S}

/-- The links on one edge have one class in the Muller algebra. -/
theorem IsEdgeLink.mk_eq_mk (hL : T.IsEdgeLink i L) (hL' : T.IsEdgeLink i L')
    (hb : S.BoundaryMarked) {R : Type*} [CommRing R] (v : Rˣ) :
    MullerAlgebra.mk R v L = MullerAlgebra.mk R v L' := by
  obtain ⟨μ, hμ, hbal, hval⟩ := hb.hasBalancedTraces_any v T
  obtain ⟨τ, hτ, hτv, -⟩ := T.exists_torusEmbedding hb μ hμ hbal hval
  exact hτ ((hτv i L hL).trans (hτv i L' hL').symm)

end Canon.IdealTriangulation

namespace Surface.IdealTriangulation

open Skein.MullerSkein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {U : TopologicalSpace.Opens S} {F E : Type*}
  (T : IdealTriangulation U F E)

open IsEdgeClass in
/-- Each edge of a triangulation of a marked surface has a class. -/
theorem exists_isEdgeClass {o : Manifold.Orientation (𝓡∂ 2) S} {R : Type*} [CommRing R]
    (v : Rˣ) (hT : IsTriangulation o T) (e : E) :
    ∃ x : Skein.MullerSkein o ((U : Set S)ᶜ) R (v ^ 2), IsEdgeClass o v T e x := by
  obtain ⟨f, k, a, rfl, c, hparam, hrest⟩ := hT.2.2.2.2.1 e
  obtain ⟨o', ho, hs⟩ := hT.2.2.2.1
  obtain ⟨n, hn⟩ : ∃ n, IsSimultaneousExponent o T f k (a (0, 0)).2 (a (1, 0)).2 n := by
    rcases lt_trichotomy (a (0, 0)).2 (a (1, 0)).2 with hlt | heq | hgt
    · by_cases h1 : Relation.TransGen (fun p q => CornerGlued T.side q p) (f, k) (f, k + 1)
      · have h2 := fun h => T.not_transGen_cornerGlued_self (hT.2.2.1 (T.vertex f k))
          (h1.trans h)
        exact ⟨1, Or.inr ⟨hlt.ne, o', hs, Or.inl ⟨fun p _ => ho p,
          fun _ => ⟨fun h => absurd h hlt.not_gt, fun _ => rfl⟩, fun h => (h2 h).elim,
          fun h => (h h1).elim⟩⟩⟩
      · by_cases h2 : Relation.TransGen (fun p q => CornerGlued T.side q p) (f, k + 1) (f, k)
        · exact ⟨-1, Or.inr ⟨hlt.ne, o', hs, Or.inl ⟨fun p _ => ho p, fun h => (h1 h).elim,
            fun _ => ⟨fun _ => rfl, fun h => absurd h hlt.not_gt⟩, fun _ h => (h h2).elim⟩⟩⟩
        · exact ⟨0, Or.inr ⟨hlt.ne, o', hs, Or.inl ⟨fun p _ => ho p, fun h => (h1 h).elim,
            fun h => (h2 h).elim, fun _ _ => rfl⟩⟩⟩
    · exact ⟨0, Or.inl ⟨Or.inr heq, rfl⟩⟩
    · by_cases h1 : Relation.TransGen (fun p q => CornerGlued T.side q p) (f, k) (f, k + 1)
      · have h2 := fun h => T.not_transGen_cornerGlued_self (hT.2.2.1 (T.vertex f k))
          (h1.trans h)
        exact ⟨-1, Or.inr ⟨hgt.ne', o', hs, Or.inl ⟨fun p _ => ho p,
          fun _ => ⟨fun _ => rfl, fun h => absurd h hgt.not_gt⟩, fun h => (h2 h).elim,
          fun h => (h h1).elim⟩⟩⟩
      · by_cases h2 : Relation.TransGen (fun p q => CornerGlued T.side q p) (f, k + 1) (f, k)
        · exact ⟨1, Or.inr ⟨hgt.ne', o', hs, Or.inl ⟨fun p _ => ho p, fun h => (h1 h).elim,
            fun _ => ⟨fun h => absurd h hgt.not_gt, fun _ => rfl⟩, fun _ h => (h h2).elim⟩⟩⟩
        · exact ⟨0, Or.inr ⟨hgt.ne', o', hs, Or.inl ⟨fun p _ => ho p, fun h => (h1 h).elim,
            fun h => (h2 h).elim, fun _ _ => rfl⟩⟩⟩
  exact ⟨_, hT.2.1, f, k,
    ⟨(Skein.bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a),
        Skein.bandEnds (fun _ : Fin 1 => a) (fun _ _ => ())),
      ⟨0, 1, _, _, fun _ _ => (), hparam, rfl, rfl⟩⟩,
    a, n, rfl, ⟨c, hparam, hrest⟩, rfl, rfl, hn⟩

end Surface.IdealTriangulation

end
