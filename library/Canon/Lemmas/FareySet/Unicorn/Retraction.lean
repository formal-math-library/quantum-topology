/-
Centred triangles in a graph retracted from the arcs of a Farey set.
-/
import Canon.Lemmas.FareySet.Unicorn.Paths
import Canon.Lemmas.Geometry.Hyperbolic.Graph.CurveRetract

/-!
# Seventeen-centred graphs from unicorn paths

Let the arcs of a Farey set without boundary avoid some vertices of a graph, so that unicorn
arcs avoid what both of their arcs avoid. If the graph has a retraction from the arcs with the
usual properties, unicorn paths make its geodesic triangles seventeen-centred.

* `FareySet.connected_of_arc_retraction`, `FareySet.exists_centre_le_seventeen`.
-/

namespace FareySet

variable {G C W : Type*} [Group G] [CircularOrder C] [MulAction G C] [IsFareyAction G C]
  {CG : SimpleGraph W} {avoids : ArcOrbit C G → W → Prop} {r : ArcOrbit C G → W}

variable [Nonempty (ArcOrbit C G)] (P : Placement G C)
  (hinner : ∀ a b : C, a ≠ b → IsInnerPair s(a, b))
  (hfin : ∀ s t : C × C, IsSimplePair G s(s.1, s.2) →
    IsSimplePair G s(t.1, t.2) → {g : G | Cr s (g • t)}.Finite)
  (hlip : ∀ a b, ArcOrbit.Compatible a b → CG.edist (r a) (r b) ≤ 2)
  (hret : ∀ a c, avoids a c → r a = c ∨ CG.Adj (r a) c)
  (hmissed : ∀ c, ∃ a : ArcOrbit C G, avoids a c)

include P hinner hfin hlip hret hmissed

/-- A graph retracted from the arc graph is connected. -/
theorem connected_of_arc_retraction : CG.Connected :=
  SimpleGraph.connected_of_retraction (Placement.arcGraph_connected hinner hfin P)
    (fun a b h => h.2.elim (hlip a b) fun h' => hlip a b h'.symm) hmissed hret

variable (hmiss : ∀ a b c, avoids a c → avoids b c → ∀ f ∈ P.unicornSet a b, avoids f c)
  (hcommon : ∀ c d, CG.Adj c d → ∃ a : ArcOrbit C G, avoids a c ∧ avoids a d)
include hmiss hcommon

/-- **Uniform hyperbolicity from unicorn paths.** -/
theorem exists_centre_le_seventeen {x y z : W} (p : CG.Walk x y) (q : CG.Walk x z)
    (s : CG.Walk y z) (hp : p.length = CG.dist x y) (hq : q.length = CG.dist x z)
    (hs : s.length = CG.dist y z) :
    ∃ c, (∃ u ∈ p.support, CG.dist c u ≤ 17) ∧ (∃ v ∈ q.support, CG.dist c v ≤ 17) ∧
      ∃ w ∈ s.support, CG.dist c w ≤ 17 := by
  have near : ∀ f g : ArcOrbit C G, ArcOrbit.Compatible f g → f = g ∨ (arcGraph G C).Adj f g :=
    fun f g h => or_iff_not_imp_left.2 fun e => ⟨e, Or.inl h⟩
  refine SimpleGraph.exists_centre_le_seventeen (P := P.unicornSet)
    (Placement.arcGraph_connected hinner hfin P)
    (fun a b h => h.2.elim (hlip a b) fun h' => hlip a b h'.symm) hret hmissed hcommon
    (fun a b => Placement.unicornSet_finite hfin) (fun a b hab f hf => ?_) ?_
    (fun a b d f hf => ?_) (fun a b d => ?_) ?_ p q s hp hq hs
  · refine Placement.unicornSet_subset_pair (hab.elim ?_ fun h => h.2.elim id .symm) hf
    rintro rfl
    exact ArcOrbit.compatible_self a
  · exact fun a b c ha hb f hf => hmiss a b c ha hb f hf
  · obtain ⟨g, hg, h⟩ := Placement.exists_compatible_mem_unicornSet hinner hfin hf d
    exact ⟨g, hg, near f g h⟩
  · obtain ⟨f, hf, g, hg, h, hh, hfg, hfh⟩ :=
      Placement.exists_centre_mem_unicornSet (P := P) hinner hfin a b d
    exact ⟨f, hf, g, hg, h, hh, near f g hfg, near f h hfh⟩
  · intro K hK a b f hf D hDself _ hDtri hDadj
    refine Placement.exists_subpath hinner hfin D hDself (fun u v h => ?_) hDtri (by omega) hf
    rcases near u v h with rfl | h
    · simp [hDself]
    · exact hDadj u v h

end FareySet
