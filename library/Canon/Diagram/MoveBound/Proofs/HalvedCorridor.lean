/-
The standard rim of the exterior of a grid knot runs through a corridor.
-/
import Canon.Diagram.MoveBound.Proofs.PatternRim
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.SpineBand
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.JoinManifold

/-!
# The corridor of the standard rim

On the exterior of a grid diagram, triangulated as the halved join, the boundary triangles are
those whose vertices all have non-empty first members.  An edge crossed by the standard rim has
exactly one end on the longitude, so a boundary triangle has at most two such edges, which agree
on their left ends, and the band of these triangles is connected: the edges form a corridor.

## Main results

* `LowDimensionalTopology.GridJoin.rimLeft_eq_iff`: the left end of an edge is the one on the longitude.
* `LowDimensionalTopology.GridJoin.isCorridor_rimEdges`: the standard rim of a knot runs through a corridor.
-/

open Finset Canon

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n} {R : Matching.Rim n}

/-- An edge crossed by the rim has its left end on the longitude and the other one off it. -/
theorem rimLeft_eq_iff [Nonempty (Fin (exterior G).numVertices)] (hR : R.IsRimOf G)
    {e : Finset (Fin (exterior G).numVertices)} (he : e ∈ rimEdges G R) :
    rimLeft G R e ∈ e ∧
      ∀ a ∈ e, rimLeft G R e = a ↔ ∃ C, IsSpine G R (vertexPair G a) C := by
  obtain ⟨v, w, hvw, -, h⟩ := mem_rimEdges.1 he
  obtain ⟨w', he', h'⟩ :=
    Classical.epsilon_spec (p := fun v => ∃ w, e = {v, w} ∧ IsRightOf G R v w) ⟨v, w, hvw, h⟩
  change e = {rimLeft G R e, w'} at he'
  have hleft : ∃ C, IsSpine G R (vertexPair G (rimLeft G R e)) C :=
    h'.2.2.imp fun _ => And.left
  have hmem : rimLeft G R e ∈ ({rimLeft G R e, w'} : Finset _) := mem_insert_self _ _
  rw [← he'] at hmem
  refine ⟨hmem, fun a ha => ⟨fun h => h ▸ hleft, fun ⟨C, hC⟩ => ?_⟩⟩
  rw [he', mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · rfl
  · exact absurd h' (hC.not_isRightOf hR)

/-- Two different edges are crossed by the rim. -/
theorem exists_two_rimEdges [Nonempty (Fin (exterior G).numVertices)] (hR : R.IsRimOf G) :
    ∃ e ∈ rimEdges G R, ∃ e' ∈ rimEdges G R, e ≠ e' := by
  classical
  have key : ∀ {p C} {g : Fin n}, IsSpine G R p C → g ∈ C →
      ∃ e ∈ rimEdges G R, vertexPair G (rimLeft G R e) = p := fun {p C g} h hg => by
    obtain ⟨v, hv⟩ := h.exists_vertex hR
    obtain ⟨⟨w, hw⟩, hgap⟩ := h.exists_vertex_gap hR hg
    subst hv
    obtain ⟨he, -, -⟩ := h.mem_rimEdges hR (w := w)
      (by rw [hw]; exact ⟨subset_rfl, subset_union_right⟩)
      (by rw [hw]; exact (h.spec hR).2.1) (by rw [hw]; exact .inl ⟨g, hg, hgap⟩)
    exact ⟨_, he, by rw [((rimLeft_eq_iff hR he).2 v (mem_insert_self _ _)).2 ⟨C, h⟩]⟩
  obtain ⟨e, he, h⟩ := key (.slab (0 : Fin n) _ le_rfl (R.lo_lt_hi 0)) (mem_singleton_self _)
  obtain ⟨e', he', h'⟩ := key (.startArc (G := G) (R := R) 0) (mem_singleton_self _)
  refine ⟨e, he, e', he', fun hee => ?_⟩
  subst hee
  have h₁ := congrArg (fun p => (.inr (rowOfLevel (R.lo 0)) : Vertex n) ∈ p.1) (h.symm.trans h')
  simp at h₁

/-- **The standard rim of a knot runs through a corridor.** -/
theorem isCorridor_rimEdges [Nonempty (Fin (exterior G).numVertices)]
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ faceSpace (joinFaces n))
    (hR : R.IsRimOf G) (hknot : R.IsKnot) :
    IsCorridor (exterior G).tetraComplex (rimEdges G R) (rimLeft G R) := by
  classical
  have hcard : ∀ x ∈ rimEdges G R, x.card = 2 := fun x hx => by
    obtain ⟨v, w, rfl, hne, -⟩ := mem_rimEdges.1 hx
    exact card_pair hne
  have hconn : ∀ f : Finset (Fin (exterior G).numVertices) → Bool,
      (∀ F, (exterior G).tetraComplex.IsBoundaryTriangle F → ∀ x ∈ rimEdges G R, x ⊆ F →
        ∀ x' ∈ rimEdges G R, x' ⊆ F → f x = f x') →
      ∀ x ∈ rimEdges G R, ∀ x' ∈ rimEdges G R, f x = f x' := fun f hf =>
    rimEdges_connected hR hknot f fun F hF h3 h =>
      hf F ((isBoundaryTriangle_exterior_iff G e).2
        ⟨(Triangulation.mem_triangles_iff (isPLManifoldSet_exterior G e)).2 ⟨hF, h3⟩, h⟩)
  refine ⟨fun x hx => (rimLeft_eq_iff hR hx).1, hcard, fun x hx => ?_, ?_, ?_, hconn⟩
  · by_contra hb
    have hnot : ∀ F, (exterior G).tetraComplex.IsBoundaryTriangle F → ¬x ⊆ F := fun F hF hxF =>
      hb ⟨F, mem_filter.2 ⟨hF.1, hxF⟩, hF⟩
    have hone : ∀ y ∈ rimEdges G R, x = y := fun y hy => by
      simpa using hconn (fun z => decide (x = z)) (fun F hF z _ hzF z' _ hzF' => by
        rw [decide_eq_false fun h : x = z => hnot F hF (h ▸ hzF),
          decide_eq_false fun h : x = z' => hnot F hF (h ▸ hzF')]) x hx y hy
    obtain ⟨y, hy, y', hy', hne⟩ := exists_two_rimEdges (G := G) hR
    exact hne ((hone y hy).symm.trans (hone y' hy'))
  · intro F hF x hx hxF x' hx' hxF' hne x'' hx'' hxF'' hne'
    by_contra hne''
    have h3 := TetraComplex.card_of_mem_triangles hF.1
    have hall : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ({a, b} : Finset _) ∈ rimEdges G R := by
      intro a ha b hb hab
      have hsub : ({x, x', x''} : Finset _) ⊆ F.powersetCard 2 := by
        simp [insert_subset_iff, mem_powersetCard, hxF, hxF', hxF'', hcard _ hx, hcard _ hx',
          hcard _ hx'']
      have heq := eq_of_subset_of_card_le hsub (by
        rw [card_powersetCard, h3, card_insert_of_notMem (by simp [Ne.symm hne, Ne.symm hne']),
          card_pair (Ne.symm hne'')]
        decide)
      have hmem : ({a, b} : Finset _) ∈ F.powersetCard 2 :=
        mem_powersetCard.2 ⟨by simp [insert_subset_iff, ha, hb], card_pair hab⟩
      rw [← heq] at hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with h | h | h <;> rwa [h]
    have hxor : ∀ a ∈ F, ∀ b ∈ F, a ≠ b →
        ((∃ C, IsSpine G R (vertexPair G a) C) ↔ ¬∃ C, IsSpine G R (vertexPair G b) C) := by
      intro a ha b hb hab
      obtain ⟨hl, h⟩ := rimLeft_eq_iff hR (hall a ha b hb hab)
      rw [← h a (by simp), ← h b (by simp)]
      rw [mem_insert, mem_singleton] at hl
      rcases hl with hl | hl <;> simp [hl, hab, Ne.symm hab]
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 h3
    have h₁ := hxor a (by simp) b (by simp) hab
    have h₂ := hxor b (by simp) c (by simp) hbc
    have h₃ := hxor a (by simp) c (by simp) hac
    tauto
  · intro F _ x hx _ x' hx' _ _ a ha ha'
    exact ((rimLeft_eq_iff hR hx).2 a ha).trans ((rimLeft_eq_iff hR hx').2 a ha').symm

end LowDimensionalTopology.GridJoin
