/-
Two ways to recognise a homotopy of claspers with respect to a link: claspers without boxes, and
maps that fix the disk-leaves.
-/
import Canon.Lemmas.Clasper.CarriedOnto
import Canon.Lemmas.Clasper.ShiftedEdges

/-!
# Recognising homotopies of claspers

## Main results

* `Clasper.BoxedClasper.isCarriedOnto_toBoxedClasper`: a map carries a graph clasper, as a
  clasper without boxes, onto another one as soon as it carries the leaves onto the leaves, the
  disk-leaves onto the disk-leaves, the nodes onto the nodes and the edges onto the edges.
* `Clasper.BoxedClasper.isHomotopyRel_of_fixes_diskLeaves`: maps that fix every point of the
  disk-leaves of a simple clasper form a homotopy with respect to `γ` as soon as they depend
  smoothly on the time and the point, start at the identity and end at a diffeomorphism onto
  the second clasper that respects the decompositions.
-/

namespace Clasper

open Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

namespace BoxedClasper

/-- A map carries a graph clasper, as a clasper without boxes, onto another one as soon as it
carries the leaves onto the leaves, the disk-leaves onto the disk-leaves, the nodes onto the
nodes and the edges onto the edges. -/
theorem isCarriedOnto_toBoxedClasper {G G' : GraphClasper o γ} {f : M → M}
    (hl : Set.image f '' range G.leaf = range G'.leaf)
    (hd : Set.image f '' range G.diskLeaf = range G'.diskLeaf)
    (hn : Set.image f '' range G.node = range G'.node)
    (he : Set.image f '' range G.edge = range G'.edge) :
    G.toBoxedClasper.IsCarriedOnto G'.toBoxedClasper f := by
  refine ⟨hl, hd, ?_, he, ?_⟩
  · show Set.image f '' (G.node '' (∅ : Set (Fin G.numNodes))ᶜ) =
      G'.node '' (∅ : Set (Fin G'.numNodes))ᶜ
    rw [compl_empty, compl_empty, image_univ, image_univ]
    exact hn
  · have e1 : IsEmpty G.toBoxedClasper.boxes := ⟨fun v => v.2⟩
    have e2 : IsEmpty G'.toBoxedClasper.boxes := ⟨fun v => v.2⟩
    rw [Set.range_eq_empty, Set.range_eq_empty, Set.image_empty]

/-- Maps `f t` that fix every point of the disk-leaves of a simple clasper `G` form a homotopy
from `G` to `G'` with respect to `γ` as soon as they depend smoothly on `t` and the point, `f 0`
is the identity of `G`, and `f 1` carries `G` onto `G'`, respecting the decompositions, and is
undone by a smooth map. -/
theorem isHomotopyRel_of_fixes_diskLeaves {G G' : BoxedClasper o γ} {f : ℝ → M → M}
    (hs : G.toGraphClasper.IsSimple)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => f p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ G.carrier))
    (h0 : ∀ x ∈ G.carrier, f 0 x = x) (h1 : G.IsCarriedOnto G' (f 1))
    (hg : ∃ g : M → M, ContMDiffOn I I ∞ g G'.carrier ∧ ∀ x ∈ G.carrier, g (f 1 x) = x)
    (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ d, ∀ x ∈ G.diskLeaf d, f t x = x) :
    G.IsHomotopyRel G' f := by
  have himg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ d, f t '' G.diskLeaf d = G.diskLeaf d := by
    intro t ht d
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hfix t ht d z hz]
      exact hz
    · intro hy
      exact ⟨y, hy, hfix t ht d y hy⟩
  refine ⟨hf, h0, ⟨h1, hg⟩, fun t ht d => ?_, fun t ht d d' hne _ => ?_⟩
  · obtain ⟨x, hx⟩ := hs d
    have hxm : x ∈ G.diskLeaf d ∩ γ := by
      rw [hx]
      exact mem_singleton x
    have hfx : f t x = x := hfix t ht d x hxm.1
    refine ⟨x, ⟨hxm.1, G.toGraphClasper.exists_openPartialHomeomorph_of_mem_inter d hxm⟩,
      .of_leftInvOn (g := id) hxm.1 ?_ ?_ contMDiffOn_id fun y hy => hfix t ht d y hy⟩
    · rw [himg t ht d, hfx]
      exact hx
    · rw [himg t ht d, hfx]
      exact G.toGraphClasper.exists_crossing_coordinates d hxm
  · rw [himg t ht d, himg t ht d']
    exact (G.toGraphClasper.disjoint_diskLeaf hne).mono inter_subset_left inter_subset_left

end BoxedClasper

end Clasper
