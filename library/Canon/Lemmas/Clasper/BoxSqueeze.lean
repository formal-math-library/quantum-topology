/-
A clasper with a box in the thickened plane, for the string link without strings.
-/
import Canon.Lemmas.Clasper.BandEnd
import Canon.Lemmas.Clasper.HalfSqueeze
import Canon.Lemmas.Clasper.StackedTrees

/-!
# A clasper with a box in the thickened plane

The Y-tree of the model space `ℝ × ℂ`, with its disc with three ends read as a box, is carried
into the thickened plane `ℂ × [0, 1]`, where it is a clasper with a box for the string link
without strings.  The three choices of the output end of the box give three claspers with the
same pieces, which differ in the output end alone.

## Main definitions

* `Clasper.planeNoStrings`: the string link without strings in the thickened plane.
* `Clasper.planeYGraph`, `Clasper.planeY`: the Y-tree in the thickened plane, as a graph clasper
  and as a clasper without boxes.
* `Clasper.planeYBox k`: the Y-tree with a box in the thickened plane, whose output end is the
  chord at the slot `k`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- The string link without strings in the thickened plane `ℂ × [0, 1]`. -/
def planeNoStrings : StringLink 𝓘(ℝ, ℂ) (Fin.elim0 : Fin 0 → ℂ) :=
  trivialStringLink Fin.elim0 fun i => i.elim0

/-- The string link without strings has no points. -/
theorem planeNoStrings_carrier : planeNoStrings.carrier = ∅ := by
  ext p
  rw [Link.mem_carrier]
  constructor
  · rintro (⟨i, -⟩ | ⟨j, -⟩)
    · exact i.elim0
    · exact j.elim0
  · exact fun h => h.elim

/-- The string link without strings is its own composition with itself. -/
theorem isComposition_planeNoStrings :
    IsComposition planeNoStrings planeNoStrings planeNoStrings := fun i => i.elim0

/-- The edge at the slot `k` of the Y-tree for the empty set meets its disc in the chord at that
slot. -/
theorem freeY_edge_inter_node (k : Fin 3) (v : Fin 1) :
    TreeClasper.freeY.edge k ∩ TreeClasper.freeY.node v = slotRot k '' stdChord :=
  yTree_edge_inter_node (γ := ∅) (hn := fun _ _ h => h) (hd := fun _ => ⟨∅, by simp, by simp⟩)
    k v

/-- The chord at the slot `k` is a connected component of the intersection of the edge at that
slot of the Y-tree for the empty set with its disc. -/
theorem connectedComponentIn_freeY_edge_inter_node (k : Fin 3) (v : Fin 1) :
    connectedComponentIn (TreeClasper.freeY.edge k ∩ TreeClasper.freeY.node v)
      (slotRot k ((0 : ℝ), (2 : ℂ))) = slotRot k '' stdChord :=
  connectedComponentIn_yTree_edge_inter_node (γ := ∅) (hn := fun _ _ h => h)
    (hd := fun _ => ⟨∅, by simp, by simp⟩) k v

/-- The Y-tree in the thickened plane: the image of the Y-tree of the model space, a graph
clasper for the string link without strings with one node, three edges and three disk-leaves. -/
def planeYGraph :
    GraphClasper (PlanarDomain.planeOrientation.prod (Manifold.Orientation.icc 0 1))
      planeNoStrings.carrier :=
  TreeClasper.freeY.toGraphClasper.map
    (PlanarDomain.planeOrientation.prod (Manifold.Orientation.icc 0 1)) planeNoStrings.carrier
    (cylinderMap id) (contMDiff_cylinderMap contMDiff_id)
    (injective_cylinderMap Function.injective_id)
    (preserves_cylinderMap contMDiff_id planeOrientation_preserves_id)
    (cylinderMap_mem_interior fun ζ => by
      rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _)
    (fun x => by rw [planeNoStrings_carrier]; exact Iff.rfl)

/-- The Y-tree in the thickened plane, as a clasper without boxes: its disc is a node. -/
def planeY :
    BoxedClasper (PlanarDomain.planeOrientation.prod (Manifold.Orientation.icc 0 1))
      planeNoStrings.carrier :=
  planeYGraph.toBoxedClasper

/-- The Y-tree with a box in the thickened plane: the Y-tree whose disc with three ends is read
as a box with the image of the chord at the slot `k` as output end. -/
def planeYBox (k : Fin 3) :
    BoxedClasper (PlanarDomain.planeOrientation.prod (Manifold.Orientation.icc 0 1))
      planeNoStrings.carrier :=
  { planeYGraph with
    boxes := Set.univ
    outputEnd := fun _ => cylinderMap id '' (slotRot k '' stdChord)
    outputEnd_mem := fun v => by
      have hy : slotRot k ((0 : ℝ), (2 : ℂ)) ∈
          TreeClasper.freeY.edge k ∩ TreeClasper.freeY.node v.1 :=
        (Set.ext_iff.1 (freeY_edge_inter_node k v.1) _).2 ⟨_, two_mem_stdChord, rfl⟩
      have h1 := Surface.DiscBoundary.image_connectedComponentIn_of_isEmbedding
        (isEmbedding_cylinderMap (S := ℂ) (e := id) Topology.IsEmbedding.id) hy
      have h2 : cylinderMap id '' (TreeClasper.freeY.edge k ∩ TreeClasper.freeY.node v.1) =
          cylinderMap id '' TreeClasper.freeY.edge k ∩
            cylinderMap id '' TreeClasper.freeY.node v.1 :=
        image_inter (injective_cylinderMap Function.injective_id)
      exact ⟨k, cylinderMap id (slotRot k ((0 : ℝ), (2 : ℂ))),
        ⟨mem_image_of_mem _ hy.1, mem_image_of_mem _ hy.2⟩,
        (congrArg (fun A => cylinderMap id '' A)
          (connectedComponentIn_freeY_edge_inter_node k v.1).symm).trans
          (h1.trans (congrArg (fun A => connectedComponentIn A _) h2))⟩ }

/-- The output ends of the three claspers with a box are different. -/
theorem planeYBox_outputEnd_injective {k k' : Fin 3} (v : (planeYBox k).boxes)
    (v' : (planeYBox k').boxes) (h : (planeYBox k).outputEnd v = (planeYBox k').outputEnd v') :
    k = k' :=
  slotRot_image_stdChord_injective
    ((injective_cylinderMap Function.injective_id).image_injective h)

end Clasper
