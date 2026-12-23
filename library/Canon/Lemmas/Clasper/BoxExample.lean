/-
Examples of claspers: graph claspers as claspers without boxes, and the flat surface of the
Y-tree with its disc with three ends read as a box.
-/
import Canon.Clasper.Boxed
import Canon.Lemmas.Clasper.BandEnd

/-!
# Claspers without boxes and a clasper with a box

A graph clasper is a clasper without boxes.  The surface of the Y-tree, a disc with three bands ending in three disk-leaves, is also the
surface of a clasper whose disc with three ends is a box.  There are three such claspers, one
for each choice of the output end among the three chords along which the bands are attached.

## Main definitions

* `Clasper.GraphClasper.toBoxedClasper`: a graph clasper as a clasper without boxes.
* `Clasper.yBox γ hn hd k`: the Y-tree with its disc read as a box whose output end is the chord
  at the slot `k`.
-/

open Set
open scoped Manifold

namespace Clasper

/-- A graph clasper as a clasper without boxes. -/
def GraphClasper.toBoxedClasper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
    (G : GraphClasper o γ) : BoxedClasper o γ :=
  { G with
    boxes := ∅
    outputEnd := fun _ => ∅
    outputEnd_mem := fun v => v.2.elim }

/-- The Y-tree with its disc with three ends read as a box whose output end is the chord at the
slot `k`. -/
def yBox (γ : Set (ℝ × ℂ)) (hn : ∀ p ∈ nodeDomain, p ∉ γ)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F) (k : Fin 3) :
    BoxedClasper (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      γ :=
  { yTree γ hn hd with
    boxes := Set.univ
    outputEnd := fun _ => slotRot k '' stdChord
    outputEnd_mem := fun v => ⟨k, slotRot k ((0 : ℝ), (2 : ℂ)),
      (Set.ext_iff.1 (yTree_edge_inter_node (γ := γ) (hn := hn) (hd := hd) k v.1) _).2
        ⟨_, two_mem_stdChord, rfl⟩,
      (connectedComponentIn_yTree_edge_inter_node (γ := γ) (hn := hn) (hd := hd) k v.1).symm⟩ }

section

variable {γ : Set (ℝ × ℂ)} {hn : ∀ p ∈ nodeDomain, p ∉ γ}
  {hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
    ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F}

/-- The surface of the clasper with a box is that of the Y-tree. -/
theorem yBox_toGraphClasper (k : Fin 3) : (yBox γ hn hd k).toGraphClasper = yTree γ hn hd :=
  rfl

/-- The disc of the clasper with a box is a box. -/
theorem yBox_boxes (k : Fin 3) : (yBox γ hn hd k).boxes = Set.univ :=
  rfl

/-- The output end of the box is the chord at the chosen slot. -/
theorem yBox_outputEnd (k : Fin 3) (v : (yBox γ hn hd k).boxes) :
    (yBox γ hn hd k).outputEnd v = slotRot k '' stdChord :=
  rfl

end

end Clasper
