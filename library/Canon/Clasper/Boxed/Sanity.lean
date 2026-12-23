/-
Tests of the definition of claspers with boxes.
-/
import Canon.Clasper.Boxed
import Canon.Lemmas.Clasper.BoxExample

/-!
# Tests for claspers with boxes

* The ends of edges at a disc with three incident ends: each is a connected, non-empty subset of
  the disc and of one edge, and not the whole disc; in any atlas of star charts they are the
  images of the chords at the three slots of the disc, so there are exactly three of them and
  they are disjoint.
* The output end of a box is one of these three chords, hence connected, non-empty, in the box
  and in one edge; a box has exactly two other ends, its input ends, and they are disjoint from
  the output end.
* Claspers without boxes are the graph claspers.
* Example in `ℝ × ℂ`: the Y-tree with its disc read as a box.  The three choices of the output
  end give three different claspers with the same surface, none of them a graph clasper, and
  every clasper on the surface of the Y-tree has one of the three chords as the output end of
  its box.
-/

namespace Clasper

open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

namespace GraphClasper

/-! ### The ends of edges at a disc with three ends -/

/-- An end at a disc is not empty. -/
theorem nonempty_of_mem_endsAt (G : GraphClasper o γ) {v : Fin G.numNodes} {A : Set M}
    (hA : A ∈ G.endsAt v) : A.Nonempty := by
  obtain ⟨e, x, hx, rfl⟩ := hA
  exact ⟨x, mem_connectedComponentIn hx⟩

/-- An end at a disc is connected. -/
theorem isConnected_of_mem_endsAt (G : GraphClasper o γ) {v : Fin G.numNodes} {A : Set M}
    (hA : A ∈ G.endsAt v) : IsConnected A := by
  obtain ⟨e, x, hx, rfl⟩ := hA
  exact isConnected_connectedComponentIn_iff.2 hx

/-- An end at a disc lies in the disc. -/
theorem subset_node_of_mem_endsAt (G : GraphClasper o γ) {v : Fin G.numNodes} {A : Set M}
    (hA : A ∈ G.endsAt v) : A ⊆ G.node v := by
  obtain ⟨e, x, hx, rfl⟩ := hA
  exact (connectedComponentIn_subset _ _).trans Set.inter_subset_right

/-- An end at a disc lies in an edge. -/
theorem exists_subset_edge_of_mem_endsAt (G : GraphClasper o γ) {v : Fin G.numNodes} {A : Set M}
    (hA : A ∈ G.endsAt v) : ∃ e, A ⊆ G.edge e := by
  obtain ⟨e, x, hx, rfl⟩ := hA
  exact ⟨e, (connectedComponentIn_subset _ _).trans Set.inter_subset_left⟩

/-- The disc itself is not one of its ends: its centre lies in no edge. -/
theorem node_notMem_endsAt (G : GraphClasper o γ) (v : Fin G.numNodes) :
    G.node v ∉ G.endsAt v := by
  intro hv
  obtain ⟨e, he⟩ := G.exists_subset_edge_of_mem_endsAt hv
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  refine h.center_notMem_edge v e (he ?_)
  rw [h.2.2.2.2.1 v]
  exact ⟨_, zero_mem_stdDisc, rfl⟩

/-- In any atlas of star charts, the ends at a disc are the images of the chords at its three
slots. -/
theorem endsAt_eq_range [T2Space M] (G : GraphClasper o γ)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) (v : Fin G.numNodes) :
    G.endsAt v = Set.range fun k : Fin 3 => χ (Sum.inr (Sum.inr v)) '' (slotRot k '' stdChord) :=
  h.setOf_connectedComponentIn_edge_inter_node v

/-- A disc with three incident ends has exactly three ends of edges. -/
theorem ncard_endsAt [T2Space M] (G : GraphClasper o γ) (v : Fin G.numNodes) :
    (G.endsAt v).ncard = 3 := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  exact h.ncard_setOf_connectedComponentIn_edge_inter_node v

/-- Two different ends at a disc are disjoint. -/
theorem disjoint_of_mem_endsAt [T2Space M] (G : GraphClasper o γ) {v : Fin G.numNodes}
    {A B : Set M} (hA : A ∈ G.endsAt v) (hB : B ∈ G.endsAt v) (hAB : A ≠ B) : Disjoint A B := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  rw [G.endsAt_eq_range h v] at hA hB
  obtain ⟨k, rfl⟩ := hA
  obtain ⟨k', rfl⟩ := hB
  exact h.disjoint_image_stdChord v fun hkk => hAB (by rw [hkk])

end GraphClasper

namespace BoxedClasper

/-! ### The output end and the input ends of a box -/

/-- The output end of a box is not empty. -/
theorem outputEnd_nonempty (G : BoxedClasper o γ) (v : G.boxes) : (G.outputEnd v).Nonempty :=
  G.toGraphClasper.nonempty_of_mem_endsAt (G.outputEnd_mem v)

/-- The output end of a box is connected. -/
theorem isConnected_outputEnd (G : BoxedClasper o γ) (v : G.boxes) :
    IsConnected (G.outputEnd v) :=
  G.toGraphClasper.isConnected_of_mem_endsAt (G.outputEnd_mem v)

/-- The output end of a box lies in the box. -/
theorem outputEnd_subset_node (G : BoxedClasper o γ) (v : G.boxes) :
    G.outputEnd v ⊆ G.node v :=
  G.toGraphClasper.subset_node_of_mem_endsAt (G.outputEnd_mem v)

/-- The output end of a box lies in an edge. -/
theorem exists_outputEnd_subset_edge (G : BoxedClasper o γ) (v : G.boxes) :
    ∃ e, G.outputEnd v ⊆ G.edge e :=
  G.toGraphClasper.exists_subset_edge_of_mem_endsAt (G.outputEnd_mem v)

/-- The output end of a box is not the whole box. -/
theorem outputEnd_ne_node (G : BoxedClasper o γ) (v : G.boxes) : G.outputEnd v ≠ G.node v :=
  fun h => G.toGraphClasper.node_notMem_endsAt v (h ▸ G.outputEnd_mem v)

/-- In any atlas of star charts of the surface, the output end of a box is the image of the
chord at exactly one of the three slots of the box. -/
theorem existsUnique_outputEnd_eq_image_stdChord [T2Space M] (G : BoxedClasper o γ)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) (v : G.boxes) :
    ∃! k : Fin 3, G.outputEnd v = χ (Sum.inr (Sum.inr v.1)) '' (slotRot k '' stdChord) := by
  have hmem := G.outputEnd_mem v
  rw [G.toGraphClasper.endsAt_eq_range h v] at hmem
  obtain ⟨k, hk⟩ := hmem
  refine ⟨k, hk.symm, fun k' hk' => ?_⟩
  exact h.injective_image_stdChord v.1 (hk'.symm.trans hk.symm)

/-- A box has exactly two ends other than its output end: its input ends. -/
theorem ncard_endsAt_diff_outputEnd [T2Space M] (G : BoxedClasper o γ) (v : G.boxes) :
    (G.endsAt v \ {G.outputEnd v}).ncard = 2 := by
  have h3 := G.toGraphClasper.ncard_endsAt v.1
  have := Set.ncard_sdiff_singleton_of_mem (G.outputEnd_mem v)
  rw [h3] at this
  exact this

/-- An end at a box other than its output end is disjoint from the output end. -/
theorem disjoint_outputEnd_of_mem_endsAt [T2Space M] (G : BoxedClasper o γ) (v : G.boxes)
    {A : Set M} (hA : A ∈ G.endsAt v) (hne : A ≠ G.outputEnd v) : Disjoint (G.outputEnd v) A :=
  G.toGraphClasper.disjoint_of_mem_endsAt (G.outputEnd_mem v) hA fun h => hne h.symm

/-! ### Claspers without boxes -/

/-- A graph clasper, as a clasper, has no box. -/
theorem toBoxedClasper_boxes (X : GraphClasper o γ) : X.toBoxedClasper.boxes = ∅ :=
  rfl

/-- A graph clasper, as a clasper, has the same surface and pieces. -/
theorem toBoxedClasper_toGraphClasper (X : GraphClasper o γ) :
    X.toBoxedClasper.toGraphClasper = X :=
  rfl

/-- Different graph claspers are different claspers. -/
theorem toBoxedClasper_injective :
    Function.Injective (GraphClasper.toBoxedClasper : GraphClasper o γ → BoxedClasper o γ) :=
  fun X Y h => by
    have := congrArg BoxedClasper.toGraphClasper h
    exact this

/-- The claspers without boxes are exactly the graph claspers. -/
theorem exists_eq_toBoxedClasper_iff (G : BoxedClasper o γ) :
    (∃ X : GraphClasper o γ, G = X.toBoxedClasper) ↔ G.boxes = ∅ := by
  constructor
  · rintro ⟨X, rfl⟩
    rfl
  · intro h
    refine ⟨G.toGraphClasper, ?_⟩
    obtain ⟨X, boxes, out, law⟩ := G
    obtain rfl : boxes = ∅ := h
    have hout : out = fun _ => ∅ := funext fun v => v.2.elim
    subst hout
    rfl

end BoxedClasper

end General

/-! ### Examples in `ℝ × ℂ`: the Y-tree with a box -/

namespace BoxedClasper

/-- The ends at the disc of the Y-tree are the chords at the three slots. -/
theorem endsAt_yTree (γ : Set (ℝ × ℂ)) (hn : ∀ p ∈ nodeDomain, p ∉ γ)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F) (v : Fin 1) :
    (yTree γ hn hd).endsAt v = Set.range fun k : Fin 3 => slotRot k '' stdChord :=
  setOf_connectedComponentIn_yTree_edge_inter_node v

/-- Every clasper on the surface of the Y-tree has one of the three chords as the output end of
its box. -/
theorem exists_outputEnd_eq_of_toGraphClasper_eq_yTree (γ : Set (ℝ × ℂ))
    (hn : ∀ p ∈ nodeDomain, p ∉ γ)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F)
    (G : BoxedClasper
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) γ)
    (hG : G.toGraphClasper = yTree γ hn hd) (v : G.boxes) :
    ∃ k : Fin 3, G.outputEnd v = slotRot k '' stdChord := by
  obtain ⟨X, boxes, out, law⟩ := G
  obtain rfl : X = yTree γ hn hd := hG
  have hmem := law v
  rw [endsAt_yTree γ hn hd v.1] at hmem
  obtain ⟨k, hk⟩ := hmem
  exact ⟨k, hk.symm⟩

/-- The disc of the Y-tree with a box is a box, and the clasper is not a graph clasper. -/
theorem yBox_ne_toBoxedClasper (γ : Set (ℝ × ℂ)) (hn : ∀ p ∈ nodeDomain, p ∉ γ)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F) (k : Fin 3)
    (X : GraphClasper
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) γ) :
    yBox γ hn hd k ≠ X.toBoxedClasper := by
  intro h
  have h1 : (yBox γ hn hd k).boxes = ∅ := ((yBox γ hn hd k).exists_eq_toBoxedClasper_iff).1 ⟨X, h⟩
  have h2 : (0 : Fin 1) ∈ (yBox γ hn hd k).boxes := Set.mem_univ _
  rw [h1] at h2
  exact h2

/-- The output end of the Y-tree with a box is the chosen chord; it lies in the edge at that
slot. -/
theorem yBox_outputEnd_subset_edge (γ : Set (ℝ × ℂ)) (hn : ∀ p ∈ nodeDomain, p ∉ γ)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F) (k : Fin 3)
    (v : (yBox γ hn hd k).boxes) :
    (yBox γ hn hd k).outputEnd v = slotRot k '' stdChord ∧
      (yBox γ hn hd k).outputEnd v ⊆ (yTree γ hn hd).edge k := by
  refine ⟨rfl, ?_⟩
  rw [yTree_edge]
  exact Set.image_mono stdChord_subset_stdBand

/-- The three choices of the output end give three different claspers with the same surface. -/
theorem yBox_injective (γ : Set (ℝ × ℂ)) (hn : ∀ p ∈ nodeDomain, p ∉ γ)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F) :
    Function.Injective (yBox γ hn hd) := by
  intro k k' h
  apply slotRot_image_stdChord_injective
  have h1 : ∀ (G G' : BoxedClasper
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) γ),
      G = G' → ∀ (v : G.boxes) (v' : G'.boxes), v.1.1 = v'.1.1 →
        G.outputEnd v = G'.outputEnd v' := by
    rintro G _ rfl v v' hv
    have : v = v' := Subtype.ext (Fin.ext hv)
    rw [this]
  exact h1 _ _ h ⟨(0 : Fin 1), Set.mem_univ _⟩ ⟨(0 : Fin 1), Set.mem_univ _⟩ rfl

/-- The input ends of a box of a clasper on the surface of the Y-tree, that is the ends at the
box other than its output end, are the other two chords. -/
theorem endsAt_diff_outputEnd_of_toGraphClasper_eq_yTree (γ : Set (ℝ × ℂ))
    (hn : ∀ p ∈ nodeDomain, p ∉ γ)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F)
    (G : BoxedClasper
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) γ)
    (hG : G.toGraphClasper = yTree γ hn hd) (v : G.boxes) (k : Fin 3)
    (hk : G.outputEnd v = slotRot k '' stdChord) :
    G.endsAt v \ {G.outputEnd v} = {A | ∃ k' : Fin 3, k' ≠ k ∧ A = slotRot k' '' stdChord} := by
  obtain ⟨X, boxes, out, law⟩ := G
  obtain rfl : X = yTree γ hn hd := hG
  ext A
  constructor
  · rintro ⟨hA, hne⟩
    have hA' : A ∈ (yTree γ hn hd).endsAt v.1 := hA
    rw [endsAt_yTree γ hn hd v.1] at hA'
    obtain ⟨k', rfl⟩ := hA'
    refine ⟨k', fun hkk => hne ?_, rfl⟩
    rw [hkk]
    exact hk.symm
  · rintro ⟨k', hkk, rfl⟩
    refine ⟨?_, fun h => hkk (slotRot_image_stdChord_injective (h.trans hk))⟩
    have : slotRot k' '' stdChord ∈ (yTree γ hn hd).endsAt v.1 := by
      rw [endsAt_yTree γ hn hd v.1]
      exact ⟨k', rfl⟩
    exact this

/-- The input ends of the Y-tree with a box are the chords at the other two slots. -/
theorem endsAt_diff_outputEnd_yBox (γ : Set (ℝ × ℂ)) (hn : ∀ p ∈ nodeDomain, p ∉ γ)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F) (k : Fin 3)
    (v : (yBox γ hn hd k).boxes) :
    (yBox γ hn hd k).endsAt v \ {(yBox γ hn hd k).outputEnd v} =
      {A | ∃ k' : Fin 3, k' ≠ k ∧ A = slotRot k' '' stdChord} :=
  endsAt_diff_outputEnd_of_toGraphClasper_eq_yTree γ hn hd (yBox γ hn hd k) rfl v k rfl

end BoxedClasper

end Clasper
