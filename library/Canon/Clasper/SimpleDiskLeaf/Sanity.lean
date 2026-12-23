/-
Tests of the definition of a simple disk-leaf of a clasper.
-/
import Canon.Clasper.SimpleDiskLeaf
import Canon.Clasper.Graph.Sanity
import Canon.Lemmas.Clasper.BoxExample
import Canon.Topology.Knot.Clasper.Move

/-!
# Tests for simple disk-leaves

* Counting: a disk-leaf is simple exactly when its intersection with the link has one element;
  a simple disk-leaf meets the link, and two points of it on the link are equal.
* A trivial disk-leaf, one that the link does not meet, is not simple; for the empty link no
  disk-leaf is simple.
* A graph clasper is simple exactly when each of its disk-leaves is simple; the notion agrees
  with the one for claspers given by parametrised pieces when the disk-leaves are the same set.
* The strict tree clasper of degree one in `ℝ × ℂ`, two disk-leaves joined by an edge: for the
  two vertical lines through the centres both disk-leaves are simple, and the crossing points
  are the centres; for a set that contains two points of the first disk-leaf, such as three
  lines, two of which cross it, the first disk-leaf is not simple, while the second is simple for
  the three lines; for a set that misses the second disk-leaf, such as the empty set, the second
  disk-leaf is not simple.
* A clasper with a box, the Y-tree with its disc read as a box: for the three loops through the
  centres of its disk-leaves all three disk-leaves are simple, whichever end of the box is the
  output end, and for the empty set none is.
-/

namespace Clasper

open scoped Manifold ContDiff

namespace BoxedClasper

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- A disk-leaf is simple exactly when the set of its points on `γ` has one element. -/
theorem isSimpleDiskLeaf_iff_ncard (G : BoxedClasper o γ) (d : Fin G.numDiskLeaves) :
    G.IsSimpleDiskLeaf d ↔ (G.diskLeaf d ∩ γ).ncard = 1 :=
  Set.ncard_eq_one.symm

/-- A simple disk-leaf meets `γ`. -/
theorem IsSimpleDiskLeaf.nonempty {G : BoxedClasper o γ} {d : Fin G.numDiskLeaves}
    (h : G.IsSimpleDiskLeaf d) : (G.diskLeaf d ∩ γ).Nonempty := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, by rw [hx]; rfl⟩

/-- Two points of a simple disk-leaf that lie on `γ` are equal. -/
theorem IsSimpleDiskLeaf.eq_of_mem {G : BoxedClasper o γ} {d : Fin G.numDiskLeaves}
    (h : G.IsSimpleDiskLeaf d) {p q : M} (hp : p ∈ G.diskLeaf d) (hpγ : p ∈ γ)
    (hq : q ∈ G.diskLeaf d) (hqγ : q ∈ γ) : p = q := by
  obtain ⟨x, hx⟩ := h
  have h1 : p ∈ G.diskLeaf d ∩ γ := ⟨hp, hpγ⟩
  have h2 : q ∈ G.diskLeaf d ∩ γ := ⟨hq, hqγ⟩
  rw [hx] at h1 h2
  exact (Set.mem_singleton_iff.1 h1).trans (Set.mem_singleton_iff.1 h2).symm

/-- A disk-leaf that meets `γ` in a point, and in no other point, is simple. -/
theorem isSimpleDiskLeaf_of_forall_eq (G : BoxedClasper o γ) (d : Fin G.numDiskLeaves) {p : M}
    (hp : p ∈ G.diskLeaf d) (hpγ : p ∈ γ) (h : ∀ q ∈ G.diskLeaf d, q ∈ γ → q = p) :
    G.IsSimpleDiskLeaf d :=
  ⟨p, Set.eq_singleton_iff_unique_mem.2 ⟨⟨hp, hpγ⟩, fun q hq => h q hq.1 hq.2⟩⟩

/-- A trivial disk-leaf, one that does not meet `γ`, is not simple. -/
theorem not_isSimpleDiskLeaf_of_disjoint (G : BoxedClasper o γ) (d : Fin G.numDiskLeaves)
    (h : Disjoint (G.diskLeaf d) γ) : ¬ G.IsSimpleDiskLeaf d := by
  rintro ⟨x, hx⟩
  have hx' : x ∈ G.diskLeaf d ∩ γ := by rw [hx]; rfl
  exact Set.disjoint_left.1 h hx'.1 hx'.2

/-- A disk-leaf with two different points on `γ` is not simple. -/
theorem not_isSimpleDiskLeaf_of_ne (G : BoxedClasper o γ) (d : Fin G.numDiskLeaves) {p q : M}
    (hp : p ∈ G.diskLeaf d) (hpγ : p ∈ γ) (hq : q ∈ G.diskLeaf d) (hqγ : q ∈ γ) (hpq : p ≠ q) :
    ¬ G.IsSimpleDiskLeaf d :=
  fun h => hpq (h.eq_of_mem hp hpγ hq hqγ)

/-- For the empty set in the place of the link no disk-leaf is simple. -/
theorem not_isSimpleDiskLeaf_empty (G : BoxedClasper o (∅ : Set M)) (d : Fin G.numDiskLeaves) :
    ¬ G.IsSimpleDiskLeaf d :=
  not_isSimpleDiskLeaf_of_disjoint G d (Set.disjoint_empty _)

/-- A clasper whose surface and pieces form a simple graph clasper is one all of whose
disk-leaves are simple, whatever its boxes are. -/
theorem isSimple_iff_forall_isSimpleDiskLeaf (G : BoxedClasper o γ) :
    G.toGraphClasper.IsSimple ↔ ∀ d, G.IsSimpleDiskLeaf d :=
  Iff.rfl

/-- A graph clasper is simple exactly when each of its disk-leaves, in the clasper without
boxes that it is, is simple. -/
theorem isSimple_iff_forall_isSimpleDiskLeaf_toBoxedClasper (X : GraphClasper o γ) :
    X.IsSimple ↔ ∀ d, X.toBoxedClasper.IsSimpleDiskLeaf d :=
  Iff.rfl

/-- Link with the simple disk-leaves of claspers given by parametrised pieces, boxes allowed,
for a parametrised link: a disk-leaf of a clasper for the image of the link which is, as a set,
the image of a disk-leaf of such a clasper is simple exactly when that disk-leaf is. -/
theorem isSimpleDiskLeaf_iff_clasper [IsManifold I ∞ M] {P : LinkPattern I M} {γ' : P.Link}
    (G' : Clasper γ') (c : G'.Constituent) (hc : G'.kind c = .diskLeaf)
    (G : BoxedClasper o (Set.range γ'.toFun)) (d : Fin G.numDiskLeaves)
    (h : G.diskLeaf d = Set.range (G'.piece c)) :
    G.IsSimpleDiskLeaf d ↔ G'.IsSimpleDiskLeaf c := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨hc, x, h ▸ hx⟩
  · rintro ⟨-, x, hx⟩
    exact ⟨x, h ▸ hx⟩

end General

/-- Both disk-leaves of the standard strict tree clasper of degree one, for the two vertical
lines through their centres, are simple. -/
theorem isSimpleDiskLeaf_stdTree (d : Fin 2) : stdTree.toBoxedClasper.IsSimpleDiskLeaf d :=
  isSimple_stdTree d

/-- The one point in which the first disk-leaf of the standard example meets the two lines is
its centre, and the point of the second one is the centre `26/5` of the second. -/
theorem stdTree_diskLeaf_inter_eq :
    stdTree.diskLeaf (0 : Fin 2) ∩ stdLines = {((0 : ℝ), (0 : ℂ))} ∧
      stdTree.diskLeaf (1 : Fin 2) ∩ stdLines = {((0 : ℝ), (26 / 5 : ℂ))} :=
  ⟨stdTree_diskLeaf_zero_inter, stdTree_diskLeaf_one_inter⟩

/-- The two discs joined by the standard band, for any set in standard position that contains
the centre `0` of the first disc and its point `1/4`: the first disk-leaf is not simple. -/
theorem not_isSimpleDiskLeaf_edgeTree_zero_of_mem (γ : Set (ℝ × ℂ))
    (hγ : ∀ d : Fin 2, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 ∈ F)
    (h0 : ((0 : ℝ), (0 : ℂ)) ∈ γ) (h1 : ((0 : ℝ), (1 / 4 : ℂ)) ∈ γ) :
    ¬ (edgeTree γ hγ).toBoxedClasper.IsSimpleDiskLeaf (0 : Fin 2) := by
  have hd : (edgeTree γ hγ).diskLeaf (0 : Fin 2) = stdDisc := by
    show id '' stdDisc = stdDisc
    rw [Set.image_id]
  have e : ((1 / 4 : ℝ) : ℂ) = 1 / 4 := by push_cast; ring
  have h2 : ((0 : ℝ), (1 / 4 : ℂ)) ∈ stdDisc := by
    have := mem_stdDisc_of_real (r := 1 / 4) (by norm_num) (by norm_num)
    rwa [e] at this
  refine not_isSimpleDiskLeaf_of_ne _ _ (p := ((0 : ℝ), (0 : ℂ))) (q := ((0 : ℝ), (1 / 4 : ℂ)))
    (hd ▸ zero_mem_stdDisc) h0 (hd ▸ h2) h1 ?_
  intro h
  have h' : (0 : ℂ) = 1 / 4 := congrArg Prod.snd h
  norm_num at h'

/-- The two discs joined by the standard band, for any set in standard position that does not
meet the second disc: the second disk-leaf is not simple. -/
theorem not_isSimpleDiskLeaf_edgeTree_one_of_notMem (γ : Set (ℝ × ℂ))
    (hγ : ∀ d : Fin 2, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 ∈ F)
    (h : ∀ p ∈ stdFlip false '' stdDisc, p ∉ γ) :
    ¬ (edgeTree γ hγ).toBoxedClasper.IsSimpleDiskLeaf (1 : Fin 2) :=
  not_isSimpleDiskLeaf_of_disjoint _ _ (Set.disjoint_left.2 h)

/-- Neither disk-leaf of the same surface as a clasper for the empty set is simple: both are
trivial. -/
theorem not_isSimpleDiskLeaf_trivialTree (d : Fin 2) : ¬ trivialTree.toBoxedClasper.IsSimpleDiskLeaf d :=
  not_isSimpleDiskLeaf_empty trivialTree.toBoxedClasper d

/-- For the three lines, two of which cross the first disk-leaf, the first disk-leaf is not
simple. -/
theorem not_isSimpleDiskLeaf_threeLines_zero :
    ¬ (edgeTree threeLines exChart_mem_threeLines).toBoxedClasper.IsSimpleDiskLeaf (0 : Fin 2) :=
  not_isSimpleDiskLeaf_edgeTree_zero_of_mem _ _ (Or.inl rfl) (Or.inr (Or.inl rfl))

/-- For the three lines the second disk-leaf is simple: only the third line crosses it, in its
centre. -/
theorem isSimpleDiskLeaf_threeLines_one :
    (edgeTree threeLines exChart_mem_threeLines).toBoxedClasper.IsSimpleDiskLeaf (1 : Fin 2) := by
  refine isSimpleDiskLeaf_of_forall_eq _ _ (p := ((0 : ℝ), (26 / 5 : ℂ))) ?_
    (Or.inr (Or.inr rfl)) ?_
  · show ((0 : ℝ), (26 / 5 : ℂ)) ∈ stdFlip false '' stdDisc
    refine ⟨(0, 0), zero_mem_stdDisc, ?_⟩
    rw [stdFlip_false]
    simp
  · show ∀ q ∈ stdFlip false '' stdDisc, q ∈ threeLines → q = ((0 : ℝ), (26 / 5 : ℂ))
    rintro _ ⟨q, hq, rfl⟩ h
    rw [stdFlip_false] at h ⊢
    have hre : q.2.re ≤ 2 := by
      by_contra hlt
      exact notMem_stdDisc_of_two_lt (not_le.1 hlt) hq
    rcases h with h | h | h
    · have h2 : (26 / 5 : ℂ) - q.2 = 0 := h
      have h3 : q.2 = 26 / 5 := by linear_combination -h2
      rw [h3] at hre
      norm_num at hre
    · have h2 : (26 / 5 : ℂ) - q.2 = 1 / 4 := h
      have h3 : q.2 = 99 / 20 := by linear_combination -h2
      rw [h3] at hre
      norm_num at hre
    · have h2 : (26 / 5 : ℂ) - q.2 = 26 / 5 := h
      have h3 : q.2 = 0 := by linear_combination -h2
      exact Prod.ext hq.1 (by simp [h3])

/-- The Y-tree with its disc read as a box: a disk-leaf whose chart meets `γ` exactly in the
vertical segment over its centre is simple, whichever end of the box is the output end. -/
theorem isSimpleDiskLeaf_yBox (γ : Set (ℝ × ℂ)) (hn : ∀ p ∈ nodeDomain, p ∉ γ)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F) (k d : Fin 3)
    (h : ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 = 0) :
    (yBox γ hn hd k).IsSimpleDiskLeaf d :=
  ⟨_, yTree_diskLeaf_inter (hn := hn) (hd := hd) d h⟩

/-- The Y-tree with its disc read as a box, for the three loops through the centres of its
disk-leaves: all three disk-leaves are simple. -/
theorem isSimpleDiskLeaf_yBox_yLoops (hn : ∀ p ∈ nodeDomain, p ∉ yLoops.carrier)
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ yLoops.carrier ↔ p.2 ∈ F)
    (k d : Fin 3) : (yBox yLoops.carrier hn hd k).IsSimpleDiskLeaf d :=
  isSimpleDiskLeaf_yBox _ hn hd k d fun _ hp => slotRot_stdFlip_mem_carrier_yLoops_iff d hp

/-- The Y-tree with its disc read as a box, for the empty set: no disk-leaf is simple. -/
theorem not_isSimpleDiskLeaf_yBox_empty (hn : ∀ p ∈ nodeDomain, p ∉ (∅ : Set (ℝ × ℂ)))
    (hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ (∅ : Set (ℝ × ℂ)) ↔ p.2 ∈ F)
    (k d : Fin 3) : ¬ (yBox ∅ hn hd k).IsSimpleDiskLeaf d :=
  not_isSimpleDiskLeaf_empty (yBox ∅ hn hd k) d

end BoxedClasper

end Clasper
