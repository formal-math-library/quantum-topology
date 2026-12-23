/-
Tests of isthmuses and of reduced link diagrams.
-/
import Canon.Diagram.Isthmus
import Canon.Diagram.Reduced
import Canon.Diagram.Reduced.Sanity
import Canon.Lemmas.Homfly.Examples
import Canon.Lemmas.Diagram.CurlChain
import Canon.Lemmas.Diagram.CutCrossing
import Canon.Lemmas.Diagram.Iso

/-!
# Tests of isthmuses and of reduced diagrams

* The walk around the regions: on the standard diagram of the trefoil it closes up after two steps
  around each of the three lobes and after three steps around the middle region and around the
  outer region.
* Isthmuses: the crossing of a diagram of the unknot with one crossing, where three regions meet;
  every crossing of a chain of three such curls, the middle one being joined to itself by no arc;
  the curl added to a trefoil, and none of the three other crossings.  The trefoils, the Hopf
  link, the figure-eight knot and the knot `8_19` have none.
* A crossing joined to itself by an arc is an isthmus; a crossing is an isthmus exactly when fewer
  than four regions meet at it, and, in a connected planar diagram, exactly when cutting it out
  disconnects the diagram.
* A diagram is reduced exactly when four regions meet at every crossing and, if it is connected
  and planar, exactly when it is not reducible in the sense of cutting out a crossing.
* Neither notion depends on which strand passes over, nor on the numbering of the crossings.
* Both agree with `Diagram.PD.IsNugatory` and `Diagram.PD.IsReduced`.
-/

namespace Diagram

namespace PD

namespace IsthmusSanity

open LinkPoly

/-! ### The walk around the regions -/

/-- One step of the walk: along the arc, then to the next dart counterclockwise. -/
theorem nextCorner_apply (D : PD) (d : D.Dart) : D.nextCorner d = D.rot (D.edge d) := rfl

/-- The closed walks are as many as the faces that enter the test of planarity. -/
theorem numCycles_nextCorner (D : PD) : numCycles D.nextCorner = D.numFaces := rfl

/-- The regions of the standard diagram of the trefoil: six corners lie in regions with two
corners, the three lobes, and the other six in regions with three corners, the middle region and
the outer region. -/
theorem trefoilLeft_corners :
    (Finset.univ.filter fun d : HomflyExample.trefoilLeft.Dart =>
      (HomflyExample.trefoilLeft.nextCorner ^ 2) d = d).card = 6 ∧
    (Finset.univ.filter fun d : HomflyExample.trefoilLeft.Dart =>
      (HomflyExample.trefoilLeft.nextCorner ^ 3) d = d).card = 6 := by
  decide

/-- In the diagram of the unknot with one crossing each of the two lobes is a region with a single
corner, and the outer region has the other two corners, which are opposite. -/
theorem kinkPos_corners (c : HomflyExample.kinkPos.Crossing) :
    (Finset.univ.filter fun d : HomflyExample.kinkPos.Dart =>
      HomflyExample.kinkPos.nextCorner d = d).card = 2 ∧
    HomflyExample.kinkPos.nextCorner (c, 0) = (c, 2) ∧
    HomflyExample.kinkPos.nextCorner (c, 2) = (c, 0) := by
  revert c
  decide

/-! ### Isthmuses -/

/-- The crossing of a diagram of the unknot with one crossing is an isthmus, whichever strand
passes over. -/
theorem kink_isIsthmus :
    (∀ c, HomflyExample.kinkPos.IsIsthmus c) ∧ ∀ c, HomflyExample.kinkNeg.IsIsthmus c := by
  decide

/-- Three regions meet at the crossing of a diagram of the unknot with one crossing. -/
theorem kinkPos_card_regions (c : HomflyExample.kinkPos.Crossing) :
    (Finset.univ.image fun i : ZMod 4 => Finset.univ.filter fun d : HomflyExample.kinkPos.Dart =>
      HomflyExample.kinkPos.nextCorner.SameCycle (c, i) d).card = 3 := by
  revert c
  decide

/-- The standard diagram of the left-handed trefoil has no isthmus. -/
theorem trefoilLeft_not_isIsthmus (c : HomflyExample.trefoilLeft.Crossing) :
    ¬ HomflyExample.trefoilLeft.IsIsthmus c := by
  revert c
  decide

/-- The standard diagram of the Hopf link has no isthmus, although its eight corners lie in four
regions only. -/
theorem hopf_not_isIsthmus (c : HomflyExample.hopf.Crossing) :
    ¬ HomflyExample.hopf.IsIsthmus c ∧ HomflyExample.hopf.numFaces = 4 := by
  revert c
  decide

/-- Every crossing of the chain of three curls is an isthmus, also the middle one, which no arc
joins to itself. -/
theorem curlChain_isIsthmus (c : Example.curlChain.Crossing) : Example.curlChain.IsIsthmus c := by
  revert c
  decide +kernel

/-- The only isthmus of the trefoil with a curl is the crossing of the curl. -/
theorem curledTrefoil_isIsthmus_iff (c : Example.curledTrefoil.Crossing) :
    Example.curledTrefoil.IsIsthmus c ↔ c.val = 3 := by
  revert c
  decide +kernel

/-- A crossing joined to itself by an arc is an isthmus. -/
theorem isIsthmus_of_edge_fst_eq (D : PD) {c : D.Crossing} {k : ZMod 4}
    (h : (D.edge (c, k)).1 = c) : D.IsIsthmus c :=
  D.exists_sameCycle_of_edge_fst_eq h

/-- A crossing is an isthmus exactly when fewer than four regions meet at it: the sets of corners
met by the closed walks through its four corners are fewer than four. -/
theorem isIsthmus_iff_card_lt (D : PD) (c : D.Crossing) :
    D.IsIsthmus c ↔ (Finset.univ.image fun i : ZMod 4 => Finset.univ.filter fun d : D.Dart =>
      D.nextCorner.SameCycle (c, i) d).card < 4 := by
  classical
  set f : ZMod 4 → Finset D.Dart :=
    fun i => Finset.univ.filter fun d : D.Dart => D.nextCorner.SameCycle (c, i) d with hf
  have h4 : (Finset.univ : Finset (ZMod 4)).card = 4 := by
    rw [Finset.card_univ, ZMod.card]
  have hle : (Finset.univ.image f).card ≤ 4 := le_trans Finset.card_image_le (le_of_eq h4)
  have hinj : (Finset.univ.image f).card = 4 ↔ Function.Injective f := by
    constructor
    · intro h
      have := Finset.card_image_iff.1 (h.trans h4.symm)
      rwa [Finset.coe_univ, Set.injOn_univ] at this
    · intro h
      rw [Finset.card_image_of_injective _ h, h4]
  have hfe : ∀ i j : ZMod 4, f i = f j ↔ D.nextCorner.SameCycle (c, i) (c, j) := by
    intro i j
    constructor
    · intro h
      have hj : (c, j) ∈ f j := by
        rw [hf]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl _ _⟩
      rw [← h, hf] at hj
      exact (Finset.mem_filter.1 hj).2
    · intro h
      rw [hf]
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hd => h.symm.trans hd, fun hd => h.trans hd⟩
  have hist : D.IsIsthmus c ↔ ¬ Function.Injective f := by
    unfold IsIsthmus
    constructor
    · rintro ⟨i, j, hij, hs⟩ hinj'
      exact hij (hinj' ((hfe i j).2 hs))
    · intro hn
      rw [Function.Injective] at hn
      push Not at hn
      obtain ⟨i, j, hfij, hij⟩ := hn
      exact ⟨i, j, hij, (hfe i j).1 hfij⟩
  rw [hist, ← hinj]
  omega

/-- `Diagram.PD.IsIsthmus` agrees with `Diagram.PD.IsNugatory`. -/
theorem isIsthmus_iff_isNugatory (D : PD) (c : D.Crossing) : D.IsIsthmus c ↔ D.IsNugatory c :=
  Iff.rfl

/-- In a connected planar diagram a crossing is an isthmus exactly when the picture left after
cutting out a small disc about it is not in one piece. -/
theorem isIsthmus_iff_one_lt_numPiecesWithout (D : PD) (hP : D.IsPlanar) (hC : D.IsConnected)
    (c : D.Crossing) : D.IsIsthmus c ↔ 1 < D.numPiecesWithout c :=
  ReducedSanity.isNugatory_iff_one_lt_numPiecesWithout D hP hC c

/-- Whether a crossing is an isthmus does not depend on which strands pass over. -/
theorem isIsthmus_mirror (D : PD) (c : D.Crossing) : D.mirror.IsIsthmus c ↔ D.IsIsthmus c :=
  Iff.rfl

/-- Changing a crossing does not change the isthmuses. -/
theorem isIsthmus_crossingChange (D : PD) (c' c : D.Crossing) :
    (D.crossingChange c').IsIsthmus c ↔ D.IsIsthmus c :=
  Iff.rfl

/-! ### Reduced diagrams -/

/-- `Diagram.PD.IsIsthmusFree` agrees with `Diagram.PD.IsReduced`. -/
theorem isIsthmusFree_iff_isReduced (D : PD) : D.IsIsthmusFree ↔ D.IsReduced :=
  Iff.rfl

/-- The standard diagrams of the two trefoils, of the Hopf link, of the figure-eight knot and of
the knot `8_19` are reduced. -/
theorem standard_isIsthmusFree :
    HomflyExample.trefoilLeft.IsIsthmusFree ∧ HomflyExample.trefoilRight.IsIsthmusFree ∧
      HomflyExample.hopf.IsIsthmusFree ∧ HomflyExample.figureEight.IsIsthmusFree ∧
      HomflyExample.knot819.IsIsthmusFree := by
  decide

/-- Circles without crossings form a reduced diagram. -/
theorem loops_isIsthmusFree (k : ℕ) : (HomflyExample.loops k).IsIsthmusFree :=
  fun c => c.elim0

/-- The diagrams of the unknot with one crossing are not reduced. -/
theorem kink_not_isIsthmusFree :
    ¬ HomflyExample.kinkPos.IsIsthmusFree ∧ ¬ HomflyExample.kinkNeg.IsIsthmusFree := by
  decide

/-- The chain of three curls is not reduced. -/
theorem curlChain_not_isIsthmusFree : ¬ Example.curlChain.IsIsthmusFree :=
  fun h => h ⟨1, by decide⟩ (curlChain_isIsthmus _)

/-- The trefoil with a curl is not reduced, although three of its four crossings are not
isthmuses. -/
theorem curledTrefoil_not_isIsthmusFree : ¬ Example.curledTrefoil.IsIsthmusFree :=
  fun h => h ⟨3, by decide⟩ ((curledTrefoil_isIsthmus_iff _).2 rfl)

/-- A diagram is reduced exactly when four regions meet at every crossing. -/
theorem isIsthmusFree_iff_card_eq (D : PD) :
    D.IsIsthmusFree ↔ ∀ c : D.Crossing, (Finset.univ.image fun i : ZMod 4 =>
      Finset.univ.filter fun d : D.Dart => D.nextCorner.SameCycle (c, i) d).card = 4 := by
  refine forall_congr' fun c => ?_
  rw [isIsthmus_iff_card_lt]
  have hle : (Finset.univ.image fun i : ZMod 4 =>
      Finset.univ.filter fun d : D.Dart => D.nextCorner.SameCycle (c, i) d).card ≤ 4 := by
    refine le_trans Finset.card_image_le (le_of_eq ?_)
    rw [Finset.card_univ, ZMod.card]
  omega

/-- In a reduced diagram no arc joins a crossing to itself. -/
theorem IsIsthmusFree.edge_fst_ne {D : PD} (h : D.IsIsthmusFree) (d : D.Dart) :
    (D.edge d).1 ≠ d.1 :=
  fun hd => h d.1 (isIsthmus_of_edge_fst_eq D hd)

/-- A connected planar diagram is reduced exactly when it is not reducible: cutting out a small
disc about any crossing leaves a picture in one piece. -/
theorem isIsthmusFree_iff_not_isReducible (D : PD) (hP : D.IsPlanar) (hC : D.IsConnected) :
    D.IsIsthmusFree ↔ ¬ D.IsReducible := by
  rw [ReducedSanity.isReducible_iff_not_isReduced D hP hC, not_not]
  exact Iff.rfl

/-- The mirror image of a reduced diagram is reduced. -/
theorem isIsthmusFree_mirror (D : PD) : D.mirror.IsIsthmusFree ↔ D.IsIsthmusFree :=
  Iff.rfl

/-- Being reduced does not depend on the numbering of the crossings and of their darts. -/
theorem isIsthmusFree_congr {D D' : PD} (h : D.Iso D') : D.IsIsthmusFree ↔ D'.IsIsthmusFree :=
  ReducedSanity.isReduced_congr h

end IsthmusSanity

end PD

end Diagram
