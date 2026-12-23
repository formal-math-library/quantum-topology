import Canon.Bridge.Proofs.BarNatan.StateCircles
import Canon.Bridge.Proofs.BarNatan.StepData
import Canon.Lemmas.BarNatan.RegionCocycle

/-!
# The left colouring of a record of a link diagram

A record of an oriented link diagram knows its regions, and these have one colouring by two
colours that changes across every arc and closed curve and is `false` at the base point of the
disk. Read on the left of each strand, it is a left colouring of the translated code.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.regionColour`: the colouring of the regions.
* `BarNatan.OrientedTangleDiagram.leftColour`: the colour on the left at each slot and free
  circle, with `BarNatan.OrientedTangleDiagram.isLeftColouring_leftColour`.
-/

open CombinatorialMapB

namespace BarNatan.OrientedTangleDiagram

variable (X : OrientedTangleDiagram [])

/-- The two colours of a checkerboard colouring exist on the regions of a record and can be
normalised at the base point of the disk. -/
theorem exists_regionColour : ∃ f : Fin X.regions → Bool, f (X.base none) = false ∧
    (∀ x, f (X.region (X.arcs.pair x)) = !f (X.region x)) ∧
    ∀ l, ¬((X.sides l).map f).IsDiag := by
  obtain ⟨hG, hface, -, hconn, hcard⟩ := X.isRegions
  have hz : (fun _ => 1 : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0 → ZMod 2) ∈
      oneCycles (ZMod 2) (ArcDiagram.rotPerm (Fin X.numCrossings) (fun _ => 4) 0)
        X.arcs.pairPerm := by
    refine mem_oneCycles X.arcs.pair_pair X.arcs.pair_ne (fun _ => (CharTwo.neg_eq _).symm)
      fun u hu => ?_
    simp only [mul_one, Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
      Fintype.sum_sigma, Fin.sum_univ_four]
    refine Finset.sum_eq_zero fun c _ => ?_
    have h : ∀ p : Fin 4, u (Sum.inr ⟨c, p + 1⟩) = u (Sum.inr ⟨c, p⟩) := fun p => by
      simpa [ArcDiagram.rotPerm, finRotate_apply] using hu (Sum.inr ⟨c, p⟩)
    rw [show (3 : Fin 4) = 2 + 1 from rfl, h, show (2 : Fin 4) = 1 + 1 from rfl, h,
      show (1 : Fin 4) = 0 + 1 from rfl, h]
    linear_combination (2 * u (Sum.inr ⟨c, 0⟩)) * CharTwo.two_eq_zero (R := ZMod 2)
  obtain ⟨g, hg⟩ := ArcDiagram.exists_regionCoboundary_eq (sides := X.sides) hG (X.base none)
    hface hconn hcard hz fun _ => 1
  have hflip : ∀ a b c : ZMod 2, a + b = 1 → decide (b ≠ c) = !decide (a ≠ c) := by decide
  refine ⟨fun r => decide (g r ≠ g (X.base none)), by simp, fun x => ?_, fun l => ?_⟩
  · exact hflip _ _ _ (congrFun (congrArg Prod.fst hg) x)
  · have h := congrFun (congrArg Prod.snd hg) l
    rw [ArcDiagram.regionCoboundary_snd] at h
    revert h
    induction X.sides l using Sym2.ind with
    | _ a b =>
      rw [sideSum_mk, Sym2.map_mk, Sym2.mk_isDiag_iff]
      intro h
      rw [hflip _ _ (g (X.base none)) h]
      cases decide (g a ≠ g (X.base none)) <;> decide

/-- The checkerboard colour of each region, `false` at the base point of the disk. -/
noncomputable def regionColour : Fin X.regions → Bool := X.exists_regionColour.choose

/-- The region at the base point has the colour `false`. -/
theorem regionColour_base : X.regionColour (X.base none) = false :=
  X.exists_regionColour.choose_spec.1

/-- The regions on the two sides of an arc have different colours. -/
theorem regionColour_pair (x : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0) :
    X.regionColour (X.region (X.arcs.pair x)) = !X.regionColour (X.region x) :=
  X.exists_regionColour.choose_spec.2.1 x

/-- The two sides of a closed curve have different colours. -/
theorem not_isDiag_regionColour_sides (l : Fin X.arcs.loops) :
    ¬((X.sides l).map X.regionColour).IsDiag :=
  X.exists_regionColour.choose_spec.2.2 l

/-- A normalised checkerboard colouring of the regions is the colouring of the regions. -/
theorem eq_regionColour {f : Fin X.regions → Bool} (h₀ : f (X.base none) = false)
    (h₁ : ∀ x, f (X.region (X.arcs.pair x)) = !f (X.region x))
    (h₂ : ∀ l, ¬((X.sides l).map f).IsDiag) : f = X.regionColour := by
  funext r
  have h := X.isRegions.2.2.2.1 (fun r => f r ^^ X.regionColour r)
    (fun x => by simp only [h₁, X.regionColour_pair, Bool.not_bne_not]) (fun l => by
      have hf := h₂ l
      have hc := X.not_isDiag_regionColour_sides l
      revert hf hc
      induction X.sides l using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, Sym2.mk_isDiag_iff]
        cases f a <;> cases f b <;> cases X.regionColour a <;> cases X.regionColour b <;> simp)
    r (X.base none)
  rw [h₀, X.regionColour_base] at h
  simpa using h

/-- The region at the corner that precedes the next dart at a crossing has the other colour. -/
theorem regionColour_succ (c : Fin X.numCrossings) (p : Fin 4) :
    X.regionColour (X.region (Sum.inr ⟨c, p + 1⟩)) =
      !X.regionColour (X.region (Sum.inr ⟨c, p⟩)) := by
  have h := X.isRegions.2.1 (X.arcs.pair (Sum.inr ⟨c, p⟩))
  rw [X.arcs.pair_pair] at h
  have hrot : ArcDiagram.rotPerm (Fin X.numCrossings) (fun _ => 4) 0 (Sum.inr ⟨c, p⟩) =
      Sum.inr ⟨c, p + 1⟩ := by
    simp [ArcDiagram.rotPerm]
  rw [← hrot]
  exact (congrArg X.regionColour h).trans (X.regionColour_pair _)

/-- The colour on the left of the strand at a marked point. -/
noncomputable def pointLeftColour (x : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0) : Bool :=
  X.regionColour (X.region x) ^^ X.start x

/-- The two ends of an arc have one colour on their left. -/
theorem pointLeftColour_pair (x : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0) :
    X.pointLeftColour (X.arcs.pair x) = X.pointLeftColour x := by
  simp [pointLeftColour, X.regionColour_pair, X.start_pair]

/-- The colour of the region on the left at each slot and free circle of the translated code. -/
noncomputable def leftColour : Canon.LinkHomology.MarkedPoint X.linkCode.toUnorientedDiagram →
    Bool :=
  Sum.elim
    (fun x => X.pointLeftColour
      (Sum.inr ⟨((toPD X).slotDart (toOrientation X) x).1,
        ((toPD X).slotDart (toOrientation X) x).2⟩))
    fun l => X.regionColour (X.left l)

/-- The colour on the left of a free circle is that of its left region. -/
theorem leftColour_inr (l : Fin X.arcs.loops) :
    X.leftColour (Sum.inr l) = X.regionColour (X.left l) := rfl

/-- The colour on the left at a slot, read at its dart. -/
theorem leftColour_inl (x : Fin X.numCrossings × Fin 4) :
    X.leftColour (Sum.inl x) = X.pointLeftColour
      (Sum.inr ⟨((toPD X).slotDart (toOrientation X) x).1,
        ((toPD X).slotDart (toOrientation X) x).2⟩) := rfl

/-- The colours on the left form a left colouring of the translated code. -/
theorem isLeftColouring_leftColour : X.linkCode.IsLeftColouring X.leftColour where
  edge x := by
    erw [leftColour_inl, leftColour_inl, Diagram.PD.slotDart_toLinkDiagram_edge]
    exact (congrArg X.pointLeftColour (inr_dartOf _)).trans (X.pointLeftColour_pair _)
  turn x := by
    obtain ⟨c, s⟩ := x
    have he : (toPD X).slotDart (toOrientation X) (c, s + 1) =
        (((toPD X).slotDart (toOrientation X) (c, s)).1,
          ((toPD X).slotDart (toOrientation X) (c, s)).2 + 1) := by
      refine Prod.ext rfl ?_
      show _ + _ = _ + _ + 1
      rw [map_add, map_one, add_assoc]
    have ho : ∀ y, X.linkCode.isOutgoing y =
        (toOrientation X).out ((toPD X).slotDart (toOrientation X) y) := fun y =>
      ((toPD X).out_slotDart (toOrientation X) y).symm
    have key : ∀ (k : Fin X.numCrossings) (p : Fin 4), X.pointLeftColour (Sum.inr ⟨k, p + 1⟩) =
        !((X.pointLeftColour (Sum.inr ⟨k, p⟩) ^^ X.start (Sum.inr ⟨k, p⟩)) ^^
          X.start (Sum.inr ⟨k, p + 1⟩)) := fun k p => by
      simp [pointLeftColour, X.regionColour_succ]
    rw [show X.linkCode.turn (c, s) = (c, s + 1) from rfl, ho, ho]
    erw [leftColour_inl, leftColour_inl, he]
    exact key _ _

end BarNatan.OrientedTangleDiagram
