import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.MarkedCode
import Canon.Lemmas.Diagram.Raw.Relabel
import Canon.Lemmas.Diagram.TurnedEnds

/-!
# Oriented diagrams numbered from the end where the under strand enters

The record word `Diagram.PD.recordCode` of an oriented diagram does not hold the end from which
the four ends of each crossing are numbered, nor the directions of the components without
crossings.  An oriented diagram is *normalised* here when every crossing is numbered from the
end at which the under strand enters and every component without crossings has the direction
`true`.

## Main results

* `Diagram.PD.IsIsoVia.recordList_mapOrientation`, `Diagram.PD.recordCode_turnBy`: such a
  relabelling keeps the records, hence the record word;
* `Diagram.PD.exists_normalised_recordCode_eq`: every oriented diagram has a normalised one with
  the same record word;
* `Diagram.PD.recordCode_injective_of_normalised`: the record word is an injective code of the
  normalised oriented diagrams.
-/

namespace Diagram

namespace PD

open Computability Complexity

/-- The end at which the under strand enters a crossing is the only end of the crossing on the
under strand at which the strand does not leave. -/
theorem eq_underIn_of_isOver_of_out (D : PD) (o : D.Orientation) {d : D.Dart}
    (hov : D.isOver d = false) (hd : o.out d = false) : d = D.underIn o d.1 := by
  have hopp : ∀ x : D.Dart, D.isOver (D.opp x) = D.isOver x := fun x => by
    have e : x.2 + 2 = x.2 + 1 + 1 := by ring
    change D.isOver (x.1, x.2 + 2) = D.isOver (x.1, x.2)
    rw [e, D.isOver_rot, D.isOver_rot, Bool.not_not]
  have h := eq_of_isOver_eq_of_out D o (d := D.opp d) (d' := D.opp (D.underIn o d.1))
    (fst_underIn D o d.1).symm
    (by rw [hopp, hopp, hov, isOver_underIn_eq_false])
    (by rw [o.out_opp, hd]; rfl)
    (by rw [o.out_opp, out_underIn_eq_false]; rfl)
  exact Prod.ext (fst_underIn D o d.1).symm (add_right_cancel (congrArg Prod.snd h))

namespace IsIsoVia

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-- A relabelling carries the end at which the under strand enters a crossing to that end of the
image of the crossing. -/
theorem underIn_mapOrientation (h : D.IsIsoVia D' e r) (o : D.Orientation) (c : D.Crossing) :
    D'.underIn (h.mapOrientation o) (e c) = h.dartEquiv (D.underIn o c) := by
  have h1 : (h.dartEquiv (D.underIn o c)).1 = e c := congrArg e (fst_underIn D o c)
  have h2 := eq_underIn_of_isOver_of_out D' (h.mapOrientation o) (d := h.dartEquiv (D.underIn o c))
    (by rw [h.isOver_dartEquiv, isOver_underIn_eq_false])
    (by rw [h.mapOrientation_out, out_underIn_eq_false])
  rw [h1] at h2
  exact h2.symm

/-- A relabelling carries the end at which an edge leaves a crossing to that end. -/
theorem leavingEnd_mapOrientation (h : D.IsIsoVia D' e r) (o : D.Orientation) (d : D.Dart) :
    D'.leavingEnd (h.mapOrientation o) (h.dartEquiv d) = h.dartEquiv (D.leavingEnd o d) := by
  unfold leavingEnd
  rw [h.mapOrientation_out, h.edge_dartEquiv]
  split_ifs <;> rfl

/-- A relabelling that keeps the numbers of the crossings keeps the labels of the edges. -/
theorem edgeLabel_mapOrientation (h : D.IsIsoVia D' e r) (he : ∀ c, (e c : ℕ) = c)
    (o : D.Orientation) (d : D.Dart) :
    D'.edgeLabel (h.mapOrientation o) (h.dartEquiv d) = D.edgeLabel o d := by
  unfold edgeLabel
  rw [h.leavingEnd_mapOrientation, h.isOver_dartEquiv]
  exact congrArg (2 * · + _) (he _)

/-- A relabelling that keeps the numbers of the crossings keeps the records of the crossings. -/
theorem recordList_mapOrientation (h : D.IsIsoVia D' e r) (he : ∀ c, (e c : ℕ) = c)
    (o : D.Orientation) (c : D.Crossing) :
    D'.recordList (h.mapOrientation o) (e c) = D.recordList o c := by
  unfold recordList
  rw [h.underIn_mapOrientation, h.rot_dartEquiv, h.opp_dartEquiv, h.rot_dartEquiv,
    h.sign_mapOrientation, h.edgeLabel_mapOrientation he, h.edgeLabel_mapOrientation he,
    h.edgeLabel_mapOrientation he, h.edgeLabel_mapOrientation he]

end IsIsoVia

/-- **The record word does not depend on the names of the ends at the crossings**: the code with
the ends at each crossing renamed by a turn has the same word. -/
theorem recordCode_turnBy (D : PD) (o : D.Orientation) (r : D.Crossing → ZMod 4) :
    (D.turnBy r).recordCode ((D.isIsoVia_turnBy r).mapOrientation o) = D.recordCode o := by
  have hrec : (D.turnBy r).recordList ((D.isIsoVia_turnBy r).mapOrientation o) =
      D.recordList o :=
    funext fun c => (D.isIsoVia_turnBy r).recordList_mapOrientation (fun _ => rfl) o c
  unfold recordCode
  rw [hrec]
  rfl

/-- **Every oriented diagram has a normalised one with the same record word**: renaming the ends
at each crossing from the end at which the under strand enters, and giving the components
without crossings the direction `true`, changes neither the word nor the number of
components. -/
theorem exists_normalised_recordCode_eq (D : PD) (o : D.Orientation) :
    ∃ (D' : PD) (o' : D'.Orientation),
      (∀ c, D'.isOver ((c, 0) : Fin D'.numCrossings × ZMod 4) = false ∧
        o'.out ((c, 0) : Fin D'.numCrossings × ZMod 4) = false) ∧
      (∀ i, o'.loopDir i = true) ∧ D'.recordCode o' = D.recordCode o ∧
      D'.numComponentsB = D.numComponentsB := by
  let r : D.Crossing → ZMod 4 := fun c => -(D.underIn o c).2
  have h := D.isIsoVia_turnBy r
  have hu : ∀ c : D.Crossing, h.dartEquiv (D.underIn o c) = (c, 0) := fun c => by
    have h1 := fst_underIn D o c
    refine Prod.ext h1 ?_
    change (D.underIn o c).2 + r (D.underIn o c).1 = 0
    rw [h1]
    exact add_neg_cancel _
  refine ⟨D.turnBy r, { h.mapOrientation o with loopDir := fun _ => true }, fun c => ⟨?_, ?_⟩,
    fun _ => rfl, ?_, h.numComponents_eq.symm⟩
  · have h1 := h.isOver_dartEquiv (D.underIn o c)
    rw [hu c] at h1
    exact h1.trans (isOver_underIn_eq_false D o c)
  · have h1 := h.mapOrientation_out o (D.underIn o c)
    rw [hu c] at h1
    exact h1.trans (out_underIn_eq_false D o c)
  · exact (rfl : (D.turnBy r).recordCode { h.mapOrientation o with loopDir := fun _ => true } =
      (D.turnBy r).recordCode (h.mapOrientation o)).trans (D.recordCode_turnBy o r)

/-- **The record word is an injective code of the normalised oriented diagrams**: those in which
every crossing is numbered from the end at which the under strand enters and every component
without crossings has the direction `true`. -/
theorem recordCode_injective_of_normalised :
    Function.Injective fun x : {x : Σ D : PD, D.Orientation //
        (∀ c, x.1.isOver ((c, 0) : Fin x.1.numCrossings × ZMod 4) = false ∧
          x.2.out ((c, 0) : Fin x.1.numCrossings × ZMod 4) = false) ∧
        ∀ i, x.2.loopDir i = true} => x.1.1.recordCode x.1.2 := by
  rintro ⟨⟨D, o⟩, hs, hd⟩ ⟨⟨D', o'⟩, hs', hd'⟩ h
  have hcode : D.recordCode o = D'.recordCode o' := h
  have hlist := natListCode_inj.1 hcode
  have hn : D.numCrossings = D'.numCrossings := (List.cons.inj hlist).1
  have hl : D.loops = D'.loops := by
    have h2 := congrArg List.length hlist
    simp only [List.length_cons, List.length_append, List.length_flatMap, List.length_replicate,
      recordList, List.length_nil, List.map_const', List.sum_replicate, List.length_finRange,
      smul_eq_mul, hn] at h2
    omega
  refine Subtype.ext (sigma_eq_of_recordCode_eq_of_marks D D' o o' hcode ?_ ?_ ?_)
  · refine List.ext_getElem (by simp [hn]) fun i h1 h2 => ?_
    simp only [List.getElem_ofFn]
    exact (hs _).1.trans (hs' _).1.symm
  · refine List.ext_getElem (by simp [hn]) fun i h1 h2 => ?_
    simp only [List.getElem_ofFn]
    exact (hs _).2.trans (hs' _).2.symm
  · refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    simp only [List.getElem_ofFn]
    exact (hd _).trans (hd' _).symm

end PD

end Diagram
