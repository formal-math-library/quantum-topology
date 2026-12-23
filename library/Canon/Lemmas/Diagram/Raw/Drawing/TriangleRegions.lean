/-
The regions next to the face of a third move and their images after the move.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.EnclosedFace
import Canon.Lemmas.Diagram.Raw.Drawing.StraightStretch
import Canon.Lemmas.Diagram.Raw.Drawing.TriangleChange

/-!
# The regions at a triangle that is slid

The face of a triangle change touches nothing but the three darts that begin its sides, and it is
not the outside.  A map of values that keeps the winding numbers outside the set of the change
sends the region at a dart off the sides to the region at the dart that it becomes.

## Main results

* `Diagram.RawPD.ComplexDrawing.TriangleChange.face_value`: the inner region;
* `Diagram.RawPD.ComplexDrawing.TriangleChange.regionMap_slid`: the regions outside.
-/

open Set Filter ComplexCurve
open scoped Topology

noncomputable section

namespace Diagram.RawPD.ComplexDrawing.TriangleChange

variable {P P' : RawPD} {o : P.Orientation} {o' : P'.Orientation} {k k' : ℕ}
  {A : P.ComplexDrawing o k} {B : P'.ComplexDrawing o' k'} (W : TriangleChange A B)

theorem crossing_eq {i l : Fin 3} (h : (W.corner i).1 = (W.corner l).1) : i = l :=
  W.crossing_injective h

/-- The dart opposite a corner is on no side. -/
theorem not_onSide_opp (i : Fin 3) : ¬ OnSide W.corner (P.opp (W.corner i)) := by
  rintro ⟨l, h | h⟩
  · obtain rfl := W.crossing_eq (congrArg Prod.fst h :)
    exact (by decide : ∀ p : ZMod 4, p + 2 ≠ p) _ (congrArg Prod.snd h)
  · obtain rfl := W.crossing_eq (congrArg Prod.fst h :)
    exact (by decide : ∀ p : ZMod 4, p + 2 ≠ p + 1) _ (congrArg Prod.snd h)

/-- The dart opposite the start of a side is on no side. -/
theorem not_onSide_opp_rot (i : Fin 3) : ¬ OnSide W.corner (P.opp (P.rot (W.corner i))) := by
  rintro ⟨l, h | h⟩
  · obtain rfl := W.crossing_eq (congrArg Prod.fst h :)
    exact (by decide : ∀ p : ZMod 4, p + 1 + 2 ≠ p) _ (congrArg Prod.snd h)
  · obtain rfl := W.crossing_eq (congrArg Prod.fst h :)
    exact (by decide : ∀ p : ZMod 4, p + 1 + 2 ≠ p + 1) _ (congrArg Prod.snd h)

theorem rot_ne_corner (i l : Fin 3) : P.rot (W.corner i) ≠ W.corner l := fun h => by
  obtain rfl := W.crossing_eq (congrArg Prod.fst h :)
  exact (by decide : ∀ p : ZMod 4, p + 1 ≠ p) _ (congrArg Prod.snd h)

theorem edge_corner (i : Fin 3) : P.edge (W.corner i) = P.rot (W.corner (i - 1)) := by
  conv_lhs => rw [← sub_add_cancel i 1, ← W.side (i - 1), P.edge_edge]

variable {ι ι' : Type} [DecidableEq ι] [Finite ι] [DecidableEq ι'] [Finite ι'] {L L' : ℕ}
  (M : A.PartData ι L) (M' : B.PartData ι' L')

omit [DecidableEq ι'] [Finite ι'] in
/-- **The region inside the face**: it is not the outside, only the starts of the sides are at it
and no free curve. -/
theorem face_value :
    M.sideValue (P.rot (W.corner 0)) ≠ 0 ∧
      (∀ d, M.sideValue d = M.sideValue (P.rot (W.corner 0)) → ∃ i, d = P.rot (W.corner i)) ∧
      ∀ j, M.innerValue j ≠ M.sideValue (P.rot (W.corner 0)) ∧
        M.outerValue j ≠ M.sideValue (P.rot (W.corner 0)) := by
  let face : P.Dart → Prop := fun e => ∃ i, e = P.rot (W.corner i)
  have hface : ∀ e, face (P.rot (P.edge e)) ↔ face e := fun e => by
    constructor
    · rintro ⟨i, h⟩
      have h' : P.edge e = W.corner i :=
        Prod.ext (congrArg Prod.fst h :) (add_right_cancel (congrArg Prod.snd h :))
      exact ⟨i - 1, by rw [← W.edge_corner, ← h', P.edge_edge]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i + 1, by rw [W.side]⟩
  have hpiece : ∀ i, M.piece (W.corner i).1 = M.piece (W.corner 0).1 := by
    have h : ∀ i, M.piece (W.corner (i + 1)).1 = M.piece (W.corner i).1 := fun i => by
      rw [← W.side i]; exact M.isPieceMap.edge (P.rot (W.corner i))
    intro i
    fin_cases i
    exacts [rfl, h 0, (h 1).trans (h 0)]
  have hne : ¬ face (P.edge (P.rot (W.corner 0))) := by
    rintro ⟨i, h⟩
    rw [W.side] at h
    exact W.rot_ne_corner i _ h.symm
  have hrot : P.rot (P.rot (W.corner 0)) = P.opp (W.corner 0) :=
    Prod.ext rfl ((by decide : ∀ p : ZMod 4, p + 1 + 1 = p + 2) (W.corner 0).2)
  obtain ⟨θ, hθ, hout⟩ := W.exists_arcPoint_notMem _ (W.not_onSide_opp 0)
  rw [← hrot] at hθ hout
  obtain ⟨h0, hside, hfree⟩ := M.sideValue_ne_of_enclosed W.isCompact W.isPreconnected_compl face
    hface (fun e e' he he' => by
      obtain ⟨i, rfl⟩ := he
      obtain ⟨l, rfl⟩ := he'
      exact (hpiece i).trans (hpiece l).symm)
    (fun e he => by obtain ⟨i, rfl⟩ := he; exact W.edgeSet_side i)
    (d := P.rot (W.corner 0)) ⟨0, rfl⟩ hne hθ hout
  refine ⟨h0, fun d hd => ?_, fun j => hfree j ⟨0, W.notMem_of_forall_ne _
    (fun d => M.comp_ne_free d j) 0⟩⟩
  by_cases h : OnSide W.corner d
  · obtain ⟨i, rfl | rfl⟩ := h
    · refine absurd ?_ (hside _ (W.exists_arcPoint_notMem _ (W.not_onSide_opp (i - 1))))
      rw [← hd, ← M.sideValue_rot_edge (W.corner i), W.edge_corner]
      exact congrArg M.sideValue
        (Prod.ext rfl ((by decide : ∀ p : ZMod 4, p + 2 = p + 1 + 1) (W.corner (i - 1)).2))
    · exact ⟨i, rfl⟩
  · exact absurd hd (hside d (W.exists_arcPoint_notMem d h))

/-- **The regions outside.**  The region at a dart off the sides becomes the region at the dart to
which it moves. -/
theorem regionMap_slid {g : (ι ⊕ Fin L → (P.Dart → ℤ) → ℤ) → (ι' ⊕ Fin L' → (P'.Dart → ℤ) → ℤ)}
    (hg : ∀ x, (∀ p, x ∉ M.partSet p) → x ∉ W.K → (∀ p, x ∉ M'.partSet p) ∧
      g (fun p => M.partWinding p x) = fun p => M'.partWinding p x)
    {d : P.Dart} (hd : ¬ OnSide W.corner d) : g (M.sideValue d) = M'.sideValue (W.slid d) := by
  obtain ⟨θ, hθ, hout⟩ := W.exists_arcPoint_notMem d hd
  obtain ⟨θ', hθ', hpt, hvel⟩ := W.arcPoint_slid hd hθ hout
  set v : ℂ := o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ)
  have hs : o'.sgn (W.slid d) = o.sgn d := by simp only [Orientation.sgn, W.out_slid]
  have hv : v ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 fun h0 => by
    rcases o.sgn_eq_or d with h | h <;> rw [h] at h0 <;> norm_num at h0) (A.velocity_ne_zero _ _)
  have hw : cross v (-(v * Complex.I)) < 0 := by
    rw [cross_neg_right, cross_mul_self_left, Complex.I_im, mul_one, neg_lt_zero]
    exact Complex.normSq_pos.2 hv
  obtain ⟨ε, ⟨-, hA⟩, -, hB⟩ := ((M.eventually_eq_regionMap M' W.isCompact.isClosed hg hθ hout
    (w := -(v * Complex.I)) hw).and (M'.eventually_partWinding_eq_sideValue hθ'
      (w := -(v * Complex.I)) (by rw [hvel, hs]; exact hw))).exists
  rw [← hA, ← funext hB]
  exact congrArg (fun z => fun p => M'.partWinding p (z + ε * -(v * Complex.I))) hpt.symm

end Diagram.RawPD.ComplexDrawing.TriangleChange

end
