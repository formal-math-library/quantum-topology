import Canon.Bridge.Proofs.Diagram.OrientedCode
import Canon.KhovanovRozansky.LinkHomology
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.Resolution

/-!
# The marks of a link diagram and of its translation

With one mark on each arc and one on each circle without crossings, the marks of an oriented code
are those of the translated code, and the four marks next to a crossing correspond in order.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open Canon.LinkHomology.KhovanovRozansky (markAt cornerSlot)
open _root_.KhovanovRozansky (Marking linkOrientation outIndex)

variable (D : Diagram.PD) (o : D.Orientation)

/-- One mark on each arc and one on each circle without crossings. -/
def fullMarking : Marking (TangleB.PD.ofLinkCode D) :=
  { Marking.minimal (TangleB.PD.ofLinkCode D) with loopMarks := fun _ => 1 }

/-- The mark of the translated code as a mark of the code. -/
def markMap : Canon.LinkHomology.KhovanovRozansky.Mark (D.toLinkDiagram o) →
    (fullMarking D).Mark (linkOrientation D o) :=
  Sum.elim
    (fun x => (fullMarking D).arcMark (linkOrientation D o)
      ⟨Sum.inl (D.slotDart o x.1), (D.out_slotDart o x.1).trans x.2⟩ (0 : Fin 1))
    fun l => (fullMarking D).loopMark (linkOrientation D o) l (0 : Fin 1)

theorem markMap_bijective : Function.Bijective (markMap D o) := by
  constructor
  · intro u v h
    have h' := congrArg (fun m : (fullMarking D).Mark (linkOrientation D o) =>
      Sum.elim (fun _ => none) (Sum.elim (fun e => some (Sum.inl (β := Fin D.loops) e.1.1))
        fun e => some (Sum.inr e.1)) m) h
    rcases u with ⟨x, hx⟩ | l <;> rcases v with ⟨y, hy⟩ | l'
    · change some (Sum.inl (Sum.inl (D.slotDart o x))) = some (Sum.inl (Sum.inl (D.slotDart o y)))
        at h'
      obtain rfl := (D.slotDart o).injective
        (Sum.inl_injective (Sum.inl_injective (Option.some_injective _ h')))
      rfl
    · exact absurd (Option.some_injective _ h') Sum.inl_ne_inr
    · exact absurd (Option.some_injective _ h') Sum.inr_ne_inl
    · exact congrArg Sum.inr (Sum.inr_injective (Option.some_injective _ h'))
  · rintro (p | ⟨⟨d | p, hd⟩, r⟩ | ⟨l, r⟩)
    · exact isEmptyElim p
    · obtain ⟨x, rfl⟩ := (D.slotDart o).surjective d
      refine ⟨.inl ⟨x, (D.out_slotDart o x).symm.trans hd⟩, ?_⟩
      exact congrArg ((fullMarking D).arcMark (linkOrientation D o) ⟨_, hd⟩)
        (Subsingleton.elim (α := Fin 1) 0 r)
    · exact isEmptyElim p
    · exact ⟨.inr l, congrArg ((fullMarking D).loopMark (linkOrientation D o) l)
        (Subsingleton.elim (α := Fin 1) 0 r)⟩

/-- The marks of the code are the marks of its translation. -/
def markEquiv : (fullMarking D).Mark (linkOrientation D o) ≃
    Canon.LinkHomology.KhovanovRozansky.Mark (D.toLinkDiagram o) :=
  (Equiv.ofBijective _ (markMap_bijective D o)).symm

/-- The only mark on the arc from the dart `d`. -/
theorem arcMarks_eq (d : D.Dart) (hd : (linkOrientation D o).out (Sum.inl d) = true) :
    (fullMarking D).arcMarks (linkOrientation D o) ⟨Sum.inl d, hd⟩ =
      [(fullMarking D).arcMark (linkOrientation D o) ⟨Sum.inl d, hd⟩ (0 : Fin 1)] :=
  rfl

/-- The mark next to a slot. -/
theorem markMap_markAt (x : Fin D.numCrossings × Fin 4) :
    markMap D o (markAt (D.toLinkDiagram o) x) =
      (fullMarking D).nearMark (linkOrientation D o) (Sum.inl (D.slotDart o x)) := by
  unfold markAt Marking.nearMark
  by_cases h : (D.toLinkDiagram o).isOutgoing x = true
  · rw [dif_pos h, dif_pos (show (linkOrientation D o).out (Sum.inl (D.slotDart o x)) = true from
      (D.out_slotDart o x).trans h)]
    rfl
  · rw [dif_neg h, dif_neg (show ¬(linkOrientation D o).out (Sum.inl (D.slotDart o x)) = true from
      fun h' => h ((D.out_slotDart o x).symm.trans h'))]
    have key : ∀ d d' : D.Dart, d = d' → ∀ hd hd',
        (fullMarking D).arcMark (linkOrientation D o) ⟨Sum.inl d, hd⟩ (0 : Fin 1) =
          (fullMarking D).lastMark (linkOrientation D o) ⟨Sum.inl d', hd'⟩ := by
      rintro d _ rfl hd hd'
      rfl
    exact key _ _ (D.slotDart_toLinkDiagram_edge o x) _ _

/-- The crossings that start with the oriented smoothing are the negative ones. -/
theorem isPositive_eq (c : D.Crossing) :
    _root_.KhovanovRozansky.complex.isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c =
      !D.isPositiveAt o c := by
  have key : ∀ (b a₀ a₁ : Bool) (i : ZMod 4),
      i = (if a₀ = true then (if a₁ = true then 0 else 3) else (if a₁ = true then 1 else 2)) →
      (!(decide (i = 1 ∨ i = 3) == b)) = !((a₀ == a₁) != b) := by decide
  exact key (D.oddOver c) (o.out (c, 0)) (o.out (c, 1)) _ rfl

/-- The four corners of a crossing are at the same darts. -/
theorem slotDart_cornerSlot (c : D.Crossing) (k : Fin 4) :
    D.slotDart o (c, cornerSlot (D.toLinkDiagram o) c k) =
      (c, outIndex (linkOrientation D o) c + ![1, 0, 3, 2] k) := by
  have key : ∀ (b a₀ a₁ : Bool) (k : Fin 4),
      (bif b then (bif a₀ then (2 : ZMod 4) else 0) else (bif a₁ then 3 else 1)) +
        (ZMod.finEquiv 4)
          ((if ((a₀ == a₁) != b) = true then ![2, 1, 0, 3] else ![3, 2, 1, 0]) k) =
      (if a₀ = true then (if a₁ = true then 0 else 3) else (if a₁ = true then 1 else 2)) +
        ![1, 0, 3, 2] k := by decide
  exact congrArg (Prod.mk c) (key (D.oddOver c) (o.out (c, 0)) (o.out (c, 1)) k)

/-- The four marks next to a crossing, `x₁, x₂, x₃, x₄`. -/
def cornerMarks (c : D.Crossing) : Fin 4 → (fullMarking D).Mark (linkOrientation D o) :=
  let x := _root_.KhovanovRozansky.complex.crossingMarks (TangleB.PD.ofLinkCode D)
    (linkOrientation D o) (fullMarking D) c
  ![x.1, x.2.1, x.2.2.1, x.2.2.2]

/-- The marks next to a crossing correspond. -/
theorem markEquiv_cornerMarks (c : D.Crossing) (k : Fin 4) :
    markEquiv D o (cornerMarks D o c k) =
      markAt (D.toLinkDiagram o) (c, cornerSlot (D.toLinkDiagram o) c k) := by
  refine (Equiv.symm_apply_eq (Equiv.ofBijective _ (markMap_bijective D o))).2 ?_
  refine ((markMap_markAt D o _).trans
    (congrArg (fun d => (fullMarking D).nearMark (linkOrientation D o) (Sum.inl d))
      (slotDart_cornerSlot D o c k)) |>.trans ?_).symm
  fin_cases k <;> simp [cornerMarks, _root_.KhovanovRozansky.complex.crossingMarks]

/-- With one mark on each circle none is markless. -/
theorem marklessLoops_fullMarking : (fullMarking D).marklessLoops = [] :=
  List.filter_eq_nil_iff.2 fun l _ => by simp [fullMarking]

/-- The arcs between marks are the loops at the circles. -/
theorem arcs_fullMarking : (fullMarking D).arcs (linkOrientation D o) =
    List.ofFn fun l : Fin D.loops => (markMap D o (.inr l), markMap D o (.inr l)) := by
  have h : ∀ d, (fullMarking D).arcsAt (linkOrientation D o) d = [] := by
    rintro (d | p)
    · unfold Marking.arcsAt
      split
      · rw [arcMarks_eq]
        rfl
      · rfl
    · exact isEmptyElim p
  rw [Marking.arcs, List.flatMap_eq_nil_iff.2 fun d _ => h d, List.nil_append]
  refine Eq.trans (congrArg List.flatten (List.ofFn_eq_map
    (f := (fullMarking D).loopArcs (linkOrientation D o)))) ?_
  refine Eq.trans ?_ (List.ofFn_eq_map
    (f := fun l : Fin D.loops => (markMap D o (.inr l), markMap D o (.inr l)))).symm
  induction List.finRange D.loops with
  | nil => rfl
  | cons l L ih => exact congrArg (List.cons _) ih

end Canon.Bridge.KhovanovRozansky
