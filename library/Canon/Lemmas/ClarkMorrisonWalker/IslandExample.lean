/-
The empty diagram and the circle in the hole of an empty disk, as examples for chain maps.
-/
import Canon.BarNatan.Movie
import Canon.ClarkMorrisonWalker.Cube
import Canon.ClarkMorrisonWalker.StateSurface
import Canon.ClarkMorrisonWalker.StepSurface
import Canon.Lemmas.ClarkMorrisonWalker.BornDisc

/-!
# The empty diagram on an island

With the empty diagram in the only hole of a disk without arcs, every surface between two states
is the empty surface, which is not zero.  From it to the circle on the island every surface in
genus zero is a disc, which is not zero either.

## Main results

* `ClarkMorrisonWalker.IslandExample.ofSurface_ne_zero`.
* `ClarkMorrisonWalker.IslandExample.ofSurface_circle_ne_zero`.
-/

namespace ClarkMorrisonWalker.IslandExample

open BarNatan CategoryTheory Sum

/-- The strings of no further holes. -/
abbrev noStrings : Fin 0 → List Bool := fun i => i.elim0

/-- The disk with one hole and no arcs. -/
def code : OrientedPlanarArcCode (Fin (0 + 1)) (withActiveString [] noStrings) [] :=
  .mk (.mk { pair := id, pair_pair := fun _ => rfl, pair_ne := by decide, loops := 0 } 1
    (fun _ => 0) (fun _ => 0) Fin.elim0) Fin.elim0 fun l => l.elim0

/-- No diagrams in further holes. -/
abbrev others : ∀ j : Fin 0, OrientedTangleDiagram (noStrings j) := fun j => j.elim0

/-- The empty diagram. -/
abbrev empty : OrientedTangleDiagram [] := OrientedTangleDiagram.circles 0 Fin.elim0

/-- The disk has no closed curve through seams. -/
theorem card_seamLoop : Fintype.card (code.SeamLoop (withActive empty others)) = 0 := by
  decide +kernel

/-- The numbering of no closed curves. -/
def seam : Fin (Fintype.card (code.SeamLoop (withActive empty others))) ≃
    code.SeamLoop (withActive empty others) where
  toFun i := (Fin.cast card_seamLoop i).elim0
  invFun x := ((Fintype.card_eq_zero_iff.1 card_seamLoop).false x).elim
  left_inv i := (Fin.cast card_seamLoop i).elim0
  right_inv x := ((Fintype.card_eq_zero_iff.1 card_seamLoop).false x).elim

/-- There is one region. -/
abbrev region : code.PieceRegion (withActive empty others) → Fin 1 := fun _ => 0

/-- It is a numbering of the regions. -/
theorem isRegionGluing : code.IsRegionGluing (withActive empty others) region := by
  unfold OrientedPlanarArcCode.IsRegionGluing; decide +kernel

/-- The composite diagram. -/
abbrev frame : OrientedTangleDiagram [] :=
  code.composite (withActive empty others) region seam isRegionGluing

instance : IsEmpty (Fin frame.numCrossings) := Fintype.card_eq_zero_iff.1 (by decide +kernel)

/-- The composite has no circle. -/
theorem card_circle (a : frame.toCode.1.State) :
    Fintype.card (frame.toCode.1.UnmarkedCircle frame.toCode.2 a) = 0 := by
  revert a; decide +kernel

instance (a : frame.toCode.1.State) :
    IsEmpty (frame.toCode.1.disorientedSmoothing frame.toCode.2 a).Circle :=
  ⟨fun x => (Fintype.card_eq_zero_iff.1 (card_circle a)).false x⟩

instance (a : frame.toCode.1.State) :
    IsEmpty (frame.toCode.1.disorientedSmoothing frame.toCode.2 a).Source :=
  ⟨fun x => isEmptyElim (α := Fin frame.numCrossings) x.1⟩

instance (a : frame.toCode.1.State) :
    IsEmpty (frame.toCode.1.disorientedSmoothing frame.toCode.2 a).Sink :=
  ⟨fun x => isEmptyElim (α := Fin frame.numCrossings) x.1⟩

/-- There are no marks. -/
instance (a a' : frame.toCode.1.State) :
    IsEmpty (RecordMark frame a ⊕ RecordMark frame a') :=
  ⟨fun m => m.elim (fun x => isEmptyElim (α := Fin frame.numCrossings) x.1.1)
    fun x => isEmptyElim (α := Fin frame.numCrossings) x.1.1⟩

/-- A surface between two states of the composite is not zero. -/
theorem ofSurface_ne_zero {R : Type} [CommRing R] [Algebra R (ZMod 2)] (ω : Rˣ)
    {a a' : frame.toCode.1.State}
    {mate : RecordMark frame a ⊕ RecordMark frame a' → RecordMark frame a ⊕ RecordMark frame a'}
    (h : IsSeamPairing (Diagram.PD.stateMate mate))
    (join : CodePoint frame.toCode ⊕ CodePoint frame.toCode →
      CodePoint frame.toCode ⊕ CodePoint frame.toCode → Prop) :
    (DisCob.ofSurface (Diagram.PD.stateSurface h join) :
      (DisCob.of (frame.toCode.1.disorientedSmoothing frame.toCode.2 a) : DisCob R ω) ⟶
        DisCob.of (frame.toCode.1.disorientedSmoothing frame.toCode.2 a')) ≠ 0 := by
  have hC : ∀ b, IsEmpty (frame.toCode.1.disorientedSmoothing frame.toCode.2 b).Circle :=
    fun b => inferInstance
  have : IsEmpty (Diagram.PD.stateSurface h join).Region := by
    refine ⟨Quot.ind fun p => ?_⟩
    rcases p with p | p | ⟨⟨z, -⟩, -⟩
    · exact (hC a).false p
    · exact (hC a').false p
    · rcases z with (x | x) | (x | x) <;> exact isEmptyElim (α := Fin frame.numCrossings) x.1
  exact DisCob.ofSurface_ne_zero_of_isEmpty ω _

/-- The circle. -/
abbrev circle : OrientedTangleDiagram [] := OrientedTangleDiagram.circles 1 fun _ => true

/-- The disk has no closed curve through seams. -/
theorem card_circleSeamLoop : Fintype.card (code.SeamLoop (withActive circle others)) = 0 := by
  decide +kernel

/-- The numbering of no closed curves. -/
def circleSeam : Fin (Fintype.card (code.SeamLoop (withActive circle others))) ≃
    code.SeamLoop (withActive circle others) where
  toFun i := (Fin.cast card_circleSeamLoop i).elim0
  invFun x := ((Fintype.card_eq_zero_iff.1 card_circleSeamLoop).false x).elim
  left_inv i := (Fin.cast card_circleSeamLoop i).elim0
  right_inv x := ((Fintype.card_eq_zero_iff.1 card_circleSeamLoop).false x).elim

/-- The inside and the outside of the circle; the disk is outside. -/
def circleRegion : code.PieceRegion (withActive circle others) → Fin 2
  | Sum.inl _ => 0
  | Sum.inr ⟨⟨0, _⟩, r⟩ => r
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

set_option synthInstance.maxSize 1024 in
/-- It is a numbering of the regions. -/
theorem isRegionGluing_circle :
    code.IsRegionGluing (withActive circle others) circleRegion := by
  unfold OrientedPlanarArcCode.IsRegionGluing; decide +kernel

/-- The composite diagram with the circle. -/
abbrev circleFrame : OrientedTangleDiagram [] :=
  code.composite (withActive circle others) circleRegion circleSeam isRegionGluing_circle

instance : IsEmpty (Fin circleFrame.numCrossings) :=
  Fintype.card_eq_zero_iff.1 (by decide +kernel)

/-- The composite has one circle. -/
theorem card_circle_circle (a : circleFrame.toCode.1.State) :
    Fintype.card (circleFrame.toCode.1.UnmarkedCircle circleFrame.toCode.2 a) = 1 := by
  revert a; decide +kernel

instance (a : circleFrame.toCode.1.State) :
    IsEmpty (circleFrame.toCode.1.disorientedSmoothing circleFrame.toCode.2 a).Source :=
  ⟨fun x => isEmptyElim (α := Fin circleFrame.numCrossings) x.1⟩

instance (a : circleFrame.toCode.1.State) :
    IsEmpty (circleFrame.toCode.1.disorientedSmoothing circleFrame.toCode.2 a).Sink :=
  ⟨fun x => isEmptyElim (α := Fin circleFrame.numCrossings) x.1⟩

/-- Seams between the empty diagram and the circle: none. -/
theorem isSeamPairing_circle {a : frame.toCode.1.State} {a' : circleFrame.toCode.1.State}
    (mate : RecordMark frame a ⊕ RecordMark circleFrame a' →
      RecordMark frame a ⊕ RecordMark circleFrame a') :
    IsSeamPairing (Diagram.PD.stateMate mate) :=
  ⟨fun m => m.elim (Sum.elim isEmptyElim isEmptyElim) (Sum.elim isEmptyElim isEmptyElim),
    fun m => m.elim (Sum.elim isEmptyElim isEmptyElim) (Sum.elim isEmptyElim isEmptyElim)⟩

/-- A surface of genus zero from the empty diagram to the circle is not zero. -/
theorem ofSurface_circle_ne_zero {R : Type} [CommRing R] [Algebra R (ZMod 2)] (ω : Rˣ)
    {a : frame.toCode.1.State} {a' : circleFrame.toCode.1.State}
    {mate : RecordMark frame a ⊕ RecordMark circleFrame a' →
      RecordMark frame a ⊕ RecordMark circleFrame a'}
    (h : IsSeamPairing (Diagram.PD.stateMate mate))
    (join : CodePoint frame.toCode ⊕ CodePoint circleFrame.toCode →
      CodePoint frame.toCode ⊕ CodePoint circleFrame.toCode → Prop) :
    (DisCob.ofSurface (Diagram.PD.stateSurface h join) :
      (DisCob.of (frame.toCode.1.disorientedSmoothing frame.toCode.2 a) : DisCob R ω) ⟶
        DisCob.of (circleFrame.toCode.1.disorientedSmoothing circleFrame.toCode.2 a')) ≠ 0 := by
  obtain ⟨C, hC⟩ := Fintype.card_eq_one_iff.1 (card_circle_circle a')
  let S := frame.toCode.1.disorientedSmoothing frame.toCode.2 a
  let T := circleFrame.toCode.1.disorientedSmoothing circleFrame.toCode.2 a'
  have noS : IsEmpty S.Circle := inferInstance
  have : Subsingleton T.Circle := ⟨fun p q => (hC p).trans (hC q).symm⟩
  have : Nonempty T.Circle := ⟨C⟩
  set Z := Diagram.PD.stateSurface h join
  have noMk : IsEmpty (EndMark S T) :=
    ⟨fun m => m.elim (Sum.elim isEmptyElim isEmptyElim) (Sum.elim isEmptyElim isEmptyElim)⟩
  have noSeam : IsEmpty Z.Seam := ⟨fun z => noMk.false z.1⟩
  let r : Z.Region := Z.regionOf (inr (inl C))
  have hr : ∀ g, g = r := Quot.ind fun p => by
    rcases p with p | p | ⟨z, b⟩
    · exact (noS.false p).elim
    · exact congrArg (fun x => Z.regionOf (inr (inl x))) (hC p)
    · exact (noSeam.false z).elim
  have : Subsingleton Z.Region := ⟨fun p q => (hr p).trans (hr q).symm⟩
  have hcurve : Nat.card (Z.BoundaryCurve r) = 1 := by
    refine Nat.card_eq_one_iff_exists.2 ⟨Quot.mk _ ⟨inr (inl C), rfl⟩, fun k => ?_⟩
    induction k using Quot.ind with
    | mk p =>
      rcases p with ⟨p | p | ⟨z, b⟩, hp⟩
      · exact (noS.false p).elim
      · exact congrArg (Quot.mk _) (Subtype.ext (congrArg (fun x => inr (inl x)) (hC p)))
      · exact (noSeam.false z).elim
  refine DisCob.ofSurface_ne_zero_of_disc ω Z ?_ fun _ => rfl
  have : IsEmpty {m : EndMark S T // m.isEntry = true} := ⟨fun m => noMk.false m.1⟩
  rw [DisorientedSurface.eulerChar, finsum_eq_single _ r fun q hq => absurd (hr q) hq, Nat.card_of_isEmpty]
  show (2 : ℤ) - (Nat.card (Z.BoundaryCurve r) : ℤ) - 0 = 1
  rw [hcurve]
  norm_num

end ClarkMorrisonWalker.IslandExample
