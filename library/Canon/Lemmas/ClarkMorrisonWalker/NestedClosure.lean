/-
A third move closed by three nested arcs.
-/
import Canon.BarNatan.OrientedTangle
import Canon.ClarkMorrisonWalker.StepEntry
import Canon.Lemmas.BarNatan.ClosedCurveSearch
import Canon.Lemmas.BarNatan.RegionGluingTable
import Canon.Lemmas.ClarkMorrisonWalker.CompositeLoops

/-!
# A third move closed by three nested arcs

The three strands of a third move with all crossings negative are closed up by nested arcs, from
the end `0` to `5`, from `1` to `4` and from `2` to `3`.  At the last state, all crossings with
their `1`-smoothings, both sides have three circles without marks, named by the nested arcs, and
every saddle into it on the second side splits a circle.
-/

namespace ClarkMorrisonWalker.NestedClosure

open BarNatan CategoryTheory Sum

/-- The directions at the six ends: all three strands run away from the ends `0`, `1`, `2`. -/
abbrev str : List Bool := [true, true, true, !true, !true, !true]

/-- The strings of no further holes. -/
abbrev noStrings : Fin 0 → List Bool := fun i => i.elim0

/-- No diagrams in further holes. -/
abbrev others : ∀ j : Fin 0, OrientedTangleDiagram (noStrings j) := fun j => j.elim0

/-- The three nested arcs. -/
def nested : ArcEnd (Fin (0 + 1)) (fun j => (withActiveString str noStrings j).length)
      ([] : List Bool).length →
    ArcEnd (Fin (0 + 1)) (fun j => (withActiveString str noStrings j).length)
      ([] : List Bool).length
  | inl q => q.elim0
  | inr ⟨⟨0, _⟩, p⟩ => inr ⟨0, (![5, 4, 3, 2, 1, 0] : Fin 6 → Fin 6) p⟩
  | inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- The regions between the nested arcs at the pieces of the boundary of the hole. -/
def nestedRegion : ArcEnd (Fin (0 + 1)) (fun j => (withActiveString str noStrings j).length)
      ([] : List Bool).length → Fin 4
  | inl q => q.elim0
  | inr ⟨⟨0, _⟩, p⟩ => (![3, 2, 1, 0, 1, 2] : Fin 6 → Fin 4) p
  | inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- The disk with one hole whose six points are joined by nested arcs. -/
def code : OrientedPlanarArcCode (Fin (0 + 1)) (withActiveString str noStrings) [] :=
  .mk (.mk { pair := nested
             pair_pair := by decide
             pair_ne := by decide
             loops := 0 } 4 nestedRegion (fun _ => 3) Fin.elim0)
    Fin.elim0 fun l => l.elim0

/-- The first triangle: rising heights, three strands in one direction. -/
abbrev L₀ := OrientedTangleDiagram.triangle 1 true true true

/-- The triangle after the slide. -/
abbrev L₁ := OrientedTangleDiagram.triangle' 1 true true true

/-- The regions of the first closed diagram. -/
def region₀ : code.PieceRegion (withActive L₀ others) → Fin 5
  | inl r => (![0, 1, 2, 3] : Fin 4 → Fin 5) r
  | inr ⟨⟨0, _⟩, r⟩ => (![2, 1, 0, 1, 2, 3, 4] : Fin 7 → Fin 5) r
  | inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- The regions of the second closed diagram. -/
def region₁ : code.PieceRegion (withActive L₁ others) → Fin 5
  | inl r => (![0, 1, 2, 3] : Fin 4 → Fin 5) r
  | inr ⟨⟨0, _⟩, r⟩ => (![2, 1, 0, 1, 2, 3, 4] : Fin 7 → Fin 5) r
  | inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- The regions of the first closed diagram by their numbers: those between the nested arcs and the
triangle. -/
def table₀ : Fin 5 → code.PieceRegion (withActive L₀ others) :=
  ![inl (0 : Fin 4), inl (1 : Fin 4), inl (2 : Fin 4), inl (3 : Fin 4), inr ⟨0, (6 : Fin 7)⟩]

/-- The regions of the second closed diagram by their numbers: those between the nested arcs and
the triangle. -/
def table₁ : Fin 5 → code.PieceRegion (withActive L₁ others) :=
  ![inl (0 : Fin 4), inl (1 : Fin 4), inl (2 : Fin 4), inl (3 : Fin 4), inr ⟨0, (6 : Fin 7)⟩]

/-- The regions of the first closed diagram are glued as numbered. -/
theorem isRegionGluing₀ : code.IsRegionGluing (withActive L₀ others) region₀ :=
  .of_table table₀ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of the second closed diagram are glued as numbered. -/
theorem isRegionGluing₁ : code.IsRegionGluing (withActive L₁ others) region₁ :=
  .of_table table₁ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- No curve of the first closed diagram misses the crossings. -/
theorem card_seamLoop₀ : Fintype.card (code.SeamLoop (withActive L₀ others)) = 0 :=
  ClosedCurve.card_eq_zero_of_walk _ _ 3 (by decide +kernel)

/-- No curve of the second closed diagram misses the crossings. -/
theorem card_seamLoop₁ : Fintype.card (code.SeamLoop (withActive L₁ others)) = 0 :=
  ClosedCurve.card_eq_zero_of_walk _ _ 3 (by decide +kernel)

/-- The numbering of no closed curves. -/
def seam₀ : Fin (Fintype.card (code.SeamLoop (withActive L₀ others))) ≃
    code.SeamLoop (withActive L₀ others) where
  toFun i := (Fin.cast card_seamLoop₀ i).elim0
  invFun x := ((Fintype.card_eq_zero_iff.1 card_seamLoop₀).false x).elim
  left_inv i := (Fin.cast card_seamLoop₀ i).elim0
  right_inv x := ((Fintype.card_eq_zero_iff.1 card_seamLoop₀).false x).elim

/-- The numbering of no closed curves after the slide. -/
def seam₁ : Fin (Fintype.card (code.SeamLoop (withActive L₁ others))) ≃
    code.SeamLoop (withActive L₁ others) where
  toFun i := (Fin.cast card_seamLoop₁ i).elim0
  invFun x := ((Fintype.card_eq_zero_iff.1 card_seamLoop₁).false x).elim
  left_inv i := (Fin.cast card_seamLoop₁ i).elim0
  right_inv x := ((Fintype.card_eq_zero_iff.1 card_seamLoop₁).false x).elim

/-- The first closed diagram. -/
abbrev frame₀ : OrientedTangleDiagram [] :=
  code.composite (withActive L₀ others) region₀ seam₀ isRegionGluing₀

/-- The closed diagram after the slide. -/
abbrev frame₁ : OrientedTangleDiagram [] :=
  code.composite (withActive L₁ others) region₁ seam₁ isRegionGluing₁

/-- The first closed diagram has no curve without crossings. -/
theorem loops₀ : frame₀.toCode.1.loops = 0 :=
  loops_composite_eq_zero rfl (by decide) card_seamLoop₀

/-- The second closed diagram has no curve without crossings. -/
theorem loops₁ : frame₁.toCode.1.loops = 0 :=
  loops_composite_eq_zero rfl (by decide) card_seamLoop₁

instance : Fintype (Fin frame₀.toCode.1.loops) := noLoops loops₀
instance : Fintype (Fin frame₁.toCode.1.loops) := noLoops loops₁

/-- The last state. -/
abbrev top₀ : frame₀.toCode.1.State := fun _ => true

/-- The last state after the slide. -/
abbrev top₁ : frame₁.toCode.1.State := fun _ => true

/-- A smoothing of the first closed diagram. -/
noncomputable abbrev S₀ (a : frame₀.toCode.1.State) : DisorientedSmoothing :=
  frame₀.toCode.1.disorientedSmoothing frame₀.toCode.2 a

/-- A smoothing of the second closed diagram. -/
noncomputable abbrev S₁ (a : frame₁.toCode.1.State) : DisorientedSmoothing :=
  frame₁.toCode.1.disorientedSmoothing frame₁.toCode.2 a

/-- The last state resolves every crossing along the strands. -/
theorem oriented₀ : ∀ c, ¬ frame₀.toCode.1.IsDisorientedAt frame₀.toCode.2 top₀ c := by
  decide +kernel

/-- The last state resolves every crossing along the strands, also after the slide. -/
theorem oriented₁ : ∀ c, ¬ frame₁.toCode.1.IsDisorientedAt frame₁.toCode.2 top₁ c := by
  decide +kernel

instance : IsEmpty (S₀ top₀).Source := ⟨fun x => oriented₀ x.1 x.2⟩
instance : IsEmpty (S₀ top₀).Sink := ⟨fun x => oriented₀ x.1 x.2⟩
instance : IsEmpty (S₁ top₁).Source := ⟨fun x => oriented₁ x.1 x.2⟩
instance : IsEmpty (S₁ top₁).Sink := ⟨fun x => oriented₁ x.1 x.2⟩
instance (a : frame₁.toCode.1.State) : Finite (S₁ a).Circle :=
  inferInstanceAs (Finite (frame₁.toCode.1.UnmarkedCircle frame₁.toCode.2 a))
instance (a : frame₀.toCode.1.State) : Finite (S₀ a).Circle :=
  inferInstanceAs (Finite (frame₀.toCode.1.UnmarkedCircle frame₀.toCode.2 a))

/-- Changing one crossing back cuts the circle through it into two intervals, whose source ends
lie on different circles of the last state. -/
theorem split : ∀ (v : frame₁.toCode.1.State) (c), Function.update v c true = top₁ → v c = false →
    ∃ h : frame₁.toCode.1.IsDisorientedAt frame₁.toCode.2 v c,
      frame₁.toCode.1.dartCircle top₁
          (frame₁.toCode.1.markDart frame₁.toCode.2 v ((⟨c, h⟩, false), false)).1 ≠
        frame₁.toCode.1.dartCircle top₁
          (frame₁.toCode.1.markDart frame₁.toCode.2 v ((⟨c, h⟩, false), true)).1 := by
  decide +kernel

/-- A value is read on circles from a label of the darts. -/
def label₀ (d : frame₀.toCode.1.Dart) : Fin 3 :=
  (![![1, 2, 2, 1], ![0, 1, 1, 0], ![1, 2, 2, 1]] : Fin 3 → Fin 4 → Fin 3) (Fin.ofNat 3 d.1.val)
    (d.2 : Fin 4)

/-- The label of a dart after the slide. -/
def label₁ (d : frame₁.toCode.1.Dart) : Fin 3 :=
  (![![0, 1, 1, 0], ![1, 2, 2, 1], ![0, 1, 1, 0]] : Fin 3 → Fin 4 → Fin 3) (Fin.ofNat 3 d.1.val)
    (d.2 : Fin 4)

/-- The nested arc of an end of the hole. -/
def labelEnd : ArcEnd (Fin (0 + 1)) (fun j => (withActiveString str noStrings j).length) 0 → Fin 3
  | inl q => q.elim0
  | inr ⟨⟨0, _⟩, p⟩ => (![0, 1, 2, 2, 1, 0] : Fin 6 → Fin 3) p
  | inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- The circles of the last state are the labels. -/
theorem label₀_iff : ∀ d d' : frame₀.toCode.1.Dart,
    frame₀.toCode.1.dartCircle top₀ d = frame₀.toCode.1.dartCircle top₀ d' ↔
      label₀ d = label₀ d' := by
  decide +kernel

/-- So they are after the slide. -/
theorem label₁_iff : ∀ d d' : frame₁.toCode.1.Dart,
    frame₁.toCode.1.dartCircle top₁ d = frame₁.toCode.1.dartCircle top₁ d' ↔
      label₁ d = label₁ d' := by
  decide +kernel

/-- A strand keeps its label. -/
theorem onStrand₀ : ∀ (d : frame₀.toCode.1.Dart) z,
    code.toPlanarArcCode.toArcDiagram.OnStrand (pieces L₀ others) false (inl z)
      (ArcDiagram.dartPoint (pieces L₀ others) d) → label₀ d = labelEnd z := by
  decide +kernel

/-- A strand keeps its label after the slide. -/
theorem onStrand₁ : ∀ (d : frame₁.toCode.1.Dart) z,
    code.toPlanarArcCode.toArcDiagram.OnStrand (pieces L₁ others) false (inl z)
      (ArcDiagram.dartPoint (pieces L₁ others) d) → label₁ d = labelEnd z := by
  decide +kernel

/-- The end of the hole at which a nested arc starts. -/
abbrev endOf (i : Fin 3) :
    ArcEnd (Fin (0 + 1)) (fun j => (withActiveString str noStrings j).length) 0 :=
  inr ⟨0, (⟨i.val, show i.val < 6 by omega⟩ : Fin 6)⟩

/-- Each nested arc meets both sides. -/
theorem meets : ∀ i : Fin 3, labelEnd (endOf i) = i ∧
    (∃ d : Fin (∑ j, (pieces L₀ others j).numCrossings) × ZMod 4,
      code.toPlanarArcCode.toArcDiagram.OnStrand (pieces L₀ others)
        false (inl (endOf i)) (ArcDiagram.dartPoint (pieces L₀ others) d)) ∧
    ∃ d : Fin (∑ j, (pieces L₁ others j).numCrossings) × ZMod 4,
      code.toPlanarArcCode.toArcDiagram.OnStrand (pieces L₁ others)
        false (inl (endOf i)) (ArcDiagram.dartPoint (pieces L₁ others) d) := by
  decide +kernel

/-- Every circle of the last state passes through a crossing. -/
theorem exists_dart₀ : ∀ C : frame₀.toCode.1.UnmarkedCircle frame₀.toCode.2 top₀,
    ∃ d, frame₀.toCode.1.dartCircle top₀ d = C.1 := by
  decide +kernel

/-- So it does after the slide. -/
theorem exists_dart₁ : ∀ C : frame₁.toCode.1.UnmarkedCircle frame₁.toCode.2 top₁,
    ∃ d, frame₁.toCode.1.dartCircle top₁ d = C.1 := by
  decide +kernel

end ClarkMorrisonWalker.NestedClosure
