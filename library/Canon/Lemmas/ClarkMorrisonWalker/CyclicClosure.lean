/-
The cyclic third move closed by three nested arcs.
-/
import Canon.BarNatan.OrientedTangle
import Canon.ClarkMorrisonWalker.StepEntry
import Canon.Lemmas.BarNatan.ClosedCurveSearch
import Canon.Lemmas.BarNatan.RegionGluingTable
import Canon.Lemmas.ClarkMorrisonWalker.CompositeLoops

/-!
# The cyclic third move closed by three nested arcs

The three strands of a third move with rising heights, the middle one running against the others,
are closed up by nested arcs, from the end `0` to `5`, from `1` to `4` and from `2` to `3`.  The
directions go round the triangle, so the state with the small circle has no marks.
-/

namespace ClarkMorrisonWalker.CyclicClosure

open BarNatan CategoryTheory Sum

/-- The directions at the six ends: the middle strand runs against the two others. -/
abbrev str : List Bool := [true, false, true, !true, !false, !true]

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

/-- The first triangle: rising heights, the middle strand turned round. -/
abbrev L₀ := OrientedTangleDiagram.triangle 1 true false true

/-- The triangle after the slide. -/
abbrev L₁ := OrientedTangleDiagram.triangle' 1 true false true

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

/-- The smoothing of a state of the first closed diagram. -/
noncomputable abbrev S₀ (a : frame₀.toCode.1.State) : DisorientedSmoothing :=
  frame₀.toCode.1.disorientedSmoothing frame₀.toCode.2 a

/-- The smoothing of a state of the second closed diagram. -/
noncomputable abbrev S₁ (a : frame₁.toCode.1.State) : DisorientedSmoothing :=
  frame₁.toCode.1.disorientedSmoothing frame₁.toCode.2 a

end ClarkMorrisonWalker.CyclicClosure
