/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.EdgeClasses
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.StrandClasses
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.TurnedBound

/-!
# The classes of edges of the cut book of a presentation

The classes of edges of the cut book of a presentation that are no upper diagonals are the six
sides of the rim, two halves for every arc and component, and the inner sides.  Each is the middle
of a side of the turned first stage.

## Main definitions

* `SurgeryPresentation.BoundClass`, `boundClass`, `classRep`: the classes on the boundary.
* `SurgeryPresentation.classPoint`, `classSide`: the middle of a class and a side at it.

## Main results

* `SurgeryPresentation.bindPoint_eq_iff_boundClass`: the classes on the boundary.
* `SurgeryPresentation.classPoint_injective`, `exists_classPoint_eq_iff`: the classes are listed.
-/

open CategoryTheory TensorCat DefectTQFT HQFT
open DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Stages
open FieldTheoryResults.CutBook
open Set Function

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT.SurgeryPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P)

/-- The classes on the boundary: the sides of the rim and two halves for each arc and component. -/
abbrev BoundClass : Type :=
  Fin 6 ⊕ (P.graph.Arc ⊕ Fin Q.components) × Bool

/-- The class of a side of the boundary of the row. -/
def boundClass : Fin 6 ⊕ (Fin Q.slots × Bool) → Q.BoundClass :=
  Sum.map id fun p => ((Q.topAt p.1).2, p.2)

/-- A side in each class. -/
def classRep : Q.BoundClass → Fin 6 ⊕ (Fin Q.slots × Bool) :=
  Sum.map id fun p => ((Q.exists_topAt_eq p.1).choose, p.2)

/-- The chosen side is in its class. -/
theorem boundClass_classRep (z : Q.BoundClass) : Q.boundClass (Q.classRep z) = z := by
  rcases z with j | ⟨c, b⟩
  · rfl
  · exact congrArg (fun c => Sum.inr (c, b)) (Q.exists_topAt_eq c).choose_spec

/-- An arc carries the slot at which it starts. -/
theorem topAt_slot (a : P.graph.Arc) : (Q.topAt (Q.layout.slot a)).2 = .inl a := by
  rw [Q.layout_slot]
  exact Option.some_injective _ ((Q.getElem?_layerTop_map_snd _).symm.trans (Q.label_slot a))

variable {d : C(page Q.slots, ℝ)} (hd : ∀ p, 0 ≤ d p ∧ d p ≤ 1 / 4)
  (hd₀ : ∀ p, d p = 0 ↔ p ∉ Q.layout.segments)

include hd hd₀ in
/-- **The classes on the boundary** are the sides of the rim and two halves of every arc and
component. -/
theorem bindPoint_eq_iff_boundClass {y y' : Fin 6 ⊕ (Fin Q.slots × Bool)} :
    bindPoint Q.layout d y = bindPoint Q.layout d y' ↔ Q.boundClass y = Q.boundClass y' := by
  rw [bindPoint_eq_iff Q.layout hd hd₀]
  constructor
  · rintro (⟨j, rfl, rfl⟩ | ⟨i, i', b, rfl, rfl, h⟩)
    · rfl
    · exact congrArg (fun c => Sum.inr (c, b)) (Q.eqvGen_strandStep_iff.1 h)
  · intro h
    rcases y with j | ⟨i, b⟩ <;> rcases y' with j' | ⟨i', b'⟩ <;>
      simp only [boundClass, Sum.map_inl, Sum.map_inr, id, reduceCtorEq, Sum.inl.injEq,
        Sum.inr.injEq, Prod.mk.injEq] at h
    · exact Or.inl ⟨j, rfl, by rw [h]⟩
    · exact Or.inr ⟨i, i', b, rfl, by rw [h.2], Q.eqvGen_strandStep_iff.2 h.1⟩

variable (d) in
/-- The middles of the classes of edges that are no upper diagonals. -/
def classPoint : Q.BoundClass ⊕ InnerSide Q.layout →
    range ((cutQuot Q.word Q.layout.rects).comp
      ((timeLift Q.word d).comp (isotopyMap (bookSchedule Q.word).isotopy))) :=
  Sum.elim (fun z => bindPoint Q.layout d (Q.classRep z)) (innerPoint Q.layout d)

/-- A triangle of the first stage and the corner opposite to a side at each class. -/
def classSide : Q.BoundClass ⊕ InnerSide Q.layout → Fin (4 * (Q.slots + 1)) × Fin 3 :=
  Sum.elim (fun z => (number Q.slots (boundSide (Q.classRep z)).1, (boundSide (Q.classRep z)).2))
    (innerSide Q.layout)

include hd hd₀ in
/-- The classes are listed once each. -/
theorem classPoint_injective : Injective (Q.classPoint d) :=
  Function.Injective.sumElim (fun z z' e => by
    rw [← Q.boundClass_classRep z, (Q.bindPoint_eq_iff_boundClass hd hd₀).1 e,
      Q.boundClass_classRep])
    (innerPoint_injective Q.layout hd hd₀)
    fun z s => (innerPoint_ne_bindPoint Q.layout hd hd₀ s (Q.classRep z)).symm

variable [T2Space (DefectTQFT.SurgeryHQFT.OpenBook.CutBook Q.word ∅)]
  [T2Space (range ((cutQuot Q.word Q.layout.rects).comp
    ((timeLift Q.word d).comp (isotopyMap (bookSchedule Q.word).isotopy))))]

/-- The side at a class has its middle. -/
theorem cutSide_classSide (z : Q.BoundClass ⊕ InnerSide Q.layout) :
    cutSide (isBookMap_turnedBook Q.word) (Q.layout.isCutMap hd hd₀) 0 (Q.classSide z).1
      (Q.classSide z).2 = Q.classPoint d z := by
  rcases z with z | s
  · refine (cutSide_zero _ _ _ _).trans ?_
    exact congrArg
      (fun p => cutBookMap Q.word Q.layout.rects d (bookSchedule Q.word).isotopy (p, 0))
      (middle_boundSide Q.word (Q.classRep z))
  · exact cutSide_zero _ _ _ _

/-- **The list of the classes that are no upper diagonals.** -/
theorem exists_classPoint_eq_iff (p) :
    (∃ z, Q.classPoint d z = p) ↔
      p ∈ (Layering.cutSystem (isBookMap_turnedBook Q.word)
          (Q.layout.isCutMap hd hd₀)).edgeCentres ∧
        ∀ k, (Layering.cutSystem (isBookMap_turnedBook Q.word)
            (Q.layout.isCutMap hd hd₀)).edgeCentre k ((turnedLayering Q.word).order k 0)
          ((turnedLayering Q.word).order k 2) ≠ p := by
  rw [mem_edgeCentres_and_ne_diag_iff Q.layout hd hd₀, Sum.exists]
  refine or_congr ⟨fun ⟨z, e⟩ => ⟨_, e⟩, fun ⟨y, e⟩ => ⟨Q.boundClass y, ?_⟩⟩ Iff.rfl
  exact ((Q.bindPoint_eq_iff_boundClass hd hd₀).2 (Q.boundClass_classRep _)).trans e

end FieldTheoryResults.SurgeryHQFT.SurgeryPresentation

end
