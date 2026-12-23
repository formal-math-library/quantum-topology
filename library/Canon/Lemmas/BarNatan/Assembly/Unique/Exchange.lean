/-
Tangle diagrams in a small disk that are exchanged inside a record.
-/
import Canon.Lemmas.BarNatan.Assembly.Order
import Canon.Lemmas.BarNatan.Assembly.StepCurves
import Canon.Lemmas.BarNatan.Assembly.Unique.Presentation

/-!
# Exchanging a tangle diagram in a small disk

Surroundings of a small disk are filled with a tangle diagram, which is then exchanged for another
one.  The curves of the record before and after the exchange are those of the surroundings and those
of the tangle diagram in the disk, identified at the ends of the disk.

## Main definitions and results

* `BarNatan.TangleContext.Strand`: the curves of the surroundings.
* `BarNatan.Exchange`: a tangle diagram in a small disk is exchanged for another one.
* `BarNatan.OrientedPlanarArcCode.Presentation.isGlued_rest`: the curves of the records.
* `BarNatan.Exchange.Keeps`: two curves have a part in common outside the disk.
-/

namespace BarNatan

open ArcDiagram

namespace IsGlued

variable {σ A B C : Type} {u : σ → A} {v : σ → B} {f : A → C} {g : B → C}

/-- An element of the second part that is also in the first one lies on a seam. -/
theorem exists_seam (H : IsGlued u v f g) {a : A} {b : B} (h : f a = g b) : ∃ x, v x = b := by
  obtain ⟨r, r1, r2⟩ := H.desc (fun _ => True) (fun b => ∃ x, v x = b) fun x =>
    (eq_true ⟨x, rfl⟩).symm
  exact of_eq_true ((r2 b).symm.trans ((congrArg r h.symm).trans (r1 a)))

/-- If the seams meet the second part in different elements, the first part is included
injectively. -/
theorem injective_left (H : IsGlued u v f g) (hv : Function.Injective v) :
    Function.Injective f := by
  classical
  obtain ⟨r, r1, -⟩ := H.desc some (fun b => if h : ∃ x, v x = b then some (u h.choose) else none)
    fun x => by
      have h : ∃ y, v y = v x := ⟨x, rfl⟩
      rw [dif_pos h, hv h.choose_spec]
  exact fun a a' h => Option.some_injective _ ((r1 a).symm.trans ((congrArg r h).trans (r1 a')))

/-- Elements of the first part that are not in the second part are included injectively. -/
theorem eq_of_notMem_range (H : IsGlued u v f g) {a a' : A} (h : f a = f a')
    (ha : f a ∉ Set.range g) : a = a' := by
  classical
  obtain ⟨r, r1, -⟩ := H.desc (fun a => if f a ∈ Set.range g then none else some a)
    (fun _ => none) fun x => if_pos ⟨v x, (H.seam x).symm⟩
  have h1 := (r1 a).symm.trans ((congrArg r h).trans (r1 a'))
  rw [if_neg ha, if_neg (h ▸ ha)] at h1
  exact Option.some_injective _ h1

/-- Whether an element of the first part is also in the second one does not depend on the second
part. -/
theorem mem_range_of_mem_range {B' C' : Type} {v' : σ → B'} {f' : A → C'} {g' : B' → C'}
    (H : IsGlued u v f g) (H' : IsGlued u v' f' g') {a : A} (h : f a ∈ Set.range g) :
    f' a ∈ Set.range g' := by
  obtain ⟨r, r1, r2⟩ := H.desc (fun a => f' a ∈ Set.range g') (fun _ => True) fun x =>
    eq_true ⟨v' x, (H'.seam x).symm⟩
  obtain ⟨b, hb⟩ := h
  exact of_eq_true ((r1 a).symm.trans ((congrArg r hb.symm).trans (r2 b)))

end IsGlued

variable {s₀ s : List Bool}

/-- The curves of the surroundings of a small disk, cut at the crossings. -/
def TangleContext.Strand (C : TangleContext s₀ s) : Type :=
  Quot fun x y : C.arcs.Strand ⊕ Σ j, (C.piece j).Strand => ∃ (j : Fin C.holes) (q : Fin _),
    x = Sum.inl (Curves.thru (Sum.inr ⟨j.succ, q⟩)) ∧ y = Sum.inr ⟨j, Curves.thru (Sum.inl q)⟩

/-- The curve of the surroundings that ends at an end of the small disk. -/
def TangleContext.endStrand (C : TangleContext s₀ s) (q : Fin s₀.length) : C.Strand :=
  Quot.mk _ (Sum.inl (Curves.thru (Sum.inr ⟨0, q⟩)))

/-- The crossings of the surroundings of a small disk. -/
abbrev TangleContext.Crossing (C : TangleContext s₀ s) : Type := Σ j, Fin (C.piece j).numCrossings

/-- A dart of a crossing of the surroundings. -/
def TangleContext.dartStrand (C : TangleContext s₀ s) (w : C.Crossing)
    (p : Fin 4) : C.Strand :=
  Quot.mk _ (Sum.inr ⟨w.1, Curves.thru (Sum.inr ⟨w.2, p⟩)⟩)

namespace OrientedPlanarArcCode.Presentation

variable {C : TangleContext s₀ s} {L : OrientedTangleDiagram s₀} {X : OrientedTangleDiagram s}
  (P : C.arcs.Presentation (withActive L C.piece) X)

/-- The curves of the surroundings in a record. -/
def rest : C.Strand → X.Strand :=
  Quot.lift (Sum.elim P.outer fun y => P.inner ⟨y.1.succ, y.2⟩) (by
    rintro _ _ ⟨j, q, rfl, rfl⟩
    exact P.isGlued.seam ⟨j.succ, q⟩)

/-- The curves of a record are those of the surroundings of a small disk and those in the disk,
identified at the ends of the disk. -/
theorem isGlued_rest : IsGlued C.endStrand (fun q => (Curves.thru (Sum.inl q) : L.Strand)) P.rest
    fun c => P.inner ⟨0, c⟩ := by
  refine ⟨fun q => P.isGlued.seam ⟨0, q⟩, fun c => ?_, fun {S} f' g' h => ?_⟩
  · rcases P.isGlued.cover c with ⟨x, h⟩ | ⟨⟨i, x⟩, h⟩
    · exact Or.inl ⟨Quot.mk _ (Sum.inl x), h⟩
    · cases i using Fin.cases with
      | zero => exact Or.inr ⟨x, h⟩
      | succ j => exact Or.inl ⟨Quot.mk _ (Sum.inr ⟨j, x⟩), h⟩
  · obtain ⟨r, r1, r2⟩ := P.isGlued.desc (fun x => f' (Quot.mk _ (Sum.inl x)))
      (fun y => Fin.cases (motive := fun i => (withActive L C.piece i).Strand → S) g'
        (fun j x => f' (Quot.mk _ (Sum.inr ⟨j, x⟩))) y.1 y.2) fun ⟨i, q⟩ => by
        cases i using Fin.cases with
        | zero => exact h q
        | succ j => exact congrArg f' (Quot.sound ⟨j, q, rfl, rfl⟩)
    refine ⟨r, fun x => ?_, fun y => r2 ⟨0, y⟩⟩
    induction x using Quot.ind with
    | _ x =>
      rcases x with x | ⟨j, x⟩
      · exact r1 x
      · exact r2 ⟨j.succ, x⟩

/-- A dart of the surroundings in a record. -/
theorem rest_dartStrand (w : C.Crossing) (p : Fin 4) :
    P.rest (C.dartStrand w p) = Curves.thru (Sum.inr ⟨P.cross ⟨w.1.succ, w.2⟩,
      p + P.turn ⟨w.1.succ, w.2⟩⟩) :=
  P.inner_dart w.1.succ w.2 p

end OrientedPlanarArcCode.Presentation

/-- The tangle diagram `L` in a small disk inside the record `X` is exchanged for `L'`, which gives
the record `Y`. -/
structure Exchange (L L' : OrientedTangleDiagram s₀) (X Y : OrientedTangleDiagram s) where
  /-- The surroundings of the small disk. -/
  context : TangleContext s₀ s
  /-- The record before the exchange. -/
  before : context.arcs.Presentation (withActive L context.piece) X
  /-- The record after the exchange. -/
  after : context.arcs.Presentation (withActive L' context.piece) Y
  isOrdered_before : before.assembly.IsOrdered
  isOrdered_after : after.assembly.IsOrdered

namespace Exchange

variable {L L' : OrientedTangleDiagram s₀} {X Y : OrientedTangleDiagram s} (E F : Exchange L L' X Y)

/-- The exchange backwards. -/
def symm : Exchange L' L Y X :=
  ⟨E.context, E.after, E.before, E.isOrdered_after, E.isOrdered_before⟩

/-- Two curves before and after the exchange have a part in common outside the small disk. -/
def Keeps (u : X.Strand) (v : Y.Strand) : Prop := ∃ o, E.before.rest o = u ∧ E.after.rest o = v

variable {E F}

theorem keeps_symm (u v) : E.symm.Keeps v u ↔ E.Keeps u v := exists_congr fun _ => and_comm

/-- Exchanges that keep the same curves do so backwards. -/
theorem keeps_symm_iff (h : ∀ u v, E.Keeps u v ↔ F.Keeps u v) (v u) :
    E.symm.Keeps v u ↔ F.symm.Keeps v u := by
  rw [keeps_symm, keeps_symm, h]

end Exchange

end BarNatan
