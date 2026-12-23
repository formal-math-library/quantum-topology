import Canon.CobordismGeneral.Values.Proofs.Reverse.Bordisms
import Canon.CobordismGeneral.Values.Proofs.Reverse.Fields

/-!
# Reversed times on classes of bordisms

Reflecting one time carries a class of bordisms to the class of the reflected bordisms; in
particular the bordisms without critical points of the last time to themselves.

## Main definitions

* `CobordismGeneral.Values.timeReversalSub i s t`: the reflection between two classes.
* `CobordismGeneral.Values.timeReversalRegular i`: on bordisms without critical points.
-/

open CategoryTheory Simplicial Opposite Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Local (Sub)
open CobordismLow.Slices (regularSub)

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ} (i : Fin n) {D : FieldType n}

/-- Reflecting one time between two classes of bordisms. -/
def timeReversalSub (s t : Sub (fieldBord D))
    (h : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (z : ((fieldBord D).obj d).obj L),
      s.Mem z → t.Mem (((timeReversal i).app d).app L z)) :
    s.toDiagram ⟶ revIndex i ⋙ t.toDiagram where
  app d :=
    { app := fun L ↦ ↾fun z ↦ ⟨((timeReversal i).app d).app L z.1, h z.1 z.2⟩
      naturality := fun L L' f ↦ by
        ext z
        refine Subtype.ext ?_
        exact NatTrans.naturality_apply ((timeReversal (D := D) i).app d) f z.1 }
  naturality d d' u := by
    ext L z
    refine Subtype.ext ?_
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app ((timeReversal (D := D) i).naturality u) L) z.1

/-- The reflection between two classes is that of all bordisms. -/
theorem timeReversalSub_ι (s t : Sub (fieldBord D)) (h) :
    timeReversalSub i s t h ≫ Functor.whiskerLeft (revIndex i) t.ι = s.ι ≫ timeReversal i :=
  rfl

/-- **Reflection identifies a class with that of the reflected bordisms.** -/
theorem isIso_timeReversalSub
    (hD : ∀ x : D.Value, D.map (reflectTimes i : Ambient n →ₗ[ℝ] Ambient n)
      (D.map (reflectTimes i : Ambient n →ₗ[ℝ] Ambient n) x) = x)
    (s t : Sub (fieldBord D)) (h)
    (h' : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (z : ((fieldBord D).obj d).obj L),
      t.Mem z → s.Mem (((timeReversal i).app d).app L z)) :
    IsIso (timeReversalSub i s t h) := by
  have : ∀ d, IsIso ((timeReversalSub i s t h).app d) := fun d ↦ by
    refine ⟨(timeReversalSub i t s h').app d, ?_, ?_⟩
    · ext L z
      exact Subtype.ext (timeReversal_timeReversal i hD z.1)
    · ext L z
      exact Subtype.ext (timeReversal_timeReversal i hD z.1)
  exact NatIso.isIso_of_isIso_app _

section Regular

variable {n : ℕ} (i : Fin (n + 1)) {D : FieldType (n + 1)}

/-- Reflection keeps the bordisms without critical points of the last time. -/
def timeReversalRegular :
    (regularSub (fieldStructure D)).toDiagram ⟶
      revIndex i ⋙ (regularSub (fieldStructure D)).toDiagram :=
  timeReversalSub i _ _ fun _ h ↦ isRegular_reverseFamily i h

/-- Reflection is an isomorphism on the bordisms without critical points of the last time. -/
theorem isIso_timeReversalRegular
    (hD : ∀ x : D.Value, D.map (reflectTimes i : Ambient (n + 1) →ₗ[ℝ] Ambient (n + 1))
      (D.map (reflectTimes i : Ambient (n + 1) →ₗ[ℝ] Ambient (n + 1)) x) = x) :
    IsIso (timeReversalRegular i (D := D)) :=
  isIso_timeReversalSub i hD _ _ _ fun _ h ↦ isRegular_reverseFamily i h

end Regular

end CobordismGeneral.Values
