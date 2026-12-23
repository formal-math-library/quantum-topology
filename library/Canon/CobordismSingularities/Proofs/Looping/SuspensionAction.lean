import Canon.CobordismSingularities.Proofs.Looping.SuspensionTower
import Canon.HigherCat.MonoidalFunAction

/-!
# Actions on suspended diagrams

A simplicial monoid that acts on the values of a diagram by equivariant structure maps acts on
its suspension, on the value of a pair and keeping its head, and the suspension of an equivariant
map is equivariant.

## Main definitions

* `CobordismSingularities.Looping.suspModObj G A X`: the action on a value of the suspension.
* `CobordismSingularities.Looping.iterSuspModObj G A i X`: the action on a value of the iterated
  suspension.

## Main results

* `CobordismSingularities.Looping.isModHom_arrowSusp_obj_map`: its structure maps are
  equivariant.
* `CobordismSingularities.Looping.isModHom_arrowSusp_map_app`: equivariant maps suspend to
  equivariant maps.
* `CobordismSingularities.Looping.isModHom_iterSusp_obj_map`: the same along the tower.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  CobordismLow
open MonObj (one mul)

noncomputable section

namespace CobordismSingularities.Looping

variable {d : ℕ} (G : SSet.{0}) [MonObj G] (A : Local.Diagram d) [∀ Y, ModObj G (A.obj Y)]
  [∀ (Y Y' : Local.Index d) (f : Y ⟶ Y'), IsModHom G (A.map f)]

/-- The structure maps commute with the action, simplex by simplex. -/
theorem app_smulApp {Y Y' : Local.Index d} (f : Y ⟶ Y') {l : SimplexCategoryᵒᵖ} (g : G.obj l)
    (a : (A.obj Y).obj l) :
    (A.map f).app l (smulApp G (A.obj Y) g a) =
      smulApp G (A.obj Y') g ((A.map f).app l a) :=
  (isModHom_iff_smulApp G _ _ _).1 inferInstance l g a

/-- Moving a value when its head is constant commutes with the action. -/
theorem fixHead_smulApp {Y : Local.Index d} {e : SimplexCategory} (φ : e ⟶ ⦋1⦌)
    {l : SimplexCategoryᵒᵖ} (g : G.obj l) (a : (A.obj Y).obj l) :
    fixHead A φ (smulApp G (A.obj Y) g a) = smulApp G (A.obj Y) g (fixHead A φ a) := by
  by_cases h : IsConstHead φ
  · rw [fixHead_of_isConstHead h, fixHead_of_isConstHead h]
    exact app_smulApp G A _ g a
  · rw [fixHead_of_not h, fixHead_of_not h]

/-- The action on the pairs of a head and a value: the head is kept. -/
abbrev suspModObj (X : Local.Index (d + 1)) : ModObj G (((arrowSusp d).obj A).obj X) where
  smul :=
    { app := fun l ↦ ↾fun p : G.obj l × HeadPair A X l ↦
        (⟨(p.2.1.1, smulApp G _ p.1 p.2.1.2), by rw [fixHead_smulApp, p.2.2]⟩ : HeadPair A X l)
      naturality := fun l l' w ↦ ConcreteCategory.hom_ext _ _
        fun p : G.obj l × HeadPair A X l ↦ by
          refine Subtype.ext (Prod.ext rfl ?_)
          exact (map_smulApp G _ w p.1 p.2.1.2).symm }
  one_smul := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun p : (𝟙_ SSet.{0}).obj l × HeadPair A X l ↦ by
      exact Subtype.ext (Prod.ext rfl (oneApp_smulApp G _ p.2.1.2))
  mul_smul := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun p : (G.obj l × G.obj l) × HeadPair A X l ↦ by
      exact Subtype.ext (Prod.ext rfl (mulApp_smulApp G _ p.1.1 p.1.2 p.2.1.2))

/-- The structure maps of the suspension are equivariant. -/
theorem isModHom_arrowSusp_obj_map {X X' : Local.Index (d + 1)} (f : X ⟶ X') :
    letI := suspModObj G A X
    letI := suspModObj G A X'
    IsModHom G (((arrowSusp d).obj A).map f) := by
  let _ := suspModObj G A X
  let _ := suspModObj G A X'
  refine (isModHom_iff_smulApp G _ _ _).2 fun l g (p : HeadPair A X l) ↦ ?_
  refine Subtype.ext (Prod.ext rfl ?_)
  show fixHead A _ ((A.map ((tailIndex d).map f)).app l (smulApp G _ g p.1.2)) =
    smulApp G _ g (fixHead A _ ((A.map ((tailIndex d).map f)).app l p.1.2))
  refine (congrArg (fixHead A _) (app_smulApp G A _ g p.1.2)).trans ?_
  exact fixHead_smulApp G A _ g _

variable {A} {A' : Local.Diagram d} [∀ Y, ModObj G (A'.obj Y)]
  [∀ (Y Y' : Local.Index d) (f : Y ⟶ Y'), IsModHom G (A'.map f)]

/-- The suspension of an equivariant map is equivariant. -/
theorem isModHom_arrowSusp_map_app (α : A ⟶ A') [∀ Y, IsModHom G (α.app Y)]
    (X : Local.Index (d + 1)) :
    letI := suspModObj G A X
    letI := suspModObj G A' X
    IsModHom G (((arrowSusp d).map α).app X) := by
  let _ := suspModObj G A X
  let _ := suspModObj G A' X
  refine (isModHom_iff_smulApp G _ _ _).2 fun l g (p : HeadPair A X l) ↦ ?_
  exact Subtype.ext (Prod.ext rfl
    ((isModHom_iff_smulApp G _ _ _).1 inferInstance l g p.1.2))

/-! ### The tower -/

section Tower

variable {G} {d₀ : ℕ} (A₀ : Local.Diagram d₀) [∀ Y, ModObj G (A₀.obj Y)]
  [∀ (Y Y' : Local.Index d₀) (f : Y ⟶ Y'), IsModHom G (A₀.map f)]

variable (G) in
/-- The actions on the values of the iterated suspension, with the equivariance of its structure
maps. -/
def iterSuspAction (i : ℕ) :
    {m : ∀ X, ModObj G (((iterSusp i).obj A₀).obj X) //
      ∀ (X X' : Local.Index (d₀ + i)) (f : X ⟶ X'),
        letI := m X
        letI := m X'
        IsModHom G (((iterSusp i).obj A₀).map f)} :=
  match i with
  | 0 => ⟨fun X ↦ inferInstanceAs (ModObj G (A₀.obj X)),
      fun _ _ f ↦ inferInstanceAs (IsModHom G (A₀.map f))⟩
  | i + 1 =>
    letI := (iterSuspAction i).1
    haveI := (iterSuspAction i).2
    ⟨fun X ↦ suspModObj G ((iterSusp i).obj A₀) X,
      fun _ _ f ↦ isModHom_arrowSusp_obj_map G ((iterSusp i).obj A₀) f⟩

variable (G) in
/-- The action on a value of the iterated suspension. -/
abbrev iterSuspModObj (i : ℕ) (X : Local.Index (d₀ + i)) :
    ModObj G (((iterSusp i).obj A₀).obj X) :=
  (iterSuspAction G A₀ i).1 X

/-- The structure maps of the iterated suspension are equivariant. -/
theorem isModHom_iterSusp_obj_map (i : ℕ) {X X' : Local.Index (d₀ + i)} (f : X ⟶ X') :
    letI := iterSuspModObj G A₀ i X
    letI := iterSuspModObj G A₀ i X'
    IsModHom G (((iterSusp i).obj A₀).map f) :=
  (iterSuspAction G A₀ i).2 X X' f

end Tower

end CobordismSingularities.Looping
