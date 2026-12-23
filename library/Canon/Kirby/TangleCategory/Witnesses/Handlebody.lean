/-
The relative 2-handlebodies shown by diagrams of Kirby tangles.
-/
import Canon.Lemmas.FurtherNotions.KirbyAssembly.Equivalence
import Canon.StatementNotions.DrawnTangle.Sanity

/-!
# Relative 2-handlebodies shown by diagrams

A dotted unknot with nested minima through it stands for a 1-handle, and the undotted tangle above a
row of such unknots for the 2-handles.  So a diagram of this form shows a relative 2-handlebody.
Every Kirby tangle has such a diagram.

## Main definitions

* `Kirby.TangleCategorySanity.dottedRow`: dotted unknots in a row.
* `Kirby.TangleCategorySanity.Shows`: a diagram shows a relative 2-handlebody.
* `Kirby.TangleCategorySanity.IsHandleMove`: the moves of handles.
-/

open CategoryTheory MonoidalCategory TangleB
open FurtherNotions.AdjoinedStates FurtherNotions.RelativeHandlebody
open FurtherNotions.KirbyHandles (NormalForm)
open FurtherNotions.KirbyHandles.Undotted (bundle)
open StatementNotions (KirbyTangle Draws)
open StatementNotions.DrawnTangleSanity (isReadAs)
open StatementNotions.KirbyReading (IsReadAs)

namespace Kirby.TangleCategorySanity

open KirbyDiagram KirbyTangleCat

/-- Dotted unknots in a row to the right of `a` strands, with nested minima through each of them.
The list gives the numbers of minima, from the right to the left. -/
def dottedRow (a : ℕ) : (l : List ℕ) → KirbyDiagram a (l.foldr (fun n k => k + (n + n)) a)
  | [] => .id a
  | n :: l => (dottedRow a l).tensor ((nestedCup n).comp ((KirbyDiagram.id n).tensor (ring n)))

/-- The diagram `D` **shows** the relative 2-handlebody `W`: its dotted unknots stand in a row at
the bottom, one for each 1-handle of `W`, and the 2-handles of `W` are attached along the undotted
tangle above them. -/
def Shows {s t : ℕ} (D : KirbyDiagram (2 * s) (2 * t)) (W : Handlebody s t) : Prop :=
  ∃ (l : List ℕ) (T : KirbyDiagram _ (2 * t)) (a c : ℕ) (K : KirbyTangle a c 0)
    (S : FramedTangleB a c), D = (dottedRow (2 * s) l).comp T ∧ Draws T K ∧
      K.toFramedTangleB.FreeEndIsotopic S ∧ W.IsBuiltFrom l.length (fun i => l.reverse.getD i 0) S

/-- A **move of handles**: an isotopy of the attaching maps, the addition of a cancelling pair of a
1-handle and a 2-handle, or a slide of a 2-handle over another one. -/
def IsHandleMove {s t : ℕ} (W W' : Handlebody s t) : Prop :=
  W.IsIsotopic W' ∨ W.IsCancellingPair W' ∨ W.IsSlide W'

theorem rank_withStates (a : ℕ) (l : List ℕ) :
    (withStates FurtherNotions.KirbyHandles.legs (bundle a) l).rank =
      l.foldr (fun n k => k + (n + n)) a := by
  induction l with
  | nil => rfl
  | cons n l ih => exact congrArg (· + (n + n)) ih

theorem rowHom_heq (a : ℕ) (l : List ℕ) :
    HEq (NormalForm.rowHom (bundle a) l) (homMk (dottedRow a l)) := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    have key {X Y Y' : KirbyTangleCat} (e : Y = Y') {f : X ⟶ Y} {g : X ⟶ Y'} (h : HEq f g)
        {Z : KirbyTangleCat} (k : 𝟙_ KirbyTangleCat ⟶ Z) :
        HEq (f ≫ (ρ_ Y).inv ≫ Y ◁ k) ((ρ_ X).inv ≫ (g ⊗ₘ k)) := by
      subst e h
      rw [MonoidalCategory.tensorHom_def, ← rightUnitor_inv_naturality_assoc]
    refine (key (congrArg KirbyTangleCat.mk (rank_withStates a l)) ih _).trans ?_
    rw [rightUnitor_eq]
    exact heq_of_eq (Category.id_comp _)

/-- The class of a normal form is that of its diagram. -/
theorem toHom_eq_homMk {p q a c : ℕ} {x : NormalForm p q} {T : KirbyDiagram _ q}
    {S : FramedTangleB a c} (hx : FurtherNotions.KirbyHandles.Undotted.Draws x.hom S)
    (hT : IsReadAs S (homMk T)) : x.toHom = homMk ((dottedRow p x.states).comp T) := by
  have key {p q q' r : ℕ} (e : q = q') {f : KirbyTangleCat.mk p ⟶ ⟨q⟩}
      {f' : KirbyTangleCat.mk p ⟶ ⟨q'⟩} {g : KirbyTangleCat.mk q ⟶ ⟨r⟩}
      {g' : KirbyTangleCat.mk q' ⟶ ⟨r⟩} (h : HEq f f') (hg : IsReadAs S g) (hg' : IsReadAs S g') :
      f ≫ g = f' ≫ g' := by
    subst e h
    rw [hg.eq hg']
  exact key (rank_withStates _ _) (rowHom_heq p x.states) hx.isReadAs hT

/-- A diagram that shows a relative 2-handlebody is one of a normal form. -/
theorem Shows.exists_normalForm {s t : ℕ} {D : KirbyDiagram (2 * s) (2 * t)} {W : Handlebody s t}
    (h : Shows D W) : ∃ x : NormalForm (2 * s) (2 * t), x.Realises W ∧ x.toHom = homMk D := by
  obtain ⟨l, T, a, c, K, S, rfl, hT, hS, hW⟩ := h
  have hr := (isReadAs hT).of_freeEndIsotopic hS
  obtain ⟨v, w, f, hv, hw, hf, -⟩ := id hr
  have e₁ : bundle S.botWord.length =
      withStates FurtherNotions.KirbyHandles.legs (bundle (2 * s)) l :=
    PROB.Presented.ext ((congrArg List.length hf.1.1).trans (hv.trans (rank_withStates _ l).symm))
  have e₂ : bundle S.topWord.length = bundle (2 * t) :=
    PROB.Presented.ext ((congrArg List.length hf.1.2).trans hw)
  obtain ⟨R, hR⟩ : ∃ R : withStates FurtherNotions.KirbyHandles.legs (bundle (2 * s)) l ⟶
      bundle (2 * t), FurtherNotions.KirbyHandles.Undotted.Draws R S := by
    rw [← e₁, ← e₂]
    exact FurtherNotions.KirbyHandles.Undotted.exists_draws _
  exact ⟨⟨l, R⟩, ⟨a, c, S, hR, hW⟩, toHom_eq_homMk hR hr⟩

/-- A relative 2-handlebody which realises a normal form is shown by a diagram of this form. -/
theorem exists_shows_of_realises {s t : ℕ} {x : NormalForm (2 * s) (2 * t)} {W : Handlebody s t}
    (h : x.Realises W) : ∃ D, Shows D W ∧ x.toHom = homMk D := by
  obtain ⟨a, c, S, hS, hW⟩ := h
  have hF := FramedHom.isClassOf_mk S ⟨rfl, rfl⟩
  obtain ⟨T, a', c', K, hT, hK⟩ :=
    StatementNotions.DrawnTangleSanity.exists_draws (FramedHom.mk S ⟨rfl, rfl⟩)
  obtain ⟨rfl, rfl⟩ := FramedHom.IsClassOf.components hK hF
  have hKS := FramedHom.IsClassOf.freeEndIsotopic hK hF
  obtain ⟨T, hT⟩ : ∃ T : KirbyDiagram (x.states.foldr (fun n k => k + (n + n)) (2 * s)) (2 * t),
      Draws T K := by
    rw [← rank_withStates, ← hS.length_botWord, ← show _ = 2 * t from hS.length_topWord]
    exact ⟨T, hT⟩
  exact ⟨_, ⟨x.states, T, _, _, K, S, rfl, hT, hKS, hW⟩,
    toHom_eq_homMk hS ((isReadAs hT).of_freeEndIsotopic hKS)⟩

end Kirby.TangleCategorySanity
