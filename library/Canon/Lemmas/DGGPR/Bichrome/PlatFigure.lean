import Canon.DGGPR.StateSpace.BichromeGraph
import Canon.Lemmas.FurtherTheory.DGGPR.Bichrome.Recolour
import Canon.Lemmas.RibbonGraph.MapColours

/-!
# Closed graphs of cut graphs with other colours

A cut graph with other colours closes up to the closed graph with other colours. A functor that is
strict on objects gives other colours to all expressions.

## Main results

* `Supplements.figure_platTrace`: the closed graph of a cut graph with other colours.
* `Supplements.exists_figure_eq_recolour`: expressions with the colours of a functor.
* `Supplements.exists_cutGraph_figure_eq`: cut graphs with the colours of a functor.
-/

open CategoryTheory MonoidalCategory RibbonGraphB DGGPR
open LatticeConjectures.Skein (IsStrictOnObjects)
open Lyubashenko (bottomRow bottomArcs)
open RibbonDiagramB (endObjs rowIso)

universe v' u' v u

noncomputable section

namespace Supplements

/-- Bottom rows with other colours. -/
theorem mapRow_bottomRow {C' : Type u'} {C : Type u} {φ : C' → C} : ∀ (n : ℕ) (X : Fin n → C')
    (V : C'), mapRow φ (bottomRow n X V) = bottomRow n (fun j => φ (X j)) (φ V)
  | 0, _, _ => rfl
  | n + 1, X, V => congrArg _ (mapRow_bottomRow n (fun j => X j.succ) V)

variable {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [RightRigidCategory C']
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {φ : C' → C}
  {ψ : Arrow C' → Arrow C}

/-- Little arcs with other colours. -/
theorem figure_bottomArcs : ∀ (n : ℕ) (X : Fin n → C') (V : C'),
    (bottomArcs n (fun j => φ (X j)) (φ V)).figure = recolour φ ψ (bottomArcs n X V).figure
  | 0, _, V => recolour_id φ ψ (.of (V, true))
  | n + 1, X, V => recolour_comp (recolour_struct φ ψ (X := .of (V, true))
      (Y := .tensor .unit (.of (V, true))) _ _)
        (recolour_tensor (recolour_nestedCup φ ψ (X 0)) (figure_bottomArcs n (fun j => X j.succ) V))

/-- **The closed graph of a cut graph with other colours.** -/
theorem figure_platTrace {n : ℕ} {X' : Fin n → C'} {V' : C'} {X : Fin n → C} {V : C}
    (hX : ∀ j, X j = φ (X' j)) (hV : V = φ V')
    {T' : RibbonDiagramB C' (bottomRow n X' V') (.of (V', true))}
    {T : RibbonDiagramB C (bottomRow n X V) (.of (V, true))}
    (h : T.figure = recolour φ ψ T'.figure) :
    (platTrace T).figure = recolour φ ψ (platTrace T').figure := by
  obtain rfl : X = fun j => φ (X' j) := funext hX
  subst hV
  exact recolour_comp (recolour_cup φ ψ V') (recolour_comp (recolour_tensor (recolour_comp
    (recolour_comp (figure_bottomArcs n X' V') h) (recolour_twist φ ψ (.of (V', true))))
      (recolour_id φ ψ (.of (V', false)))) (recolour_comp (recolour_crossing φ ψ (.of (V', true))
        (.of (V', false))) (recolour_cap φ ψ V')))

variable {S : C' ⥤ C}

/-- The objects of a row with the colours of a functor. -/
theorem endObjs_mapRow (hS : IsStrictOnObjects S) :
    ∀ X : FreeMonoidalCategory (C' × Bool), endObjs (mapRow S.obj X) = (endObjs X).map S.obj
  | .of (_, true) => rfl
  | .of (V, false) => congrArg (fun W => [W]) (hS.obj_dual V).symm
  | .unit => rfl
  | .tensor X Y => (congrArg₂ (· ++ ·) (endObjs_mapRow hS X) (endObjs_mapRow hS Y)).trans
      List.map_append.symm

/-- **Expressions with the colours of a functor** that is strict on objects. -/
theorem exists_figure_eq_recolour (hS : IsStrictOnObjects S)
    {X Y : FreeMonoidalCategory (C' × Bool)} (T : RibbonDiagramB C' X Y) :
    ∃ T' : RibbonDiagramB C (mapRow S.obj X) (mapRow S.obj Y),
      T'.figure = recolour S.obj S.mapArrow.obj T.figure := by
  induction T with
  | id X => exact ⟨_, recolour_id _ _ X⟩
  | comp f g hf hg => exact hf.elim fun _ hf => hg.elim fun _ hg => ⟨_, recolour_comp hf hg⟩
  | tensor f g hf hg => exact hf.elim fun _ hf => hg.elim fun _ hg => ⟨_, recolour_tensor hf hg⟩
  | struct s =>
    let P := FreeMonoidalCategory.project fun a : C' × Bool =>
      FreeMonoidalCategory.of (S.obj a.1, a.2)
    have h : ∀ X, P.obj X = mapRow S.obj X := fun X => by
      induction X with
      | tensor X Y hX hY => exact congrArg₂ _ hX hY
      | _ => rfl
    exact ⟨_, recolour_struct _ _ (eqToHom (h _).symm ≫ P.map s ≫ eqToHom (h _)) s⟩
  | crossing X Y => exact ⟨_, recolour_crossing _ _ X Y⟩
  | crossingInv X Y => exact ⟨_, recolour_crossingInv _ _ X Y⟩
  | twist X => exact ⟨_, recolour_twist _ _ X⟩
  | twistInv X => exact ⟨_, recolour_twistInv _ _ X⟩
  | cup V => exact ⟨_, recolour_cup _ _ V⟩
  | cap V => exact ⟨_, recolour_cap _ _ V⟩
  | coupon X Y f =>
    have h : ∀ X, S.obj (tensorList (endObjs X)) = tensorList (endObjs (mapRow S.obj X)) :=
      fun X => (hS.obj_tensorList _).trans (congrArg tensorList (endObjs_mapRow hS X).symm)
    refine ⟨_, recolour_coupon _ _ (f := (rowIso _).inv ≫ eqToHom (h X).symm ≫
      S.map ((rowIso X).hom ≫ f ≫ (rowIso Y).inv) ≫ eqToHom (h Y) ≫ (rowIso _).hom) ?_⟩
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
    exact Assembly.arrow_mk_eqToHom _ _ _

/-- **Cut graphs with the colours of a functor** that is strict on objects. -/
theorem exists_cutGraph_figure_eq (hS : IsStrictOnObjects S) {n : ℕ} {X' : Fin n → C'} {V' : C'}
    {X : Fin n → C} {V : C} (hX : ∀ j, X j = S.obj (X' j)) (hV : V = S.obj V')
    (T' : RibbonDiagramB C' (bottomRow n X' V') (.of (V', true))) :
    ∃ T : RibbonDiagramB C (bottomRow n X V) (.of (V, true)),
      T.figure = recolour S.obj S.mapArrow.obj T'.figure := by
  obtain rfl : X = fun j => S.obj (X' j) := funext hX
  subst hV
  have h := exists_figure_eq_recolour hS T'
  rwa [mapRow_bottomRow] at h

end Supplements

end
