/-
Products of cocones with an action of paths.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.PathCocone
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Products of cocones

* `DiskFunctor.PathCocone.pi`: cocones with vertices `E l` give one with vertex their product.
* `DiskFunctor.PathCocone.piEval`, `DiskFunctor.PathCocone.piIso`: it is the product.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.PathCocone

universe vE uE v u vC uC uI

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {M : C} {I : Type uI}
  {E : I → Type uE} [∀ l, Category.{vE} (E l)]

/-- The cocone with vertex the product of the vertices. -/
def pi (G : ∀ l, F.PathCocone M (E l)) : F.PathCocone M (∀ l, E l) where
  cocone :=
    { leg := fun D f => Functor.pi' fun l => (G l).cocone.leg D f
      cell := fun a f' f w => NatIso.ofComponents
        (fun x => Pi.isoMk fun l => ((G l).cocone.cell a f' f w).app x)
        fun u => funext fun l => ((G l).cocone.cell a f' f w).hom.naturality u
      cell_comp := fun a b c f'' f' f hc h' h h'' x => funext fun l =>
        (G l).cocone.cell_comp a b c f'' f' f hc h' h h'' x }
  action :=
    { move := fun D _ _ γ =>
        { app := fun x l => ((G l).action.move D γ).app x
          naturality := fun _ _ u => funext fun l => ((G l).action.move D γ).naturality u }
      move_congr := fun D _ _ _ _ h => NatTrans.ext (funext fun x => funext fun l =>
        NatTrans.congr_app ((G l).action.move_congr D h) x)
      move_refl := fun D f => NatTrans.ext (funext fun x => funext fun l =>
        NatTrans.congr_app ((G l).action.move_refl D f) x)
      move_trans := fun D _ _ _ γ γ' => NatTrans.ext (funext fun x => funext fun l =>
        NatTrans.congr_app ((G l).action.move_trans D γ γ') x)
      move_postcomp := fun α f _ _ w w' => NatTrans.ext (funext fun x =>
        funext fun l => NatTrans.congr_app ((G l).action.move_postcomp α f w w') x)
      move_precomp := fun a _ _ γ _ _ w w' => NatTrans.ext (funext fun x =>
        funext fun l => NatTrans.congr_app ((G l).action.move_precomp a γ w w') x) }

/-- A coordinate of the product cocone. -/
def piEval (G : ∀ l, F.PathCocone M (E l)) (l : I) : (pi G).postcomp (Pi.eval E l) ≅ G l :=
  isoMk (fun _ _ => NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun _ _ _ _ => NatTrans.ext (funext fun _ => (Category.id_comp _).trans
      ((Category.comp_id _).trans (Category.comp_id _)).symm))
    fun _ _ _ _ => NatTrans.ext (funext fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm)

/-- A cocone whose coordinates are given cocones is their product. -/
def piIso {G' : F.PathCocone M (∀ l, E l)} {G : ∀ l, F.PathCocone M (E l)}
    (e : ∀ l, G'.postcomp (Pi.eval E l) ≅ G l) : G' ≅ pi G :=
  isoMk (fun D f => NatIso.ofComponents (fun x => Pi.isoMk fun l => (appIso (e l) D f).app x)
      fun u => funext fun l => (appIso (e l) D f).hom.naturality u)
    (fun a f' f w => NatTrans.ext (funext fun x => funext fun l =>
      (NatTrans.congr_app ((e l).hom.hom.comm a f' f w) x).trans
        (congrArg (· ≫ _) (Category.comp_id _))))
    fun D _ _ γ => NatTrans.ext (funext fun x => funext fun l =>
      NatTrans.congr_app ((e l).hom.move_comm D γ) x)

end FactorizationHomology.Bridge.DiskFunctor.PathCocone

end
