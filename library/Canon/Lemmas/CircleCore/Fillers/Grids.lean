/-
Grids of cells with given faces.
-/
import Canon.HigherFusion.GappedBoundary.CircleValue.Fillings
import Canon.Lemmas.CircleCore.Fillers.Indices

/-!
# Grids of cells

The grids of an injectively fibrant diagram of multiple simplicial spaces over Segal's category are
injectively fibrant.

## Main results

* `AdditionalLemmas.CircleCore.isInjectivelyFibrant_grids`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {n : ℕ}

variable (n) in
/-- The index of a cell of a grid. -/
def gridIndex : (SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) × (Fin n → SimplexCategory)ᵒᵖ ⥤
    SegalGamma × (Fin (n + 2) → SimplexCategory)ᵒᵖ where
  obj x := (x.1.1, op ((consFunctor (n + 1)).obj
    (x.1.2.1.unop, (consFunctor n).obj (x.1.2.2.unop, x.2.unop))))
  map f := (f.1.1, ((consFunctor (n + 1)).map
    (Prod.mkHom f.1.2.1.unop ((consFunctor n).map (Prod.mkHom f.1.2.2.unop f.2.unop)))).op)
  map_id _ :=
    Prod.ext rfl (Quiver.Hom.unop_inj (funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))
  map_comp _ _ :=
    Prod.ext rfl (Quiver.Hom.unop_inj (funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))

instance : (gridIndex n).IsEquivalence where
  faithful := ⟨fun {x y f g} h => by
    have h' := congrArg (fun q => q.2.unop) h
    refine Prod.ext (Prod.ext (congrArg (fun q => q.1) h :) (Prod.ext ?_ ?_)) ?_
    · exact Quiver.Hom.unop_inj (congrFun h' 0)
    · exact Quiver.Hom.unop_inj (congrFun h' 1)
    · exact Quiver.Hom.unop_inj (funext fun j => congrFun h' j.succ.succ)⟩
  full := ⟨fun {x y} h => ⟨((h.1, Quiver.Hom.op (h.2.unop 0), Quiver.Hom.op (h.2.unop 1)),
    Quiver.Hom.op fun j => h.2.unop j.succ.succ), Prod.ext rfl
      (Quiver.Hom.unop_inj (funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))⟩⟩
  essSurj := ⟨fun x => ⟨((x.1, op (x.2.unop 0), op (x.2.unop 1)), op fun j => x.2.unop j.succ.succ),
    ⟨eqToIso (Prod.ext rfl (unop_injective
      (funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))))⟩⟩⟩

/-- The grids of an injectively fibrant diagram are injectively fibrant. -/
theorem isInjectivelyFibrant_grids {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
    (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) :
    IsInjectivelyFibrant (Functor.uncurry.obj (grids R)) := by
  refine isInjectivelyFibrant_of_iso (isInjectivelyFibrant_comp hR (gridIndex n).asEquivalence)
    (NatIso.ofComponents (fun _ => Iso.refl _) fun {x y} f => ?_)
  let c {a a' : SimplexCategory} {k k' : Fin (n + 1) → SimplexCategory} (φ : a ⟶ a') (g : k ⟶ k') :
      (consFunctor (n + 1)).obj (a, k) ⟶ (consFunctor (n + 1)).obj (a', k') :=
    (consFunctor (n + 1)).map (Prod.mkHom φ g)
  let d {a a' : SimplexCategory} {k k' : Fin n → SimplexCategory} (φ : a ⟶ a') (g : k ⟶ k') :
      (consFunctor n).obj (a, k) ⟶ (consFunctor n).obj (a', k') :=
    (consFunctor n).map (Prod.mkHom φ g)
  have e {a b : SimplexCategory} (g : a ⟶ b) :
      g = 𝟙 a ≫ 𝟙 a ≫ g ∧ g = 𝟙 a ≫ g ≫ 𝟙 b ∧ g = g ≫ 𝟙 b ≫ 𝟙 b := by simp
  have h : (c f.1.2.1.unop (d f.1.2.2.unop f.2.unop)).op =
      ((c f.1.2.1.unop (𝟙 _)).op ≫ (c (𝟙 _) (d f.1.2.2.unop (𝟙 _))).op) ≫
        (c (𝟙 _) (d (𝟙 _) f.2.unop)).op :=
    Quiver.Hom.unop_inj (funext (Fin.cases (e f.1.2.1.unop).1
      (Fin.cases (e f.1.2.2.unop).2.1 fun j => (e (f.2.unop j)).2.2)))
  have h' := congrArg (fun t => (R.map f.1.1).app _ ≫ (R.obj y.1.1).map t) h
  refine (Category.comp_id _).trans (h'.trans (Eq.trans ?_ (Category.id_comp _).symm))
  rw [Functor.map_comp, Functor.map_comp]
  rfl

end AdditionalLemmas.CircleCore

end
