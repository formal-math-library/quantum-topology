import Canon.CobordismLow.Structured.Proofs.Local.Setting

/-!
# The map of a cell with parameters

A map of a simplicial set of parameters into a level of a diagram gives a map out of the
corepresentable diagram of that level with these parameters: a map out of the index is sent to
the image of the family under it.  It is the only one with the given values at the identity.

## Main definitions

* `CobordismLow.Local.cellMap x`: the map of the cell with parameters.

## Main results

* `CobordismLow.Local.cellMap_app_id`: its values at the identity.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

namespace CobordismLow.Local

variable {N : ℕ} {F : Diagram N} {d : Index N} {S : SSet.{0}} (x : S ⟶ F.obj d)

/-- The map out of a cell with parameters given by families at the index of the cell. -/
noncomputable def cellMap : corep d ⋙ tensorRight S ⟶ F where
  app e :=
    { app := fun l ↦ ↾fun z ↦ (F.map z.1).app l (x.app l z.2)
      naturality := fun l l' g ↦ by
        ext z
        refine Eq.trans ?_ (NatTrans.naturality_apply (F.map z.1) g _)
        exact congrArg ((F.map z.1).app l') (NatTrans.naturality_apply x g z.2) }
  naturality e e' g := by
    ext l z
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp z.1 g) l) _

/-- The map of a cell takes the identity and a parameter to the family of that parameter. -/
theorem cellMap_app_id (l : SimplexCategoryᵒᵖ) (s : S.obj l) :
    ((cellMap x).app d).app l (𝟙 d, s) = x.app l s :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id d) l) _

end CobordismLow.Local
