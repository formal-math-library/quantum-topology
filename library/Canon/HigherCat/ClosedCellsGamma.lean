import Canon.HigherCat.Gamma
import Canon.Lemmas.HigherCat.ClosedCells

/-!
# Iterated looping at the unit, as a functor out of Segal's category

The looping `Ω^i A` of a symmetric monoidal higher category at its unit is again symmetric
monoidal.  With the closed cells, whose faces are identified with cells of the unit part `A⟨0⟩`,
no unit object has to be chosen.

## Main definitions

* `HigherCat.closedCellsGamma i A`: the functor `⟨m⟩ ↦ closed cells of A⟨m⟩` out of `Γ`.
* `HigherCat.closedCellsGammaMap i α`: the map induced by a map of functors out of `Γ`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-- The `i`-fold looping `Ω^i A` at the unit of a functor `A` out of Segal's category `Γ` to
(n+i)-uple simplicial spaces, as a functor out of `Γ` to n-uple simplicial spaces.  The value at
`⟨m⟩` consists of the cells of `A⟨m⟩` of multi-index `(1, …, 1, K)`, `i` entries `1`, whose
faces in these `i` directions are identified by paths with images of cells of `A⟨0⟩`; a pointed
map acts on the cells and keeps the cells of `A⟨0⟩`.  At `⟨1⟩` this is `closedCells i A`.

See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: calaque-scheimbauer-infinity-n-cobordisms p.23
Convention: the looping is relative to all of A⟨0⟩ instead of at one chosen object of it, the same up to weak equivalence when A⟨0⟩ is levelwise contractible with Kan levels, as for symmetric monoidal A; the looped directions are the first i; defined for every A and i. -/
noncomputable def closedCellsGamma (i : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + i)) :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} n where
  obj m := relLooping i (A.map (SegalGamma.unitHom m))
  map f := relLoopingMap i (𝟙 _) (A.map f)
    (by rw [← A.map_comp, Category.id_comp]; exact congrArg A.map (SegalGamma.hom_zero_ext _ _))
  map_id m :=
    (relLoopingMap_congr i _ rfl (A.map_id m)).trans
      (relLoopingMap_id i _ ((Category.comp_id _).trans (Category.id_comp _).symm))
  map_comp f g :=
    (relLoopingMap_congr i _ (Category.id_comp (𝟙 (A.obj (0 : ℕ)))).symm (A.map_comp f g)).trans
      (relLoopingMap_comp i (𝟙 _) (A.map f) _ (𝟙 _) (A.map g) _ _)

/-- The map of loopings at the unit induced by a map `α` of functors out of `Γ`: it applies `α`
to the cells, to the cells of the unit part and to the paths.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: defined for every natural transformation; it is Ω^i of a strict symmetric monoidal functor. -/
noncomputable def closedCellsGammaMap (i : ℕ)
    {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + i)} (α : A ⟶ A') :
    closedCellsGamma i A ⟶ closedCellsGamma i A' where
  app m := relLoopingMap i (α.app (0 : ℕ)) (α.app m) (α.naturality _)
  naturality m m' f := by
    have h : A.map (SegalGamma.unitHom m) ≫ A.map f = 𝟙 _ ≫ A.map (SegalGamma.unitHom m') := by
      rw [← A.map_comp, Category.id_comp]
      exact congrArg A.map (SegalGamma.hom_zero_ext _ _)
    have h' : A'.map (SegalGamma.unitHom m) ≫ A'.map f =
        𝟙 _ ≫ A'.map (SegalGamma.unitHom m') := by
      rw [← A'.map_comp, Category.id_comp]
      exact congrArg A'.map (SegalGamma.hom_zero_ext _ _)
    refine ((relLoopingMap_comp i _ _ h _ _ (α.naturality _)
        (by rw [← Category.assoc, h, Category.assoc, α.naturality, Category.assoc])).symm).trans
      (Eq.trans ?_ (relLoopingMap_comp i _ _ (α.naturality _) _ _ h'
        (by rw [← Category.assoc, α.naturality, Category.assoc, h', Category.assoc])))
    exact relLoopingMap_congr i _ ((Category.id_comp _).trans (Category.comp_id _).symm)
      (α.naturality f)

/-- The identity induces the identity of the loopings. -/
theorem closedCellsGammaMap_id (i : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + i)) :
    closedCellsGammaMap i (𝟙 A) = 𝟙 (closedCellsGamma i A) := by
  ext m : 2
  exact relLoopingMap_id i _ ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- A composite induces the composite of the maps of loopings. -/
theorem closedCellsGammaMap_comp (i : ℕ)
    {A A' A'' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + i)} (α : A ⟶ A') (β : A' ⟶ A'') :
    closedCellsGammaMap i (α ≫ β) = closedCellsGammaMap i α ≫ closedCellsGammaMap i β := by
  ext m : 2
  exact relLoopingMap_comp i (α.app (0 : ℕ)) (α.app m) (α.naturality _) (β.app (0 : ℕ)) (β.app m)
    (β.naturality _) ((α ≫ β).naturality _)

end HigherCat
