import Canon.Bridge.Proofs.HigherCat.Tower.Shift
import Canon.HigherCat.LevelwiseHolim.Cone
import Canon.Lemmas.HigherCat.CoherentReindex
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# The tower of restrictions along a sequence of shapes

For shapes `D 0, D 1, …` over `E`, connected by functors `ι m : D m ⥤ D (m + 1)` over `E`, the
coherent transformations of the restrictions of two diagrams on `E` form a tower under
restriction, which receives the coherent transformations on `E`.

## Main definitions

* `HigherCat.Bridge.restrictionTower Φ ι hι F G`: the tower.
* `HigherCat.Bridge.toRestrictionTower`: the map from the transformations on `E` to its homotopy
  limit, given by the restrictions with constant homotopies.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite

namespace HigherCat.Bridge

variable {E : Type} [SmallCategory E] {D : ℕ → Type} [∀ m, SmallCategory (D m)]
  (Φ : ∀ m, D m ⥤ E) (ι : ∀ m, D m ⥤ D (m + 1)) (hι : ∀ m, ι m ⋙ Φ (m + 1) = Φ m)
  (F G : E ⥤ SSet.{u})

/-- Restriction from the stage `m + 1` to the stage `m`. -/
def restrictionStep (m : ℕ) :
    coherentNat (Φ (m + 1) ⋙ F) (Φ (m + 1) ⋙ G) ⟶ coherentNat (Φ m ⋙ F) (Φ m ⋙ G) :=
  coherentNat.reindex (ι m) _ _ ≫
    coherentNat.precomp (eqToHom (congrArg (· ⋙ F) (hι m)).symm) _ ≫
      coherentNat.postcomp _ (eqToHom (congrArg (· ⋙ G) (hι m)))

/-- The tower of coherent transformations of the restricted diagrams. -/
def restrictionTower : ℕᵒᵖ ⥤ SSet.{u} :=
  Functor.ofOpSequence (X := fun m => coherentNat (Φ m ⋙ F) (Φ m ⋙ G))
    fun m => restrictionStep Φ ι hι F G m

/-- A transition of the tower. -/
theorem restrictionTower_map_succ (m : ℕ) :
    (restrictionTower Φ ι hι F G).map (homOfLE (Nat.le_succ m)).op =
      restrictionStep Φ ι hι F G m :=
  Functor.ofOpSequence_map_homOfLE_succ _ m

/-- The restrictions from `E` commute with the transitions. -/
theorem reindex_restrictionStep (m : ℕ) :
    coherentNat.reindex (Φ (m + 1)) F G ≫ restrictionStep Φ ι hι F G m =
      coherentNat.reindex (Φ m) F G := by
  have key : ∀ (Ψ : D m ⥤ E) (e : ι m ⋙ Φ (m + 1) = Ψ),
      coherentNat.reindex (ι m ⋙ Φ (m + 1)) F G ≫
        coherentNat.precomp (eqToHom (congrArg (· ⋙ F) e).symm) _ ≫
          coherentNat.postcomp _ (eqToHom (congrArg (· ⋙ G) e)) =
        coherentNat.reindex Ψ F G := by
    rintro _ rfl
    rw [eqToHom_refl, eqToHom_refl, coherentNat.precomp_id, coherentNat.postcomp_id,
      Category.comp_id, Category.comp_id]
  exact key _ (hι m)

/-- The cone of restrictions. -/
def restrictionCone : (Functor.const ℕᵒᵖ).obj (coherentNat F G) ⟶ restrictionTower Φ ι hι F G :=
  NatTrans.ofOpSequence (fun m => coherentNat.reindex (Φ m) F G) fun m => by
    simp only [Functor.const_obj_map, restrictionTower_map_succ]
    exact (reindex_restrictionStep Φ ι hι F G m).symm

/-- The map to the homotopy limit of the tower. -/
def toRestrictionTower : coherentNat F G ⟶ towerHolim (restrictionTower Φ ι hι F G) :=
  constToCoherentNat _ ≫ coherentNat.postcomp _ (restrictionCone Φ ι hι F G)

end HigherCat.Bridge
