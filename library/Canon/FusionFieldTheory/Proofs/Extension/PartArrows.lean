/-
The last indices of a part on a closed set of 1-morphisms.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.PartReading
import Canon.FusionFieldTheory.Proofs.Extension.ModelArrows

/-!
# The last indices of a part on a closed set of 1-morphisms

The inclusion of the part on a closed set of classes of 1-morphisms contains the arrows between
its points at every last index, and it commutes with the changes of the last index.

## Main results

* `FusionFieldTheory.Dualizable.containsArrows_part_fixLast`: every last index.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

namespace FusionFieldTheory.Dualizable

variable {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {F : Set (EdgeClasses A)} {ι : D ⟶ A}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)
  (q : SimplexCategory)

include hι in
/-- The inclusion of the part contains, at every last index, the arrows between its points. -/
theorem containsArrows_part_fixLast (a : SimplexCategoryᵒᵖ) :
    ContainsArrows ((Bridge.cellsMap 1 (((fixLast q).map ι).app oneLabel)).app a) := by
  intro e hs ht
  refine ((hι _ _).2 e).2 (hasEdgesIn_of_cover e fun v => ?_)
  let w : ⦋0⦌ ⟶ ⦋1⦌ := v 1
  have hw : ∀ r : Fin 2,
      ((((((fixLast q).obj A).obj oneLabel).cells 1).obj a).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op).app (op ⦋0⦌) e ∈
      Set.range ((((Bridge.cellsMap 1 (((fixLast q).map ι).app oneLabel)).app a).app
        (op ⦋0⦌)).app (op ⦋0⦌)) := fun r => by
    fin_cases r
    · exact hs
    · exact ht
  exact ⟨_, _, ((hι _ _).2 _).1 (hw (w.toOrderHom 0)), exists_edge_factor _ v fun j => match j with
    | ⟨0, _⟩ => ⟨v 0, Category.comp_id (v 0)⟩
    | ⟨1, _⟩ => ⟨𝟙 _, (Category.id_comp _).trans (SimplexCategory.eq_const_of_zero w).symm⟩
    | ⟨2, _⟩ => ⟨v 2, Category.comp_id (v 2)⟩⟩

/-- The inclusion commutes with a change of the last index. -/
theorem fixLastMap_naturality {q q' : SimplexCategory} (φ : q ⟶ q') :
    (fixLast q').map ι ≫ (fixLastMap φ).app A = (fixLastMap φ).app D ≫ (fixLast q).map ι :=
  (fixLastMap φ).naturality ι

/-- The inclusion at the last index `⦋0⦌` is that of the truncations. -/
theorem fixLast_map_zero :
    (fixLast ⦋0⦌).map ι ≫ eqToHom (fixLast_zero A) =
      eqToHom (fixLast_zero D) ≫ Functor.whiskerRight ι (truncation 2 1) := by
  have key : ∀ {T : (Fin 2 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory)}
      (e : appendIndex (n := 2) ⦋0⦌ = T)
      (h₁ : (fixLast ⦋0⦌).obj A = A ⋙ (Functor.whiskeringLeft _ _ SSet).obj T.op)
      (h₂ : (fixLast ⦋0⦌).obj D = D ⋙ (Functor.whiskeringLeft _ _ SSet).obj T.op),
      (fixLast ⦋0⦌).map ι ≫ eqToHom h₁ =
        eqToHom h₂ ≫ Functor.whiskerRight ι ((Functor.whiskeringLeft _ _ SSet).obj T.op) := by
    rintro T rfl h₁ h₂
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  exact key appendIndex_zero _ _

end FusionFieldTheory.Dualizable
