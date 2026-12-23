/-
The values of states in a fixed sheet are linear.
-/
import Canon.Lemmas.CircleCore.States.StateLabels
import Canon.Lemmas.CircleCore.States.StateScalars
import Canon.Lemmas.CircleCore.StrictProducts

/-!
# The values of states in a fixed sheet are linear

Let a functor that keeps multiples by numbers give the value of a double loop. Then the value of the
states in the well of a sheet keeps multiples by numbers.

## Main results

* `AdditionalLemmas.CircleCore.WellSheet.isLinearFor`: the values of states are linear.
* `AdditionalLemmas.CircleCore.WellSheet.isLinearFor_fill`: the same for states of a field theory.
-/

universe u v w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherBord HigherFusion TensorCat

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- The map of fillings that changes nothing. -/
theorem fillingsMap_id {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {m : SegalGamma}
    {a : ℕ} {s : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj}
    (h₀ : SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0 ≫ 𝟙 _ = SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0)
    (h : SimplexCategory.δ (0 : Fin (a + 2)) ≫ 𝟙 _ = 𝟙 _ ≫ SimplexCategory.δ (0 : Fin (a + 2)))
    (hs : objMap (gridsMap (𝟙 m) (𝟙 _) (𝟙 _)) s = s) : Fillings.map (𝟙 m) h₀ h hs = 𝟙 _ := by
  ext k l T
  exact Subtype.ext (congrArg (fun t => (t.app k).app l T.1) ((grids R).map_id _))

namespace WellSheet

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hR : IsStrictTarget R)
  (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) {x : (R.obj (1 : ℕ)).Obj}

/-- States in the wells of a sheet over equal chains are the same. -/
theorem exists_fillingsMap {a : ℕ} {s s' : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋a⦌)).Obj}
    (D : WellSheet x s)
    (h : SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0 ≫ 𝟙 _ = SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0)
    (h' : SimplexCategory.δ (0 : Fin (a + 2)) ≫ 𝟙 _ = 𝟙 _ ≫ SimplexCategory.δ (0 : Fin (a + 2)))
    (hs : objMap (gridsMap (𝟙 _) (𝟙 _) (𝟙 _)) s = s') :
    ∃ D' : WellSheet x s', D.label h₀ = Fillings.map (𝟙 _) h h' hs ≫ D'.label h₀ := by
  obtain rfl : s = s' := (congrArg (fun t => objMap t s) ((grids R).map_id _)).symm.trans hs
  exact ⟨D, by rw [fillingsMap_id, Category.id_comp]⟩

/-- The value of a double loop may be taken afterwards. -/
theorem label_comp_sheetValue {c : (loopCells (n := 1) R (1 : ℕ)).Obj}
    (D : WellSheet x (curve (n := 1) c.1)) {B : Type*} [Category* B]
    (F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B) :
    hoCat.map (D.label h₀) ⋙ sheetValue hR F 0 = D.value hR h₀ ⋙ F :=
  rfl

variable (hC : IsSymmetricMonoidalComplete R) (e : (R.obj (0 : ℕ)).Obj)
  {S : ℂ → ∀ {a : hoCat (closedTwo (R.map (SegalGamma.unitHom (1 : ℕ))))}, (a ⟶ a) → Prop}
  {B : Type w} [Category.{v} B] [Preadditive B] [Linear ℂ B]
  {G : hoCat (((R.obj (1 : ℕ)).homSpace x x).homSpace ((R.obj (1 : ℕ)).idHom x)
    ((R.obj (1 : ℕ)).idHom x)) ⥤ B}
  (hG : IsLinearFor (fun z {_ _} η θ => IsMultipleBy (S z) η θ) G)

include hC hG

/-- **The values of states in a sheet keep multiples by numbers**, for any class of endomorphisms of
the unit as the numbers. -/
theorem isLinearFor {c : (loopCells (n := 1) R (1 : ℕ)).Obj}
    (D : WellSheet x (curve (n := 1) c.1)) : IsLinearFor (fun z {_ _} η θ => IsMultipleBy (S z)
        ((hoCat.map (Fillings.toTwoHom (n := 1) hR.point e c)).map η)
        ((hoCat.map (Fillings.toTwoHom (n := 1) hR.point e c)).map θ))
      (hoCat.map (D.label h₀) ⋙ sheetValue hR (hoCat.map toLoops ⋙ G) 0) := by
  rw [label_comp_sheetValue]
  rintro z v w η θ ⟨a, φ, hφ, hm⟩
  exact hG z _ _ ⟨a, φ, hφ, D.isUnitMultiple hR hC h₀ e hm⟩

/-- The same for the states of a field theory on a closed curve. -/
theorem isLinearFor_fill {f : PBordFrGamma 3 3 ⟶ R}
    {p : (loopCells (n := 1) (PBordFrGamma 3 3) (1 : ℕ)).Obj}
    (D : WellSheet x (objMap ((gridsHom f).app _) (curve (n := 1) p.1))) :
    IsLinearFor (fun z {_ _} η θ => IsMultipleBy (S z)
        ((hoCat.map (Fill.toTwoHom (n := 1) hR.point e p)).map η)
        ((hoCat.map (Fill.toTwoHom (n := 1) hR.point e p)).map θ))
      (hoCat.map (D.label h₀) ⋙ sheetValue hR (hoCat.map toLoops ⋙ G) 0) := by
  obtain ⟨D', hD⟩ := D.exists_fillingsMap h₀ (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((congrArg (fun t => objMap t _) ((grids R).map_id _)).trans (objMap_gridsHom_curve f p))
  intro z s t η θ H
  rw [hD]
  let V := sheetValue hR (hoCat.map toLoops ⋙ G) 0
  refine (congrArg V.map (hoCat_map_comp_map _ _ θ)).trans
    (Eq.trans ?_ (congrArg (z • V.map ·) (hoCat_map_comp_map _ _ η)).symm)
  refine D'.isLinearFor hR h₀ hC e hG z _ _ ?_
  rwa [Fill.toTwoHom, hoCat_map_comp_map, hoCat_map_comp_map] at H

end WellSheet

end AdditionalLemmas.CircleCore

end
