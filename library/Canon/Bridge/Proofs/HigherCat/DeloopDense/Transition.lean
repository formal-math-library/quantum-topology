import Canon.Bridge.Proofs.HigherCat.DeloopDense.LayerSegal
import Canon.Bridge.Proofs.HigherCat.RestrictionTower.Basic
import Canon.Bridge.Proofs.HigherCat.RestrictionTower.Split
import Canon.Lemmas.HigherCat.UnderlyingEmInsert
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda

/-!
# The transitions of the tower at a corepresented source

At the source corepresented by `(⟨n⟩, K)` each transition of the tower of restrictions along the
index functors of the deloopings factors up to homotopy through the restrictions to the `n` single
marks: the marks are separated into the layers of the new direction.

## Main definitions and results

* `HigherCat.Bridge.layerLift`: the lift of corepresented diagrams into the layers.
* `HigherCat.Bridge.exists_step_factor`: the factorisation of a transition.
-/

open CategoryTheory Limits Simplicial Opposite

namespace HigherCat.Bridge

open InfinityCat

variable {k : ℕ} (x : SegalGamma × (Fin k → SimplexCategory)ᵒᵖ) (m : ℕ)

/-- A single mark with the same last entries. -/
abbrev singleMark : SegalGamma × (Fin k → SimplexCategory)ᵒᵖ := ((1 : ℕ), x.2)

/-- The morphism to a single mark. -/
abbrev markProj (j : Fin x.1) : x ⟶ singleMark x :=
  Prod.mkHom (SegalGamma.segalMorphism x.1 j) (𝟙 x.2)

/-- The morphism from a single mark that hits the point `j`. -/
def markIncl (j : Fin x.1) : singleMark x ⟶ x :=
  Prod.mkHom (FinPtd.gammaHom fun _ : Fin 1 => some j) (𝟙 x.2)

/-- Keeping the point `j` alone passes through the single mark. -/
theorem markProj_markIncl (j : Fin x.1) :
    markProj x j ≫ markIncl x j = Prod.mkHom (keepPoint x.1 j) (𝟙 x.2) := by
  refine CategoryTheory.Prod.hom_ext (gammaHom_ext fun i => ?_) (Category.comp_id _)
  refine (gamma_comp_apply _ _ _).trans ?_
  show (FinPtd.gammaHom fun _ : Fin 1 => some j).hom.toFun
      (if i.succ.val = j.succ.val then (1 : Fin 2) else 0) = (keepPoint x.1 j).hom.toFun i.succ
  rw [keepPoint, FinPtd.gammaHom_succ]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, if_pos rfl]
    exact FinPtd.gammaHom_succ (fun _ : Fin 1 => some i) 0
  · rw [if_neg (fun e => h (Fin.succ_injective _ (Fin.ext e))), if_neg h]
    exact (FinPtd.gammaHom fun _ : Fin 1 => some j).hom.map_point

/-- The lift of the diagram corepresented by `x` into the layers. -/
noncomputable def layerLift :
    (layerFunctor m k ⦋1⦌ ⋙ pointedIndex (m + 1) k) ⋙ coyoneda.obj (op x) ⟶
      (layerFunctor m k ⦋x.1⦌ ⋙ pointedIndex (m + 1) k) ⋙ coyoneda.obj (op x) where
  app d := ↾fun β => (existsUnique_layerLift (m := m) x d β).choose
  naturality d d' f := by
    refine ConcreteCategory.hom_ext _ _ fun β => ?_
    obtain ⟨hy₁, hy₂⟩ := (existsUnique_layerLift (m := m) x d β).choose_spec.1
    obtain ⟨-, hu⟩ := (existsUnique_layerLift (m := m) x d'
      (β ≫ (layerFunctor m k ⦋1⦌ ⋙ pointedIndex (m + 1) k).map f)).choose_spec
    have nat := fun φ : ⦋1⦌ ⟶ ⦋x.1⦌ =>
      congrArg (pointedIndex (m + 1) k).map ((layerEdge m k φ).naturality f)
    simp only [Functor.map_comp] at nat
    refine (hu ((existsUnique_layerLift (m := m) x d β).choose ≫
      (layerFunctor m k ⦋x.1⦌ ⋙ pointedIndex (m + 1) k).map f) ⟨?_, fun j => ?_⟩).symm
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (nat _)).trans ?_
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hy₁)
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (nat _)).trans ?_
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hy₂ j))).trans
        (Category.assoc _ _ _)

/-- The long edge gives back the diagram. -/
theorem layerLift_longEdge :
    Functor.whiskerRight (layerLift x m) (Functor.const SimplexCategoryᵒᵖ) ≫
      Functor.whiskerRight (layerEdge m k (longEdge x.1))
        (pointedIndex (m + 1) k ⋙ Canon.mapSpace.corep x) = 𝟙 _ := by
  refine NatTrans.ext (funext fun d => SSet.hom_ext fun l =>
    ConcreteCategory.hom_ext _ _ fun β => ?_)
  exact (existsUnique_layerLift (m := m) x d β).choose_spec.1.1

/-- An edge of the spine keeps one mark. -/
theorem layerLift_spine (j : Fin x.1) :
    Functor.whiskerRight (layerLift x m) (Functor.const SimplexCategoryᵒᵖ) ≫
      Functor.whiskerRight (layerEdge m k (SimplexCategory.mkOfSucc j))
        (pointedIndex (m + 1) k ⋙ Canon.mapSpace.corep x) =
      Functor.whiskerLeft (layerFunctor m k ⦋1⦌ ⋙ pointedIndex (m + 1) k)
          (Canon.mapSpace.corepMap (markIncl x j)) ≫
        Functor.whiskerLeft (layerFunctor m k ⦋1⦌) (Functor.whiskerLeft (pointedIndex (m + 1) k)
          (Canon.mapSpace.corepMap (markProj x j))) := by
  refine NatTrans.ext (funext fun d => SSet.hom_ext fun l =>
    ConcreteCategory.hom_ext _ _ fun β => ?_)
  refine ((existsUnique_layerLift (m := m) x d β).choose_spec.1.2 j).trans ?_
  exact (congrArg (· ≫ β) (markProj_markIncl x j)).symm.trans (Category.assoc _ _ _)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k}

/-- The index functors form a sequence over `Γ × Δ^k`. -/
theorem layerFunctor_comp_pointedIndex (m : ℕ) :
    layerFunctor m k ⦋1⦌ ⋙ pointedIndex (m + 1) k = pointedIndex m k :=
  prod_insertIndex_comp_arrowFunctor_deloopIndexUnit m k

/-- The restrictions to the single marks. -/
noncomputable def toSingleMarks (G : SegalGamma × (Fin k → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    coherentNat (pointedIndex m k ⋙ Canon.mapSpace.corep x) (pointedIndex m k ⋙ G) ⟶
      ∏ᶜ fun _ : Fin x.1 => coherentNat (pointedIndex m k ⋙ Canon.mapSpace.corep (singleMark x))
        (pointedIndex m k ⋙ G) :=
  Pi.lift fun j => coherentNat.precomp
    (Functor.whiskerLeft (pointedIndex m k) (Canon.mapSpace.corepMap (markProj x j))) _

/-- A transition factors up to homotopy through the restrictions to the single marks. -/
theorem exists_step_factor (hC : IsSymmetricMonoidalComplete C) :
    ∃ h : (∏ᶜ fun _ : Fin x.1 =>
        coherentNat (pointedIndex (m + 1) k ⋙ Canon.mapSpace.corep (singleMark x))
          (pointedIndex (m + 1) k ⋙ Functor.uncurry.obj C)) ⟶
        coherentNat (pointedIndex m k ⋙ Canon.mapSpace.corep x)
          (pointedIndex m k ⋙ Functor.uncurry.obj C),
      HomotopyClass.mk (restrictionStep (fun m => pointedIndex m k)
          (fun m => layerFunctor m k ⦋1⦌) layerFunctor_comp_pointedIndex
          (Canon.mapSpace.corep x) (Functor.uncurry.obj C) m) =
        HomotopyClass.mk (toSingleMarks x (m + 1) (Functor.uncurry.obj C) ≫ h) := by
  obtain ⟨e, he⟩ := exists_factor_reindex (layerFunctor m k ⦋1⦌) (layerFunctor m k ⦋x.1⦌)
    (F := pointedIndex (m + 1) k ⋙ Canon.mapSpace.corep x)
    (F₁ := pointedIndex (m + 1) k ⋙ Canon.mapSpace.corep (singleMark x))
    (G := pointedIndex (m + 1) k ⋙ Functor.uncurry.obj C)
    (fun d => (hC.2 _).2.1 _) (layerEdge m k (longEdge x.1))
    (fun j => layerEdge m k (SimplexCategory.mkOfSucc j))
    (Functor.whiskerRight (layerLift x m) (Functor.const SimplexCategoryᵒᵖ))
    (fun j => Functor.whiskerLeft (pointedIndex (m + 1) k)
      (Canon.mapSpace.corepMap (markProj x j)))
    (fun j => Functor.whiskerLeft (layerFunctor m k ⦋1⦌ ⋙ pointedIndex (m + 1) k)
      (Canon.mapSpace.corepMap (markIncl x j)))
    (layerLift_longEdge x m) (layerLift_spine x m) (isWeakEquivalence_spine hC x.1)
  refine ⟨e ≫ coherentNat.precomp (eqToHom (congrArg (· ⋙ Canon.mapSpace.corep x)
      (layerFunctor_comp_pointedIndex m)).symm) _ ≫ coherentNat.postcomp _
        (eqToHom (congrArg (· ⋙ Functor.uncurry.obj C) (layerFunctor_comp_pointedIndex m))), ?_⟩
  rw [← Category.assoc]
  exact HomotopyClass.mk_comp_congr_left he _

end HigherCat.Bridge
