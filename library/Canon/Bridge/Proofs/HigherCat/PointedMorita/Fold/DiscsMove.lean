import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsCalculus
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsPart
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.Algebra

/-!
# Little discs moved by an isometry

A linear isometry of the space of the discs acts on little discs over finite pointed sets, so it
acts on the algebras over them; reading a moved algebra through a rule is reading the algebra
through the moved rule.

## Main definitions

* `Canon.LittleDiscs.moveMap`, `Canon.DiscAlgebra.moved`
* `Canon.LittleDiscs.DiscRule.partMove`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

namespace LittleDiscs

variable {n : ℕ} (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))

/-- An isometry acting on little discs, as a simplicial functor. -/
noncomputable def moveFunctor :
    EnrichedFunctor SSet.{0} (ForgetEnrichment SSet.{0} (LittleDiscs n))
      (ForgetEnrichment SSet.{0} (LittleDiscs n)) where
  obj x := x
  map _ _ :=
    { app := fun _ ↦ ↾fun f ↦ RectilinearFamily.moveCentre L f
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
  map_id _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    RectilinearFamily.moveCentre_id L)
  map_comp _ _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦
    RectilinearFamily.moveCentre_comp L p.1 p.2)

/-- An isometry acting on the nerve of little discs. -/
noncomputable def moveMap : nerve n ⟶ nerve n where
  app _ := ↾fun σ ↦ σ.comp SSet.{0} (moveFunctor L)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

theorem moveMap_toGamma : moveMap L ≫ toGamma n = toGamma n := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j f ↦
    ((Category.id_comp _).trans (Category.comp_id _)).symm

namespace DiscRule

variable {J : Type} [SmallCategory J] {G : J ⥤ SegalGamma} (R : DiscRule n G)

theorem mem_maps_move {A B : J} (f : A ⟶ B) {X Y : SegalGamma} (hX : X = G.obj A)
    (hY : Y = G.obj B) {l : SimplexCategoryᵒᵖ} {φ : (homSpace n X Y).obj l}
    (h : φ ∈ ((R.move L).maps f X Y hX hY).obj l) :
    RectilinearFamily.moveCentre L φ ∈ (R.maps f X Y hX hY).obj l := by
  subst hX hY
  exact fun s ↦ h s

/-- Moving the discs carries the part of the moved rule into that of the rule. -/
noncomputable def partMove : ((R.move L).part : SSet.{0}) ⟶ (R.part : SSet.{0}) :=
  SSet.Subcomplex.lift ((R.move L).part.ι ≫ (moveMap L ⊗ₘ 𝟙 (CategoryTheory.nerve J))) (by
    rintro m _ ⟨z, rfl⟩
    exact ⟨z.2.1, fun a b hab l p ↦ R.mem_maps_move L _ _ _ (z.2.2 a b hab l p)⟩)

end DiscRule

end LittleDiscs

namespace DiscAlgebra

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}} (D : DiscAlgebra n S)
  (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))

/-- An algebra over little discs moved by an isometry. -/
noncomputable def moved : DiscAlgebra n S where
  toSection := LittleDiscs.moveMap_toGamma L ▸ D.toSection.pullback (LittleDiscs.moveMap L)
  inert e he := by
    have key : ∀ {p : LittleDiscs.nerve n ⟶ CategoryTheory.nerve SegalGamma}
        (h : LittleDiscs.moveMap L ≫ LittleDiscs.toGamma n = p),
        SegalGamma.IsInert (NerveSection.chain p e).hom →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
          ((h ▸ D.toSection.pullback (LittleDiscs.moveMap L) :
            NerveSection p S.diagram).app (m := op ⦋1⦌) e)) := by
      rintro _ rfl h
      exact D.inert ((LittleDiscs.moveMap L).app _ e) h
    exact key (LittleDiscs.moveMap_toGamma L) he

theorem moved_app {m : SimplexCategoryᵒᵖ} (x : (LittleDiscs.nerve n).obj m) :
    (D.moved L).toSection.app x ≍ D.toSection.app ((LittleDiscs.moveMap L).app m x) := by
  have key : ∀ {p : LittleDiscs.nerve n ⟶ CategoryTheory.nerve SegalGamma}
      (h : LittleDiscs.moveMap L ≫ LittleDiscs.toGamma n = p),
      (h ▸ D.toSection.pullback (LittleDiscs.moveMap L) :
          NerveSection p S.diagram).app x ≍
        D.toSection.app ((LittleDiscs.moveMap L).app m x) := by
    rintro _ rfl
    rfl
  exact key (LittleDiscs.moveMap_toGamma L)

end DiscAlgebra

end Canon
