/-
Arrows with a right adjoint are retracts of a composite through themselves.
-/
import Canon.CobordismLurie.HomotopyBicategory.Proofs.Comparison
import Canon.Lemmas.CobordismLurie.FirstHoCat.HoCat
import Canon.Lemmas.FurtherProofs.TVRT.Labels.Proofs.RegularArrows
import Canon.Lemmas.StatementNotions.HomotopyBicategory.HoCatClasses
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Arrows with adjoints are regular

## Main statements

* `FurtherProofs.TVRT.isRegularArrow_of_admitsAdjoints`: in a complete 2-fold Segal space with
  adjoints for 1-morphisms every 1-morphism is regular.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie
open scoped Bicategory

namespace FurtherProofs.TVRT

universe v

/-- A 1-morphism with a right adjoint is a retract of a composite through itself. -/
def retractOfAdjunction {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : f ⊣ g) : Retract f ((f ≫ g) ≫ f) where
  i := (λ_ f).inv ≫ adj.unit ▷ f
  r := (α_ f g f).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom
  retract := by
    calc
      _ = (λ_ f).inv ≫ Bicategory.leftZigzag adj.unit adj.counit ≫ (ρ_ f).hom := by bicategory
      _ = 𝟙 f := by simp

/-- In a complete 2-fold Segal space with adjoints for 1-morphisms every 1-morphism is regular. -/
theorem isRegularArrow_of_admitsAdjoints {Y : NUpleSimplicialSpace.{v} 2}
    (hY : IsCompleteNFoldSegal Y) (h : AdmitsAdjoints 1 Y) {x y : Y.Obj}
    (f : (Y.homSpace x y).Obj) : IsRegularArrow f := by
  let F : (⟨x⟩ : HomotopyBicategory Y (isNFoldSegal_of_complete hY)) ⟶ ⟨y⟩ :=
    HomotopyBicategory.homMk f
  obtain ⟨g, ⟨adj⟩⟩ := (HomotopyBicategory.exists_rightAdjoint_iff_isAdjointPair _ hY F).2
    (h (HomotopyBicategory.edge F)).2
  refine ⟨g.arrow, HomotopyBicategory.Hom.arrow ((F ≫ g) ≫ F), ?_,
    ⟨(retractOfAdjunction adj).map FirstHoCat.toHoCat⟩⟩
  rw [FieldTheoryResults.homMk_arrow_comp hY, FieldTheoryResults.homMk_arrow_comp hY, Category.assoc]
  rfl

end FurtherProofs.TVRT
