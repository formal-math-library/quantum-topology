import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.BoxComparison
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.BoxPart
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.DiscsToCubes

/-!
# Lifts on families of cubes and balls, read on grids of boxes

A lift on families of cubes and balls restricts to a lift on grids of boxes over the lexicographic
numbering of boxes, with the same values.

## Main results

* `FactorizationHomology.Iterated.boxPart_cutCells`
* `FactorizationHomology.Iterated.sectionOfLift_heq`
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat
open InfinityCat.Rectification (segalNerve elements elementsBase elementsToTotal sectionOfLift
  upSimplex)
open Canon (SegalGamma NerveSection)

noncomputable section

namespace FactorizationHomology.Iterated

variable {n : ℕ}

/-- Maps to chains of Segal's category agree if they agree as chains of finite pointed sets. -/
theorem hom_ext_of_segalNerve {X : SSet.{0}} {f g : X ⟶ nerve SegalGamma}
    (h : SSet.uliftFunctor.{0, 0}.map f ≫ segalNerve = SSet.uliftFunctor.map g ≫ segalNerve) :
    f = g :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg (fun c : ComposableArrows FinPtd.{0} m.unop.len ↦ c ⋙ FinPtd.toSegal)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h m) ⟨x⟩)

/-- Grids of boxes as numbers of cubes lie over their sets of boxes. -/
theorem boxPart_cutCells :
    (boxPart n ≫ cubesToPart n) ≫ partToGamma n = cutCells n := by
  rw [Category.assoc, cubesToPart_partToGamma]
  refine hom_ext_of_segalNerve ?_
  have h : (SSet.uliftFunctor.{0, 0}.map (boxPart n) ≫ CubeCollage.cubesToFamilies n) ≫
      cubeFamilies.proj n = SSet.uliftFunctor.map (cutCells n) ≫ segalNerve :=
    (congrArg (· ≫ cubeFamilies.proj n) boxPart_cubesToFamilies).trans (boxCubes_proj n)
  rw [← h, Category.assoc, CubeCollage.cubesToFamilies_proj, Functor.map_comp, Category.assoc]

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {X X' : SSet.{0}} {b : X ⟶ nerve SegalGamma}
  {b' : X' ⟶ nerve SegalGamma}

/-- A lift pulled back has the values of the lift. -/
theorem sectionOfLift_heq (φ : X' ⟶ X) (hφ : φ ≫ b = b')
    {g : SSet.uliftFunctor.{u, 0}.obj X ⟶ elements q}
    (hg : g ≫ elementsBase q = SSet.uliftFunctor.map b ≫ segalNerve)
    (hg' : (SSet.uliftFunctor.map φ ≫ g) ≫ elementsBase q =
      SSet.uliftFunctor.map b' ≫ segalNerve) {m : SimplexCategoryᵒᵖ} (x : X'.obj m) :
    (sectionOfLift b' (SSet.uliftFunctor.map φ ≫ g) hg').app x ≍
      (sectionOfLift b g hg).app (φ.app m x) := by
  subst hφ
  exact HEq.rfl

end FactorizationHomology.Iterated
